//! Typed equations and complete-type term fields through module text and the
//! `mettail-ddl-ast/2` wire (leaves 12345 and 12347).
//!
//! The property draws a theory model: a term field of a complete value type,
//! an optional binder field, typed equations with freshness premises, Mike's
//! scope extrusion, and an optional named rewrite graph that a field can name
//! before the graph header. Two printers write the model as module text and as
//! a DDL value. Both must elaborate to one canonical value. An oracle derives
//! the canonical term and equation records from the model alone, and the
//! composed schema must admit the value. The presentation printers must give
//! module text that elaborates to the same canonical value again.

use super::*;
use crate::canonical::presentation_to_value;
use crate::diag::{Diag, DiagKind};
use crate::pres::{render_equation, render_rule, Presentation};
use proptest::prelude::*;

/// A complete value type of the model.
#[derive(Clone, Debug)]
enum Shape {
    Base(&'static str),
    Rewrite(&'static str),
    Arrow(Box<Shape>, Box<Shape>),
    Multi(Box<Shape>),
    Bag(Box<Shape>),
    Set(Box<Shape>),
    List(Box<Shape>),
    Map(Box<Shape>, Box<Shape>),
    PathMap(Box<Shape>, Box<Shape>),
}

#[derive(Clone, Debug)]
struct TypedEquation {
    context: Vec<(&'static str, Shape)>,
    freshness: Vec<(&'static str, &'static str)>,
}

/// One generated theory. `graph` adds `Rewrites R(Proc)` after the terms, so
/// a field that names `R` names it before its header.
#[derive(Clone, Debug)]
struct Model {
    graph: bool,
    field: Shape,
    scope: Option<Shape>,
    equations: Vec<TypedEquation>,
    extrusion: bool,
}

fn text(value: &str) -> RhoValue {
    RhoValue::String(value.into())
}

fn tagged(tag: &str, children: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(std::iter::once(text(tag)).chain(children).collect())
}

fn list(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(values.into_iter().collect())
}

fn record(fields: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
    RhoValue::Map(
        fields
            .into_iter()
            .map(|(key, value)| (key.to_owned(), value))
            .collect(),
    )
}

fn sequence(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    tagged("sequence", values)
}

fn build(base: RhoValue, builder: RhoValue) -> RhoValue {
    tagged("build", [base, builder])
}

fn var(name: &str) -> RhoValue {
    tagged("ast-var", [text(name)])
}

fn sexp(label: &str, arguments: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    tagged("ast-sexp", [text(label), sequence(arguments)])
}

fn abstraction(binder: &str, body: RhoValue) -> RhoValue {
    tagged("ast-abs", [text(binder), body])
}

fn terminal(spelling: &str) -> RhoValue {
    tagged("syntax-terminal", [text(spelling)])
}

fn argument(name: &str) -> RhoValue {
    tagged("syntax-argument", [text(name)])
}

fn term(
    label: &str,
    bindings: impl IntoIterator<Item = RhoValue>,
    syntax: impl IntoIterator<Item = RhoValue>,
    result: &str,
) -> RhoValue {
    tagged("term", [text(label), sequence(bindings), sequence(syntax), text(result)])
}

fn field(name: &str, ty: RhoValue) -> RhoValue {
    tagged("binding", [text(name), ty])
}

fn context_binding(name: &str, ty: RhoValue) -> RhoValue {
    tagged("rewrite-binding", [text(name), ty])
}

fn envelope(name: &str, body: RhoValue) -> RhoValue {
    tagged(DDL_AST_ENVELOPE_V2, [tagged("theory", [text(name), sequence([]), body])])
}

/// The module text of a type.
fn type_text(shape: &Shape) -> String {
    match shape {
        Shape::Base(name) => (*name).to_owned(),
        Shape::Rewrite(endpoint) => format!("Rewrite({endpoint})"),
        Shape::Arrow(domain, codomain) => {
            format!("[{} -> {}]", type_text(domain), type_text(codomain))
        },
        Shape::Multi(element) => format!("{}*", type_text(element)),
        Shape::Bag(element) => format!("HashBag({})", type_text(element)),
        Shape::Set(element) => format!("Set({})", type_text(element)),
        Shape::List(element) => format!("List({})", type_text(element)),
        Shape::Map(key, value) => format!("Map({}, {})", type_text(key), type_text(value)),
        Shape::PathMap(key, value) => {
            format!("PathMap({}, {})", type_text(key), type_text(value))
        },
    }
}

/// The canonical value of a type, as the oracle states it. The complete
/// types of the DDL wire use the same tagged lists below the top level.
fn canonical_type(shape: &Shape) -> RhoValue {
    match shape {
        Shape::Base(name) => text(name),
        Shape::Rewrite(endpoint) => tagged("rewrite", [text(endpoint)]),
        Shape::Arrow(domain, codomain) => {
            tagged("arrow", [canonical_type(domain), canonical_type(codomain)])
        },
        Shape::Multi(element) => tagged("multi", [canonical_type(element)]),
        Shape::Bag(element) => tagged("bag", [canonical_type(element)]),
        Shape::Set(element) => tagged("set", [canonical_type(element)]),
        Shape::List(element) => tagged("vec", [canonical_type(element)]),
        Shape::Map(key, value) => tagged("map", [canonical_type(key), canonical_type(value)]),
        Shape::PathMap(key, value) => {
            tagged("pathmap", [canonical_type(key), canonical_type(value)])
        },
    }
}

/// The DDL value of a binding type, as `rholang-runtime/src/ddl_ast.rs`
/// writes it: a legacy sort tag for a base name or for a bag, a set or a
/// list of one, and the complete type otherwise.
fn ddl_type(shape: &Shape) -> RhoValue {
    let legacy = |tag: &str, element: &Shape| match element {
        Shape::Base(name) => Some(tagged(tag, [text(name)])),
        _ => None,
    };
    let top = match shape {
        Shape::Base(name) => Some(tagged("sort-category", [text(name)])),
        Shape::Bag(element) => legacy("sort-bag", element.as_ref()),
        Shape::Set(element) => legacy("sort-set", element.as_ref()),
        Shape::List(element) => legacy("sort-list", element.as_ref()),
        _ => None,
    };
    top.unwrap_or_else(|| canonical_type(shape))
}

fn equation_name(index: usize) -> String {
    format!("Typed{index}")
}

fn module_text(model: &Model) -> String {
    let mut source = String::from("Theory T() {\n  Types { Proc; Name; }\n  Terms {\n");
    source.push_str("    PZero . |- \"0\" : Proc;\n");
    source.push_str("    PPar . p:Proc, q:Proc |- \"(\" p \"|\" q \")\" : Proc;\n");
    source.push_str("    PNew . ^x.p:[Name -> Proc] |- \"new\" x \".\" p : Proc;\n");
    source.push_str(&format!(
        "    Hold . field:{} |- \"hold\" \"<\" field \">\" : Proc;\n",
        type_text(&model.field)
    ));
    if let Some(scope) = &model.scope {
        source.push_str(&format!(
            "    Scope . ^y.b:[Name -> {}] |- \"scope\" y \".\" b : Proc;\n",
            type_text(scope)
        ));
    }
    source.push_str("  }\n");
    if model.graph {
        source.push_str("  Rewrites R(Proc) { Peel(p:Proc): (PPar p (PZero)) ~> p; }\n");
    }
    source.push_str("  Equations {\n");
    for (index, equation) in model.equations.iter().enumerate() {
        let context = equation
            .context
            .iter()
            .map(|(name, shape)| format!("{name}:{}", type_text(shape)))
            .collect::<Vec<_>>()
            .join(", ");
        let freshness: String = equation
            .freshness
            .iter()
            .map(|(binder, name)| format!("if {binder} # {name} then "))
            .collect();
        source.push_str(&format!(
            "    {}({context}): {freshness}(PPar a b) == (PPar b a);\n",
            equation_name(index)
        ));
    }
    if model.extrusion {
        source.push_str(
            "    ScopeExtrusion(p:Proc, q:[Name -> Proc]): (PPar p (PNew q)) == \
             (PNew ^x.(PPar p (eval q x)));\n",
        );
    }
    source.push_str("    (PPar (PZero) u) == u;\n  }\n}\n");
    source
}

fn ddl_value(model: &Model) -> RhoValue {
    let category = |name: &str| tagged("category", [text(name)]);
    let proc = || ddl_type(&Shape::Base("Proc"));
    let mut body = build(
        tagged("empty", []),
        tagged("types", [sequence([category("Proc"), category("Name")])]),
    );
    let mut terms = vec![
        term("PZero", [], [terminal("0")], "Proc"),
        term(
            "PPar",
            [field("p", proc()), field("q", proc())],
            [terminal("("), argument("p"), terminal("|"), argument("q"), terminal(")")],
            "Proc",
        ),
        term(
            "PNew",
            [tagged("binder", [text("x"), text("p"), text("Name"), text("Proc")])],
            [terminal("new"), argument("x"), terminal("."), argument("p")],
            "Proc",
        ),
        term(
            "Hold",
            [field("field", ddl_type(&model.field))],
            [terminal("hold"), terminal("<"), argument("field"), terminal(">")],
            "Proc",
        ),
    ];
    if let Some(scope) = &model.scope {
        let binding = match scope {
            Shape::Base(name) => tagged("binder", [text("y"), text("b"), text("Name"), text(name)]),
            _ => tagged(
                "binder-typed",
                [text("y"), text("b"), tagged("arrow", [text("Name"), canonical_type(scope)])],
            ),
        };
        terms.push(term(
            "Scope",
            [binding],
            [terminal("scope"), argument("y"), terminal("."), argument("b")],
            "Proc",
        ));
    }
    body = build(body, tagged("terms", [sequence(terms)]));
    if model.graph {
        let peel = tagged(
            "rewrite-typed",
            [
                text("Peel"),
                sequence([context_binding("p", proc())]),
                sequence([]),
                sexp("PPar", [var("p"), sexp("PZero", [])]),
                var("p"),
            ],
        );
        body = build(body, tagged("rewrites-named", [text("R"), text("Proc"), sequence([peel])]));
    }
    let mut equations = Vec::with_capacity(model.equations.len() + 2);
    for (index, equation) in model.equations.iter().enumerate() {
        equations.push(tagged(
            "equation-typed",
            [
                text(&equation_name(index)),
                sequence(
                    equation
                        .context
                        .iter()
                        .map(|(name, shape)| context_binding(name, ddl_type(shape))),
                ),
                sequence(
                    equation
                        .freshness
                        .iter()
                        .map(|(binder, name)| tagged("freshness", [text(binder), text(name)])),
                ),
                sexp("PPar", [var("a"), var("b")]),
                sexp("PPar", [var("b"), var("a")]),
            ],
        ));
    }
    if model.extrusion {
        equations.push(scope_extrusion_wire());
    }
    equations.push(tagged(
        "equation",
        [sequence([]), sexp("PPar", [sexp("PZero", []), var("u")]), var("u")],
    ));
    body = build(body, tagged("equations", [sequence(equations)]));
    envelope("T", body)
}

/// The canonical term and equation records that the model implies, derived
/// without either frontend.
fn expected_records(model: &Model) -> (Vec<RhoValue>, Vec<RhoValue>) {
    let mut terms = Vec::with_capacity(2);
    terms.push(record([
        ("label", text("Hold")),
        ("category", text("Proc")),
        (
            "context",
            list([tagged("param", [text("field"), canonical_type(&model.field)])]),
        ),
        (
            "syntax",
            list([
                tagged("lit", [text("hold")]),
                tagged("lit", [text("<")]),
                text("field"),
                tagged("lit", [text(">")]),
            ]),
        ),
    ]));
    if let Some(scope) = &model.scope {
        terms.push(record([
            ("label", text("Scope")),
            ("category", text("Proc")),
            (
                "context",
                list([tagged(
                    "binder",
                    [text("y"), text("b"), tagged("arrow", [text("Name"), canonical_type(scope)])],
                )]),
            ),
            (
                "syntax",
                list([
                    tagged("lit", [text("scope")]),
                    text("y"),
                    tagged("lit", [text(".")]),
                    text("b"),
                ]),
            ),
        ]));
    }
    let mut equations = Vec::with_capacity(model.equations.len() + 1);
    for (index, equation) in model.equations.iter().enumerate() {
        let mut fields = Vec::with_capacity(5);
        fields.extend([
            ("name", text(&equation_name(index))),
            (
                "premises",
                list(
                    equation
                        .freshness
                        .iter()
                        .map(|(binder, name)| tagged("fresh", [text(binder), text(name)])),
                ),
            ),
            ("left", tagged("PPar", [text("a"), text("b")])),
            ("right", tagged("PPar", [text("b"), text("a")])),
        ]);
        if !equation.context.is_empty() {
            fields.push((
                "context",
                list(
                    equation
                        .context
                        .iter()
                        .map(|(name, shape)| tagged("typed", [text(name), canonical_type(shape)])),
                ),
            ));
        }
        equations.push(record(fields));
    }
    if model.extrusion {
        equations.push(scope_extrusion_record());
    }
    (terms, equations)
}

/// Mike's scope extrusion as the DDL producer writes it, for
/// `ScopeExtrusion(p:Proc, q:[Name -> Proc]):
/// (PPar p (PNew q)) == (PNew ^x.(PPar p (eval q x)));`.
fn scope_extrusion_wire() -> RhoValue {
    let scope = tagged("arrow", [text("Name"), text("Proc")]);
    let extruded = sexp("PPar", [var("p"), sexp("eval", [var("q"), var("x")])]);
    tagged(
        "equation-typed",
        [
            text("ScopeExtrusion"),
            sequence([
                context_binding("p", tagged("sort-category", [text("Proc")])),
                context_binding("q", scope),
            ]),
            sequence([]),
            sexp("PPar", [var("p"), sexp("PNew", [var("q")])]),
            sexp("PNew", [abstraction("x", extruded)]),
        ],
    )
}

/// The canonical record of Mike's scope extrusion. `(eval q x)` is the
/// substitution `["eval", "q", "x"]`.
fn scope_extrusion_record() -> RhoValue {
    let extruded = tagged("PPar", [text("p"), tagged("eval", [text("q"), text("x")])]);
    record([
        ("name", text("ScopeExtrusion")),
        ("premises", list([])),
        (
            "context",
            list([
                tagged("typed", [text("p"), text("Proc")]),
                tagged("typed", [text("q"), tagged("arrow", [text("Name"), text("Proc")])]),
            ]),
        ),
        ("left", tagged("PPar", [text("p"), tagged("PNew", [text("q")])])),
        ("right", tagged("PNew", [tagged("^", [text("x"), extruded])])),
    ])
}

/// Module text printed by the presentation printers, with the fixed type
/// header and graph block of the model.
fn printed_text(model: &Model, presentation: &Presentation) -> String {
    let mut source = String::from("Theory T() {\n  Types { Proc; Name; }\n  Terms {\n");
    for entry in &presentation.terms {
        source.push_str(&format!("    {}\n", render_rule(&entry.rule)));
    }
    source.push_str("  }\n");
    if model.graph {
        source.push_str("  Rewrites R(Proc) { Peel(p:Proc): (PPar p (PZero)) ~> p; }\n");
    }
    source.push_str("  Equations {\n");
    for entry in &presentation.equations {
        source.push_str(&format!("    {}\n", render_equation(&entry.eq)));
    }
    source.push_str("  }\n}\n");
    source
}

/// The presentation of one standalone theory, before lowering.
fn presentation_of(declaration: TheoryDecl) -> Result<Presentation, Diag> {
    let name = declaration.name.clone();
    let span = declaration.span;
    let module = ModuleFile {
        imports: Vec::new(),
        name: name.clone(),
        items: vec![
            ModuleItem::TheoryDecl(declaration),
            ModuleItem::TheoryEntry(TheoryExpr::Apply {
                head: DottedPath(vec![name]),
                args: Vec::new(),
                span,
            }),
        ],
        span,
    };
    let entry = crate::resolve::ModuleRef::Registry("rho:mettail:typed-value-tests".into());
    let program = crate::resolve::Program::from_single_module(entry, module)?;
    crate::interp::Interp::new(&program).run()
}

fn canonical_of(declaration: TheoryDecl) -> (Presentation, RhoValue) {
    let name = declaration.name.clone();
    let presentation = presentation_of(declaration).expect("the theory elaborates");
    let value = presentation_to_value(&name, &presentation).expect("the presentation has a value");
    (presentation, value)
}

fn parsed(source: &str) -> TheoryDecl {
    crate::parse::parse_theory(source).expect("the module text parses")
}

fn decoded(value: RhoValue) -> TheoryDecl {
    let ParsedDdl::Theory(theory) = decode_ddl_value(value).expect("the DDL value decodes") else {
        panic!("a theory envelope decodes to a theory");
    };
    theory
}

fn entry<'a>(value: &'a RhoValue, key: &str) -> &'a RhoValue {
    let RhoValue::Map(fields) = value else {
        panic!("a canonical language is a map");
    };
    fields.get(key).expect("the canonical language has the key")
}

fn rows<'a>(value: &'a RhoValue, key: &str) -> &'a [RhoValue] {
    let RhoValue::List(rows) = entry(value, key) else {
        panic!("`{key}` is a list");
    };
    rows
}

fn shape(graph: bool) -> BoxedStrategy<Shape> {
    let mut leaves = vec![Shape::Base("Proc"), Shape::Base("Name")];
    if graph {
        leaves.extend([Shape::Base("R"), Shape::Rewrite("Proc")]);
    }
    prop::sample::select(leaves)
        .prop_recursive(3, 12, 2, |inner| {
            prop_oneof![
                (inner.clone(), inner.clone()).prop_map(|(domain, codomain)| {
                    Shape::Arrow(Box::new(domain), Box::new(codomain))
                }),
                inner
                    .clone()
                    .prop_map(|element| Shape::Multi(Box::new(element))),
                inner
                    .clone()
                    .prop_map(|element| Shape::Bag(Box::new(element))),
                inner
                    .clone()
                    .prop_map(|element| Shape::Set(Box::new(element))),
                inner
                    .clone()
                    .prop_map(|element| Shape::List(Box::new(element))),
                (inner.clone(), inner.clone())
                    .prop_map(|(key, value)| Shape::Map(Box::new(key), Box::new(value))),
                (inner.clone(), inner)
                    .prop_map(|(key, value)| Shape::PathMap(Box::new(key), Box::new(value))),
            ]
        })
        .boxed()
}

fn typed_equation(graph: bool) -> impl Strategy<Value = TypedEquation> {
    (
        prop::collection::vec(shape(graph), 0..=3),
        prop::collection::vec(
            (prop::sample::select(vec!["x", "y"]), prop::sample::select(vec!["a", "b", "c"])),
            0..=2,
        ),
    )
        .prop_map(|(types, freshness)| TypedEquation {
            context: ["a", "b", "c"].into_iter().zip(types).collect(),
            freshness,
        })
}

fn theory_model() -> impl Strategy<Value = Model> {
    any::<bool>().prop_flat_map(|graph| {
        (
            shape(graph),
            prop::option::of(shape(graph)),
            prop::collection::vec(typed_equation(graph), 0..=2),
            any::<bool>(),
        )
            .prop_map(move |(field, scope, equations, extrusion)| Model {
                graph,
                field,
                scope,
                equations,
                extrusion,
            })
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn module_text_and_ddl_wire_give_one_canonical_value_for_complete_types(
        model in theory_model()
    ) {
        let (presentation, from_text) = canonical_of(parsed(&module_text(&model)));
        let (_, from_wire) = canonical_of(decoded(ddl_value(&model)));
        prop_assert_eq!(&from_text, &from_wire);

        let (terms, equations) = expected_records(&model);
        for term in &terms {
            prop_assert!(rows(&from_text, "terms").contains(term), "missing term {:?}", term);
        }
        for equation in &equations {
            prop_assert!(
                rows(&from_text, "equations").contains(equation),
                "missing equation {:?}",
                equation
            );
        }
        // Changed by batch S1 (record 14836, coordinator decision of 2026-12-10): each
        // model has equations, and a theory with equations and no projection is
        // `language/3`, also without a rewrite graph.
        prop_assert_eq!(entry(&from_text, "mettail"), &text("language/3"));
        let admitted = crate::schema::decode_composed(&from_text, None);
        prop_assert!(admitted.is_ok(), "{:?}", admitted.err());

        let (_, reprinted) = canonical_of(parsed(&printed_text(&model, &presentation)));
        prop_assert_eq!(&reprinted, &from_text);
    }
}

#[test]
fn mike_fixture_module_text_equals_its_ddl_value() {
    let source = r#"
        Theory Composition() {
          Types { Proc; Name; noadmit RewriteTransformer; noadmit Job; }
          Terms {
            PZero . |- "0" : Proc;
            Mark . p:Proc |- "mark" "(" p ")" : Proc;
            App . p:Proc, q:Proc |- "app" "(" p "," q ")" : Proc;
            PPar . p:Proc, q:Proc |- "par" "(" p "," q ")" : Proc;
            PNew . ^x.p:[Name -> Proc] |- "new" x "." p : Proc;
            MakeXForm . xform:[R -> R] |- "K" "<" xform ">" : RewriteTransformer;
            IdSeed . |- "idseed" : RewriteTransformer;
            Run . k:RewriteTransformer, d:R |- "run" "(" k "," d ")" : Job;
            Ran . d:R |- "ran" "(" d ")" : Job;
          }
          Rewrites R(Proc) {
            First(p:Proc): (Mark p) ~> p;
            Fst(r:R, q:Proc): (App (s r) q) ~> (App (t r) q);
          }
          Rewrites {
            MkId: (IdSeed) ~> (MakeXForm ^r.r);
            ApplyXForm(xform:[R -> R], d:R): (Run (MakeXForm xform) d) ~> (Ran (eval xform d));
          }
          Equations {
            ScopeExtrusion(p:Proc, q:[Name -> Proc]):
              (PPar p (PNew q)) == (PNew ^x.(PPar p (eval q x)));
          }
        }
    "#;
    let category = |name: &str| tagged("category", [text(name)]);
    let opaque = |name: &str| tagged("category-noadmit", [text(name)]);
    let sort = |name: &str| tagged("sort-category", [text(name)]);
    let graph_arrow = tagged("arrow", [text("R"), text("R")]);
    let pair = |label: &str, spelling: &str, result: &str| {
        term(
            label,
            [field("p", sort("Proc")), field("q", sort("Proc"))],
            [
                terminal(spelling),
                terminal("("),
                argument("p"),
                terminal(","),
                argument("q"),
                terminal(")"),
            ],
            result,
        )
    };
    let types = build(
        tagged("empty", []),
        tagged(
            "types",
            [sequence([
                category("Proc"),
                category("Name"),
                opaque("RewriteTransformer"),
                opaque("Job"),
            ])],
        ),
    );
    let terms = build(
        types,
        tagged(
            "terms",
            [sequence([
                term("PZero", [], [terminal("0")], "Proc"),
                term(
                    "Mark",
                    [field("p", sort("Proc"))],
                    [terminal("mark"), terminal("("), argument("p"), terminal(")")],
                    "Proc",
                ),
                pair("App", "app", "Proc"),
                pair("PPar", "par", "Proc"),
                term(
                    "PNew",
                    [tagged("binder", [text("x"), text("p"), text("Name"), text("Proc")])],
                    [terminal("new"), argument("x"), terminal("."), argument("p")],
                    "Proc",
                ),
                term(
                    "MakeXForm",
                    [field("xform", graph_arrow.clone())],
                    [terminal("K"), terminal("<"), argument("xform"), terminal(">")],
                    "RewriteTransformer",
                ),
                term("IdSeed", [], [terminal("idseed")], "RewriteTransformer"),
                term(
                    "Run",
                    [field("k", sort("RewriteTransformer")), field("d", sort("R"))],
                    [
                        terminal("run"),
                        terminal("("),
                        argument("k"),
                        terminal(","),
                        argument("d"),
                        terminal(")"),
                    ],
                    "Job",
                ),
                term(
                    "Ran",
                    [field("d", sort("R"))],
                    [terminal("ran"), terminal("("), argument("d"), terminal(")")],
                    "Job",
                ),
            ])],
        ),
    );
    let typed_rule = |name: &str, context: Vec<RhoValue>, left: RhoValue, right: RhoValue| {
        tagged("rewrite-typed", [text(name), sequence(context), sequence([]), left, right])
    };
    let graph = build(
        terms,
        tagged(
            "rewrites-named",
            [
                text("R"),
                text("Proc"),
                sequence([
                    typed_rule(
                        "First",
                        vec![context_binding("p", sort("Proc"))],
                        sexp("Mark", [var("p")]),
                        var("p"),
                    ),
                    typed_rule(
                        "Fst",
                        vec![context_binding("r", sort("R")), context_binding("q", sort("Proc"))],
                        sexp("App", [sexp("s", [var("r")]), var("q")]),
                        sexp("App", [sexp("t", [var("r")]), var("q")]),
                    ),
                ]),
            ],
        ),
    );
    let rewrites = build(
        graph,
        tagged(
            "rewrites",
            [sequence([
                tagged(
                    "rewrite",
                    [
                        text("MkId"),
                        sequence([]),
                        sexp("IdSeed", []),
                        sexp("MakeXForm", [abstraction("r", var("r"))]),
                    ],
                ),
                typed_rule(
                    "ApplyXForm",
                    vec![
                        context_binding("xform", graph_arrow.clone()),
                        context_binding("d", sort("R")),
                    ],
                    sexp("Run", [sexp("MakeXForm", [var("xform")]), var("d")]),
                    sexp("Ran", [sexp("eval", [var("xform"), var("d")])]),
                ),
            ])],
        ),
    );
    let body = build(rewrites, tagged("equations", [sequence([scope_extrusion_wire()])]));

    let (_, from_text) = canonical_of(parsed(source));
    let (_, from_wire) = canonical_of(decoded(envelope("Composition", body)));
    assert_eq!(from_text, from_wire);
    assert_eq!(entry(&from_text, "mettail"), &text("language/3"));
    assert!(rows(&from_text, "terms").contains(&record([
        ("label", text("MakeXForm")),
        ("category", text("RewriteTransformer")),
        ("context", list([tagged("param", [text("xform"), graph_arrow])])),
        (
            "syntax",
            list([
                tagged("lit", [text("K")]),
                tagged("lit", [text("<")]),
                text("xform"),
                tagged("lit", [text(">")]),
            ]),
        ),
    ])));
    assert!(rows(&from_text, "equations").contains(&scope_extrusion_record()));
    let apply = rows(&from_text, "rewrites")
        .iter()
        .find(|rule| entry(rule, "name") == &text("ApplyXForm"))
        .expect("the canonical value keeps ApplyXForm");
    assert_eq!(
        entry(apply, "right"),
        &tagged("Ran", [tagged("eval", [text("xform"), text("d")])])
    );
    let admitted = crate::schema::decode_composed(&from_text, None);
    assert!(admitted.is_ok(), "{:?}", admitted.err());
}

#[test]
fn typed_equation_with_a_category_context_lowers_to_a_language_core() {
    let language = crate::elaborate_theory_language(
        r#"
        Theory Comm() {
          Types { Proc; }
          Terms {
            PZero . |- "0" : Proc;
            PPar . p:Proc, q:Proc |- "(" p "|" q ")" : Proc;
          }
          Equations { Comm(p:Proc, q:Proc): (PPar p q) == (PPar q p); }
        }
        "#,
    )
    .expect("a typed equation over categories lowers");
    assert_eq!(
        rows(&language.canonical_value, "equations"),
        [record([
            ("name", text("Comm")),
            ("premises", list([])),
            (
                "context",
                list([
                    tagged("typed", [text("p"), text("Proc")]),
                    tagged("typed", [text("q"), text("Proc")]),
                ]),
            ),
            ("left", tagged("PPar", [text("p"), text("q")])),
            ("right", tagged("PPar", [text("q"), text("p")])),
        ])]
    );
    // Changed by batch S1 (record 14836, coordinator decision of 2026-12-10): an
    // equation without a projection compiles into the theory (`language/3`).
    assert_eq!(language.language_core.theory.equations.len(), 1);
    assert!(language.grammar_core.semantic_program.equations.is_empty());
}

#[test]
fn eval_with_two_arguments_is_substitution_in_both_frontends() {
    let from_text = parsed(
        "Theory T() { Types { Proc; } Terms { PZero . |- \"0\" : Proc; } \
         Equations { (eval f (PZero)) == (subst f (PZero)); } }",
    );
    let TheoryExpr::Build {
        builder: Builder::Equations(equations), ..
    } = &from_text.body
    else {
        panic!("one equations builder");
    };
    let [equation] = equations.as_slice() else {
        panic!("one equation");
    };
    assert!(matches!(&equation.lhs, Ast::Subst(..)), "{:?}", equation.lhs);
    assert!(matches!(&equation.rhs, Ast::Subst(..)), "{:?}", equation.rhs);
    let wire = decode_ast(sexp("eval", [var("f"), var("a")]), "$").expect("the AST decodes");
    assert!(matches!(wire, Ast::Subst(..)), "{wire:?}");
    let other = decode_ast(sexp("eval", [var("f")]), "$").expect("the AST decodes");
    assert!(
        matches!(&other, Ast::SExp(label, arguments, _) if label == "eval" && arguments.len() == 1)
    );
}

#[test]
fn a_field_type_that_names_no_category_and_no_graph_is_refused() {
    for field in ["[Nope -> Proc]", "Nope", "List(List(Nope))"] {
        let source = format!(
            "Theory T() {{ Types {{ Proc; }} Terms {{ Hold . f:{field} |- \"hold\" f : Proc; }} }}"
        );
        let error = presentation_of(parsed(&source)).expect_err("an unknown base name is refused");
        assert_eq!(error.kind, DiagKind::UndeclaredCategory, "{field}: {}", error.msg);
    }
}

#[test]
fn a_category_declared_after_its_term_stays_refused() {
    let source = "Theory T() { Types { Proc; } Terms { Hold . n:Later |- \"hold\" n : Proc; } \
                  Types { Later; } }";
    let error = presentation_of(parsed(source)).expect_err("categories keep declare-before-use");
    assert_eq!(error.kind, DiagKind::UndeclaredCategory, "{}", error.msg);
}

#[test]
fn a_graph_named_in_an_equation_context_before_its_header_is_accepted() {
    let source = "Theory T() { Types { Proc; } Terms { Mark . p:Proc |- \"mark\" p : Proc; } \
                  Equations { Same(d:R): d == d; } Rewrites R(Proc) { First(p:Proc): (Mark p) ~> p; } }";
    let presentation = presentation_of(parsed(source)).expect("a later graph header counts");
    assert_eq!(presentation.equations.len(), 1);
    let missing = "Theory T() { Types { Proc; } Equations { Same(d:R): d == d; } }";
    let error = presentation_of(parsed(missing)).expect_err("a graph that never appears");
    assert_eq!(error.kind, DiagKind::UndeclaredCategory, "{}", error.msg);
}

#[test]
fn a_binder_field_needs_a_scope_type() {
    let source =
        "Theory T() { Types { Proc; } Terms { Bad . ^x.p:List(Proc) |- \"bad\" x p : Proc; } }";
    let error = crate::parse::parse_theory(source).expect_err("a binder needs a scope type");
    assert_eq!(error.kind, DiagKind::Parse, "{}", error.msg);
    let wire = tagged("binder-typed", [text("x"), text("p"), tagged("vec", [text("Proc")])]);
    assert!(decode_binding(wire, "$").is_err());
}

#[test]
fn a_repeated_equation_name_is_refused() {
    let source = "Theory T() { Types { Proc; } Terms { PZero . |- \"0\" : Proc; } \
                  Equations { E(a:Proc): a == a; E(): (PZero) == (PZero); } }";
    let error = presentation_of(parsed(source)).expect_err("one name per equation");
    assert_eq!(error.kind, DiagKind::RepeatLabel, "{}", error.msg);
}

#[test]
fn an_unresolved_rewrite_alias_is_refused_by_the_composed_schema() {
    let graph = "Theory T() { Types { Proc; Name; } Terms { \
                 Mark . p:Proc |- \"mark\" p : Proc; \
                 Hold . f:[Rewrite(Name) -> Rewrite(Name)] |- \"hold\" f : Proc; } \
                 Rewrites R(Proc) { First(p:Proc): (Mark p) ~> p; } }";
    let (_, value) = canonical_of(parsed(graph));
    assert!(crate::schema::decode_composed(&value, None).is_err());
    let plain = "Theory T() { Types { Proc; } Terms { \
                 Hold . f:[Rewrite(Proc) -> Rewrite(Proc)] |- \"hold\" f : Proc; } }";
    let (_, value) = canonical_of(parsed(plain));
    assert_eq!(entry(&value, "mettail"), &text("language/2"));
    assert!(crate::schema::decode_composed(&value, None).is_err());
}

#[test]
fn a_typed_equation_wire_with_a_malformed_context_is_refused() {
    let malformed = tagged(
        "equation-typed",
        [
            text("E"),
            sequence([tagged("typed", [text("a"), text("Proc")])]),
            sequence([]),
            var("a"),
            var("a"),
        ],
    );
    assert!(decode_equation(malformed, "$").is_err());
    let wrong_arity = tagged("equation-typed", [text("E"), sequence([]), sequence([]), var("a")]);
    assert!(decode_equation(wrong_arity, "$").is_err());
}

/// Elaborate the module `entry` of `modules` (reference, source) and return its canonical
/// language value under `name`.
fn module_canonical(modules: &[(&str, &str)], entry: &str, name: &str) -> Result<RhoValue, Diag> {
    let resolver = modules
        .iter()
        .fold(crate::resolve::MemResolver::new(), |resolver, (reference, source)| {
            resolver.with(reference, source)
        });
    let reference = crate::resolve::ModuleRef::parse(entry).expect("a valid test module reference");
    let presentation = crate::elaborate(&reference, &resolver)?;
    Ok(presentation_to_value(name, &presentation).expect("the presentation has a value"))
}

/// The canonical name of an equation without a header: `Equation` and its element id.
fn is_generated_equation_name(value: &RhoValue) -> bool {
    matches!(value, RhoValue::String(name)
        if name.strip_prefix("Equation").is_some_and(|id| id.parse::<u64>().is_ok()))
}

/// The context slots `(index, name, sort)` of the compiled equation `name`, in slot order.
fn compiled_context<'a>(
    equations: &'a [mettail_grammar_core::TheoryEquationV1],
    name: &str,
) -> Vec<(u32, &'a str, &'a str)> {
    let equation = equations
        .iter()
        .find(|equation| equation.name == name)
        .expect("the compiled theory keeps the equation");
    let mut slots: Vec<_> = equation
        .arena
        .variables
        .iter()
        .filter_map(|variable| {
            variable
                .context_index
                .map(|index| (index, variable.name.as_str(), variable.sort.as_str()))
        })
        .collect();
    slots.sort_unstable();
    slots
}

/// Leaf 12345: typed equations of an imported module keep their header names, contexts and
/// declaration order. An import alias names the module, and the importing theory renames the
/// carrier on export (`Elem => Proc`), which renames every base name of every equation context.
/// A category role (`noadmit`) survives the import. The expected records are written from the
/// source alone. The composed schema admits the value. The named graph makes the value
/// `language/3`, so the canonical equation compiler, whose typed contexts the macro shares,
/// compiles the equations and gives each context binding its declaration slot. A `language/2`
/// value keeps its equations as structural data (see the `lib.rs` test
/// `language2_rules_remain_structural_and_data_compatible`).
#[test]
fn imported_typed_equations_keep_their_order_and_follow_an_export_rename() {
    const CARRIER: &str = r#"
        Module Carrier {
          Theory Base() {
            Types { Elem; Name; noadmit Tag; }
            Terms {
              Unit . |- "u" : Elem;
              Pair . x:Elem, y:Elem |- "(" x "," y ")" : Elem;
              Label . |- "tag" : Tag;
            }
            Equations {
              Swap(y:Elem, x:Elem): (Pair x y) == (Pair y x);
              Pack(xs:HashBag(Elem), f:[Name -> Elem], m:Map(Name, Elem*)):
                (Pair x (Unit)) == x;
              (Pair (Unit) x) == x;
            }
            Rewrites R(Elem) { Drop: (Pair x (Unit)) ~> x; }
          }
        }
    "#;
    const MAIN: &str = r#"
        import "Carrier.module" as c

        Module Main {
          Theory Renamed(b: c.Base) {
            b
              Exports { Elem => Proc; Name; }
          }
          theory Renamed(c.Base())
        }
    "#;
    let value = module_canonical(
        &[("Carrier.module", CARRIER), ("Main.module", MAIN)],
        "Main.module",
        "Renamed",
    )
    .expect("the importing module elaborates");
    let typed = |name: &str, ty: RhoValue| tagged("typed", [text(name), ty]);
    let equations = rows(&value, "equations");
    let [swap, pack, legacy] = equations else {
        panic!("three equations in declaration order: {equations:?}");
    };
    assert_eq!(
        swap,
        &record([
            ("name", text("Swap")),
            ("premises", list([])),
            ("context", list([typed("y", text("Proc")), typed("x", text("Proc"))])),
            ("left", tagged("Pair", [text("x"), text("y")])),
            ("right", tagged("Pair", [text("y"), text("x")])),
        ])
    );
    assert_eq!(
        pack,
        &record([
            ("name", text("Pack")),
            ("premises", list([])),
            (
                "context",
                list([
                    typed("xs", tagged("bag", [text("Proc")])),
                    typed("f", tagged("arrow", [text("Name"), text("Proc")])),
                    typed("m", tagged("map", [text("Name"), tagged("multi", [text("Proc")])])),
                ]),
            ),
            ("left", tagged("Pair", [text("x"), tagged("Unit", [])])),
            ("right", text("x")),
        ])
    );
    assert!(is_generated_equation_name(entry(legacy, "name")), "{legacy:?}");
    assert_eq!(entry(legacy, "left"), &tagged("Pair", [tagged("Unit", []), text("x")]));
    let RhoValue::Map(legacy_fields) = legacy else {
        panic!("an equation record is a map");
    };
    assert!(
        !legacy_fields.contains_key("context"),
        "an equation without a header has no context"
    );
    let pair = rows(&value, "terms")
        .iter()
        .find(|term| entry(term, "label") == &text("Pair"))
        .expect("the canonical value keeps Pair");
    assert_eq!(entry(pair, "category"), &text("Proc"));
    let tag = record([("name", text("Tag")), ("admits_variables", RhoValue::Boolean(false))]);
    assert!(rows(&value, "types").contains(&tag), "{:?}", rows(&value, "types"));
    assert_eq!(entry(&value, "mettail"), &text("language/3"));
    let admitted = crate::schema::decode_composed(&value, None);
    assert!(admitted.is_ok(), "{:?}", admitted.err());
    let crate::canonical::InstallableAnyLanguageCore::Legacy(installable) =
        crate::canonical::value_to_installable_any_language_core(&value, None)
            .expect("the canonical equation compiler lowers the imported equations")
    else {
        panic!("a language without projections lowers to a legacy core");
    };
    let equations = &installable.language.theory.equations;
    assert_eq!(compiled_context(equations, "Swap"), [(0, "y", "Proc"), (1, "x", "Proc")]);
    let pack: Vec<(u32, &str)> = compiled_context(equations, "Pack")
        .into_iter()
        .map(|(index, name, _)| (index, name))
        .collect();
    assert_eq!(pack, [(0, "xs"), (1, "f"), (2, "m")]);
}

/// Leaf 12345, conflicting composition: two theories over one shared base that each introduce
/// a typed equation named `Unit` do not join (`JoinCollision`), as two independently introduced
/// term labels do not. The control joins the same base with distinct names: the shared base
/// equation stays one element, and the order is the left side, then the new right equation.
#[test]
fn independently_introduced_typed_equations_with_one_name_do_not_join() {
    let module = |left: &str, right: &str| {
        format!(
            r#"
            Module Joined {{
              Theory Base() {{
                Types {{ Proc; }}
                Terms {{
                  Z . |- "z" : Proc;
                  P . p:Proc, q:Proc |- "(" p "|" q ")" : Proc;
                }}
                Equations {{ Shared(a:Proc, b:Proc): (P a b) == (P b a); }}
              }}
              Theory Left(b: Base) {{ b Equations {{ {left}(a:Proc): (P a (Z)) == a; }} }}
              Theory Right(b: Base) {{ b Equations {{ {right}(a:Proc): (P (Z) a) == a; }} }}
              Theory Both(l: Left, r: Right) {{ l \/ r }}
              Theory Main() {{
                let base = Base() in (
                Both(Left(base), Right(base))
                )
              }}
              theory Main()
            }}
            "#
        )
    };
    let collision = module("Unit", "Unit");
    let error = module_canonical(&[("Joined.module", collision.as_str())], "Joined.module", "Main")
        .expect_err("independent equations with one name collide");
    assert_eq!(error.kind, DiagKind::JoinCollision, "{}", error.msg);
    assert!(error.msg.contains("equation `Unit`"), "{}", error.msg);
    let distinct = module("LeftUnit", "RightUnit");
    let value = module_canonical(&[("Joined.module", distinct.as_str())], "Joined.module", "Main")
        .expect("distinct names over one shared base join");
    let names: Vec<&RhoValue> = rows(&value, "equations")
        .iter()
        .map(|equation| entry(equation, "name"))
        .collect();
    assert_eq!(names, [&text("Shared"), &text("LeftUnit"), &text("RightUnit")]);
}

/// Leaf 12345, malformed-context refusal in module text: each malformed typed equation header,
/// and each malformed context type, is a parse error. The header cases are the cases of the
/// generated Rholang DDL grammar test `malformed_graph_and_equation_headers_are_rejected`
/// (`languages/tests/rholang_ddl_extension.rs`); the type cases follow its malformed type
/// boundaries. An unknown top-level type head keeps the existing `UnknownCollection` kind.
#[test]
fn malformed_typed_equation_headers_in_module_text_are_parse_errors() {
    let theory = |equation: &str| {
        format!(
            "Theory T() {{ Types {{ P; Q; }} Terms {{ Z . |- \"z\" : P; }} \
             Equations {{ {equation} }} }}"
        )
    };
    for equation in [
        "Eq(x:P) x == y;",
        "Eq(x:P: x == y;",
        "Eq(x:P y:Q): x == y;",
        "Eq(): if then x == y;",
        "Eq(): x = y;",
        "Eq(): x == y",
        "Eq(): == y;",
        "Eq(x:[P -> Q): x == y;",
        "Eq(x:Map(P)): x == y;",
        "Eq(x:List(P, Q)): x == y;",
        "Eq(x:List(Unknown(P))): x == y;",
    ] {
        let error = crate::parse::parse_theory(&theory(equation)).expect_err(equation);
        assert_eq!(error.kind, DiagKind::Parse, "{equation}: {}", error.msg);
    }
    let error = crate::parse::parse_theory(&theory("Eq(x:Unknown(P)): x == y;"))
        .expect_err("an unknown type head");
    assert_eq!(error.kind, DiagKind::UnknownCollection, "{}", error.msg);
    crate::parse::parse_theory(&theory("Eq(x:P, y:Q): if x # y then x == y;"))
        .expect("the well-formed control parses");
}

/// Open point 1 of the MS2 notes: a term field of a graph function type with concrete syntax.
/// The canonical value keeps the field and the composed schema admits it, but installation
/// refuses it: grammar lowering gives an arrow field the grammar category of its codomain
/// (`descriptor_for_type`), and a rewrite graph has no grammar category. Concrete syntax for a
/// stored graph function belongs to leaf 12363 (typed function field storage) with leaf 12351
/// (derivation value admission); ruling A3 adds no concrete syntax for derivation values. This
/// test pins the refusal until those leaves change it.
#[test]
fn a_graph_function_field_with_concrete_syntax_is_refused_at_installation() {
    let source = r#"
        Theory Transformers() {
          Types { Proc; noadmit RewriteTransformer; }
          Terms {
            Zero . |- "0" : Proc;
            Mark . p:Proc |- "mark" "(" p ")" : Proc;
            MakeXForm . xform:[R -> R] |- "K" "<" xform ">" : RewriteTransformer;
          }
          Rewrites R(Proc) { First(p:Proc): (Mark p) ~> p; }
        }
    "#;
    let (_, value) = canonical_of(parsed(source));
    let admitted = crate::schema::decode_composed(&value, None);
    assert!(admitted.is_ok(), "{:?}", admitted.err());
    let error = crate::elaborate_theory_language(source)
        .expect_err("a graph function field has no grammar category yet");
    assert_eq!(error.kind, DiagKind::Resolution, "{}", error.msg);
    assert!(error.msg.contains("`R`"), "{}", error.msg);
}
