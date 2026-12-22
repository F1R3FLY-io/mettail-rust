//! The ground sorts a theory has without declaring them. They enter the
//! grammar core when the theory mentions them; the stored theory holds only
//! what its author wrote.

use mettail_elab::elaborate_theory_language;
use mettail_grammar_core::{
    Carrier, CollectionKind, GrammarCoreV1, ScalarKind, SyntaxItem, ELEMENT_CARRIER, ELEMENT_SORT,
    LIST_CONSTRUCTOR, MAP_CONSTRUCTOR, PATH_MAP_CONSTRUCTOR, PROCESS_CARRIER, PROCESS_SORT,
    SET_CONSTRUCTOR, TUPLE_CONSTRUCTOR, URI_CARRIER,
};
use mettail_lalr::{build, RuleKind};

fn theory(types: &str, terms: &str) -> String {
    format!(
        "Theory T() {{ Types {{ E; {types} }} Exports {{ E; }} Terms {{\n    Z . |- \"z\" : E;\n{terms} }} }}"
    )
}

fn core(source: &str) -> GrammarCoreV1 {
    elaborate_theory_language(source)
        .unwrap_or_else(|diagnostic| panic!("elaborates: {}", diagnostic.msg))
        .grammar_core
}

fn names(core: &GrammarCoreV1) -> Vec<&str> {
    core.categories
        .iter()
        .map(|category| category.name.as_str())
        .collect()
}

#[test]
fn a_scalar_a_theory_mentions_enters_the_core_and_not_the_stored_theory() {
    let source = theory("", "    I . n:Int |- \"i(\" n \")\" : E;\n");
    let language = elaborate_theory_language(&source).expect("elaborates");
    let core = &language.grammar_core;
    assert_eq!(names(core), ["E", "Int"]);
    let int = &core.categories[1];
    assert_eq!(int.scalar, Some(ScalarKind::Int));
    assert!(!int.admits_variables);
    let stored = format!("{:?}", language.canonical_value);
    assert!(
        !stored.contains("\"name\": String(\"Int\")"),
        "the stored theory declares no Int"
    );

    let table = build(core).expect("the table builds").table;
    assert!(table
        .rules
        .iter()
        .any(|rule| rule.kind == RuleKind::Literal && rule.result == int.id));
}

#[test]
fn a_theory_that_mentions_no_ground_sort_is_unchanged() {
    assert_eq!(names(&core(&theory("", ""))), ["E"]);
}

#[test]
fn a_ground_sort_a_theory_declares_itself_is_not_added_again() {
    let source = theory("noadmit Bool = bool;", "    F . b:Bool |- \"f(\" b \")\" : E;\n");
    let core = core(&source);
    assert_eq!(names(&core), ["E", "Bool"]);
    assert_eq!(core.categories[1].scalar, Some(ScalarKind::Bool));
}

#[test]
fn uri_and_the_process_have_reserved_carriers() {
    let source = theory(
        "",
        "    U . u:Uri |- \"u(\" u \")\" : E;\n    P . p:F1r3langProc |- \"p(\" p \")\" : E;\n",
    );
    let core = core(&source);
    assert_eq!(names(&core), ["E", "Uri", PROCESS_SORT]);
    let uri = &core.categories[1];
    assert_eq!(uri.scalar, Some(ScalarKind::Uri));
    assert_eq!(uri.carrier, Carrier::Extern { urn: URI_CARRIER.to_string() });
    let process = &core.categories[2];
    assert_eq!(process.scalar, None);
    assert_eq!(process.carrier, Carrier::Extern { urn: PROCESS_CARRIER.to_string() });

    let table = build(&core).expect("the table builds").table;
    let literal = |id| {
        table
            .rules
            .iter()
            .any(|rule| rule.kind == RuleKind::Literal && rule.result == id)
    };
    assert!(literal(uri.id), "a Uri has a written form");
    assert!(!literal(process.id), "a process has none");
}

#[test]
fn the_scalars_are_added_in_one_fixed_order() {
    let source = theory(
        "",
        "    A . a:Float32, b:Bool, c:UInt8 |- \"a(\" a \",\" b \",\" c \")\" : E;\n",
    );
    assert_eq!(names(&core(&source)), ["E", "Bool", "UInt8", "Float32"]);
}

#[test]
fn the_element_sort_brings_its_own_productions() {
    let source = theory("", "    X . x:F1r3langTerm |- \"x(\" x \")\" : E;\n");
    let language = elaborate_theory_language(&source).expect("elaborates");
    let core = &language.grammar_core;
    let written: Vec<&str> = ScalarKind::ALL
        .iter()
        .filter(|kind| kind.has_written_form())
        .map(|kind| kind.sort_name())
        .collect();
    let mut expected = vec!["E"];
    expected.extend(&written);
    expected.push(ELEMENT_SORT);
    assert_eq!(names(core), expected);
    let element = core.categories.last().expect("the element sort");
    assert_eq!(element.carrier, Carrier::Extern { urn: ELEMENT_CARRIER.to_string() });

    let own: Vec<&str> = core
        .productions
        .iter()
        .filter(|production| production.result == element.id)
        .map(|production| production.label.as_str())
        .collect();
    let mut labels: Vec<String> = ScalarKind::ALL
        .iter()
        .filter(|kind| kind.has_written_form())
        .map(|kind| kind.element_constructor())
        .collect();
    for label in [
        LIST_CONSTRUCTOR,
        TUPLE_CONSTRUCTOR,
        SET_CONSTRUCTOR,
        MAP_CONSTRUCTOR,
        PATH_MAP_CONSTRUCTOR,
    ] {
        labels.push(label.to_string());
    }
    assert_eq!(own, labels);

    fn marked(syntax: &[SyntaxItem]) -> Vec<bool> {
        syntax
            .iter()
            .flat_map(|item| match item {
                SyntaxItem::Collection { trailing_separator, .. } => vec![*trailing_separator],
                SyntaxItem::Separated { source, .. } => marked(std::slice::from_ref(source)),
                _ => Vec::new(),
            })
            .collect()
    }
    for production in &core.productions {
        let marks = marked(&production.syntax);
        if production.result == element.id && marks.len() == 1 {
            assert_eq!(marks, [true], "{} may end with its separator", production.label);
        }
    }
    let tuple = core
        .productions
        .iter()
        .find(|production| production.label == TUPLE_CONSTRUCTOR)
        .expect("the tuple");
    assert!(matches!(
        tuple.syntax.as_slice(),
        [
            SyntaxItem::Token(_),
            SyntaxItem::Category { .. },
            SyntaxItem::Token(_),
            SyntaxItem::Separated { .. },
            SyntaxItem::Token(_)
        ]
    ));

    let stored = format!("{:?}", language.canonical_value);
    assert!(
        !stored.contains(LIST_CONSTRUCTOR),
        "the stored theory holds no reserved production"
    );

    let counts = build(core).expect("the table builds").counts;
    println!("ELEMENT {counts:?}");
    assert_eq!((counts.states, counts.kernel_items, counts.set_unions), (114, 128, 2_600));
}

#[test]
fn a_theory_may_not_construct_a_ground_sort_it_does_not_declare() {
    for sort in ["Int", ELEMENT_SORT, PROCESS_SORT] {
        let source = theory("", &format!("    Mine . |- \"mine\" : {sort};\n"));
        let refusal = elaborate_theory_language(&source).expect_err("refused");
        assert_eq!(
            refusal.msg,
            format!(
                "term `Mine` produces category `{sort}`, which no `Types` or `Exports` block declares"
            )
        );
    }
}

#[test]
fn a_theory_may_not_name_a_constructor_as_the_element_sort_names_its_own() {
    for label in [TUPLE_CONSTRUCTOR, "F1r3langMine"] {
        let source = theory("", &format!("    {label} . |- \"mine\" : E;\n"));
        let refusal = elaborate_theory_language(&source).expect_err("refused");
        assert_eq!(refusal.msg, format!("constructor `{label}` has a reserved name"));
    }
}

fn keyed(context: &str, syntax: &str) -> String {
    format!(
        "Theory T() {{ Types {{ E; K; V; }} Exports {{ E; }} Terms {{\n    Z . |- \"z\" : E;\n    A . |- \"a\" : K;\n    B . |- \"b\" : V;\n    M . {context} |- {syntax} : E; }} }}"
    )
}

#[test]
fn a_production_takes_a_map_argument() {
    let core = core(&keyed("m:Map(K, V)", "\"{\" m.*sep(\",\") \"}\""));
    let production = core
        .productions
        .iter()
        .find(|production| production.label == "M")
        .expect("the production");
    let [_, SyntaxItem::Separated { source, separator }, _] = production.syntax.as_slice() else {
        panic!("{:?}", production.syntax)
    };
    assert_eq!(separator, ",");
    let SyntaxItem::Collection {
        key,
        element,
        kind,
        key_value_separator,
        trailing_separator,
        ..
    } = source.as_ref()
    else {
        panic!("{source:?}")
    };
    assert_eq!(*kind, CollectionKind::Map);
    assert_eq!(*key, Some(core.categories[1].id));
    assert_eq!(*element, core.categories[2].id);
    assert_eq!(key_value_separator.as_deref(), Some(":"));
    assert!(!trailing_separator, "a theory's own collection does not end with its separator");

    let counts = build(&core).expect("the table builds").counts;
    assert_eq!((counts.states, counts.set_unions), (22, 88));
}

#[test]
fn a_map_from_one_ground_sort_to_another_needs_no_declaration() {
    let core = core(&keyed("m:Map(String, Int)", "\"{\" m.*sep(\",\") \"}\""));
    assert_eq!(names(&core), ["E", "K", "V", "Int", "String"]);
    build(&core).expect("the table builds");
}

#[test]
fn a_map_whose_key_or_value_is_a_collection_is_refused() {
    for context in ["m:Map(K, List(V))", "m:Map(Set(K), V)", "m:Map(K, PathMap(K, V))"] {
        let refusal = elaborate_theory_language(&keyed(context, "\"{\" m.*sep(\",\") \"}\""))
            .expect_err("refused");
        assert_eq!(
            refusal.msg,
            "term `M` applies a separator projection to `m`, which is not of a collection sort"
        );
    }
}

#[test]
fn a_path_map_argument_is_refused_by_name() {
    for context in ["m:PathMap(K, V)", "m:PathMap(K, List(V))"] {
        let refusal = elaborate_theory_language(&keyed(context, "\"{|\" m.*sep(\",\") \"|}\""))
            .expect_err("refused");
        assert_eq!(
            refusal.msg,
            "term `M` applies a separator projection to `m`, a path map, which has no table form yet"
        );
    }
}

#[test]
fn a_parameters_name_is_not_a_mention() {
    let source = theory("", "    N . Int:E, Uri:E |- \"n\" \"(\" Int \",\" Uri \")\" : E;\n");
    assert_eq!(names(&core(&source)), ["E"]);
    let source = theory("", "    B . ^Int.b:[E -> E] |- \"b\" Int \".\" b : E;\n");
    assert_eq!(names(&core(&source)), ["E"]);
}

#[test]
fn a_ground_sort_in_a_binders_type_or_a_collection_is_a_mention() {
    let source = theory("", "    L . xs:List(Int) |- \"[\" xs.*sep(\",\") \"]\" : E;\n");
    assert_eq!(names(&core(&source)), ["E", "Int"]);
}
