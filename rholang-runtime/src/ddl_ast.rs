//! Structural wire lowering for the in-Rholang MeTTaIL DDL.
//!
//! The nouveau Rholang parser has already parsed every declaration into the
//! generated `Ddl*` categories before this module runs.  This module therefore
//! performs only a structural, post-order projection to an ordinary Rholang
//! value.  It never renders source and never invokes a parser.

use crate::rholang_ast::RholangAstLowerError;
use mettail_languages::rholang::{
    BigInt, BigRat, Bool, Bytes, DdlBinding, DdlCarrier, DdlCatDecl, DdlEquation, DdlExport,
    DdlFreshness, DdlFreshnesses, DdlImport, DdlImports, DdlLimitEntry, DdlModuleItem,
    DdlOptionSection, DdlParam, DdlPath, DdlPremise, DdlPremiseInput, DdlPremises,
    DdlProjectionBinding, DdlProjectionDirection, DdlProjectionPremise, DdlProjectionPremises,
    DdlProjectionRowHead, DdlProjectionRule, DdlRegClassPiece, DdlRegPiece, DdlReplacement,
    DdlRewrite, DdlRewriteBinding, DdlRewriteContextBinding, DdlRewriteContextType, DdlRuleAst,
    DdlRuleAstItems, DdlRuleAstRemainderName, DdlRuleAstRemainderTail, DdlSort, DdlSyntaxItem,
    DdlTermAttr, DdlTermRule, DdlTheoryExpr, Fixed, Float, Int, Proc,
};
use models::rhoapi::Par;
use models::rust::utils::{
    new_elist_par, new_gbigint_expr, new_gbigrat_expr, new_gbytearray_par, new_gdouble_expr,
    new_gfixedpoint_expr, new_gint_par, new_gstring_par,
};

mod admission;
type Reservation<'a> = dyn FnMut(usize, usize) -> Result<(), RholangAstLowerError> + 'a;

/// Decoration of the existing two wire constructors. Implementations retain
/// the closed list metadata policy and prepay their additional work through
/// the supplied reservation. Process leaves are moved through unchanged.
pub(crate) trait DdlWireValue: Sized {
    fn text(value: String, reserve: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError>;
    fn integer(value: i64, reserve: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError>;
    fn big_int(value: Vec<u8>, reserve: &mut Reservation<'_>)
        -> Result<Self, RholangAstLowerError>;
    fn big_rat(
        numerator: Vec<u8>,
        denominator: Vec<u8>,
        reserve: &mut Reservation<'_>,
    ) -> Result<Self, RholangAstLowerError>;
    fn fixed_point(
        unscaled: Vec<u8>,
        scale: u32,
        reserve: &mut Reservation<'_>,
    ) -> Result<Self, RholangAstLowerError>;
    fn bytes(value: Vec<u8>, reserve: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError>;
    fn float_bits(bits: u64, reserve: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError>;
    fn closed_list(
        children: Vec<Self>,
        reserve: &mut Reservation<'_>,
    ) -> Result<Self, RholangAstLowerError>;
}

impl DdlWireValue for Par {
    fn text(value: String, _: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError> {
        Ok(string_par(value))
    }

    fn integer(value: i64, _: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError> {
        Ok(new_gint_par(value, Vec::new(), false))
    }

    fn big_int(value: Vec<u8>, _: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError> {
        Ok(crate::rholang_ast::expr_par(new_gbigint_expr(value)))
    }

    fn big_rat(
        numerator: Vec<u8>,
        denominator: Vec<u8>,
        _: &mut Reservation<'_>,
    ) -> Result<Self, RholangAstLowerError> {
        Ok(crate::rholang_ast::expr_par(new_gbigrat_expr(numerator, denominator)))
    }

    fn fixed_point(
        unscaled: Vec<u8>,
        scale: u32,
        _: &mut Reservation<'_>,
    ) -> Result<Self, RholangAstLowerError> {
        Ok(crate::rholang_ast::expr_par(new_gfixedpoint_expr(unscaled, scale)))
    }

    fn bytes(value: Vec<u8>, _: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError> {
        Ok(new_gbytearray_par(value, Vec::new(), false))
    }

    fn float_bits(bits: u64, _: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError> {
        Ok(crate::rholang_ast::expr_par(new_gdouble_expr(f64::from_bits(bits))))
    }

    fn closed_list(
        children: Vec<Self>,
        _: &mut Reservation<'_>,
    ) -> Result<Self, RholangAstLowerError> {
        Ok(new_elist_par(children, Vec::new(), false, None, Vec::new(), false))
    }
}

impl DdlWireValue for crate::rholang_ast::constructed_value::ConstructedValue {
    fn text(value: String, _: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError> {
        Self::text(value)
    }

    fn integer(value: i64, _: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError> {
        Self::integer(value)
    }

    fn big_int(value: Vec<u8>, _: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError> {
        Self::big_int(value)
    }

    fn big_rat(
        numerator: Vec<u8>,
        denominator: Vec<u8>,
        _: &mut Reservation<'_>,
    ) -> Result<Self, RholangAstLowerError> {
        Self::big_rat(numerator, denominator)
    }

    fn fixed_point(
        unscaled: Vec<u8>,
        scale: u32,
        _: &mut Reservation<'_>,
    ) -> Result<Self, RholangAstLowerError> {
        Self::fixed_point(unscaled, scale)
    }

    fn bytes(value: Vec<u8>, _: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError> {
        Self::bytes(value)
    }

    fn float_bits(bits: u64, _: &mut Reservation<'_>) -> Result<Self, RholangAstLowerError> {
        Self::float_bits(bits)
    }

    fn closed_list(
        children: Vec<Self>,
        reserve: &mut Reservation<'_>,
    ) -> Result<Self, RholangAstLowerError> {
        Self::closed_list(children, reserve)
    }
}

#[cfg(test)]
#[path = "ddl_ast/receipt_tests.rs"]
mod receipt_tests;

/// Versioned, closed AST envelope emitted by the Rholang lowering.
pub use mettail_elab::wire::DDL_AST_ENVELOPE_V2;

pub(crate) enum DdlRoot<'a> {
    Module {
        name: &'a str,
        imports: Option<&'a DdlImports>,
        items: &'a [DdlModuleItem],
    },
    Theory {
        name: &'a str,
        parameters: &'a [DdlParam],
        body: &'a DdlTheoryExpr,
    },
}

enum WireOp<'a> {
    Text(&'a str),
    QuotedText(&'a str),
    Number(&'a Int),
    Integer(&'a Int),
    BigInt(&'a BigInt),
    BigRat(&'a BigRat),
    Fixed(&'a Fixed),
    Bytes(&'a Bytes),
    Float(&'a Float),
    Process(usize),
    Node { tag: &'static str, child_count: usize },
}

/// A post-order DDL encoder plus the Rholang process leaves that the host
/// lowering machine must evaluate structurally before the plan can finish.
/// Keeping those leaves outside the wire walk makes arbitrarily alternating
/// `DDL -> Data(Proc) -> DDL` input use the host machine's heap stack rather
/// than the native call stack.
pub(crate) struct DdlLowerPlan<'a> {
    operations: Vec<WireOp<'a>>,
    processes: Vec<&'a Proc>,
}

impl<'a> DdlLowerPlan<'a> {
    pub(crate) fn build(root: DdlRoot<'a>) -> Self {
        Self::try_build(root, &mut |_, _| Ok(())).expect("unlimited DDL plan construction")
    }

    pub(crate) fn try_build(
        root: DdlRoot<'a>,
        reserve: &mut Reservation<'_>,
    ) -> Result<Self, RholangAstLowerError> {
        admission::rosters(4, 2, reserve)?;
        let root = match root {
            DdlRoot::Module { name, imports, items } => Task::Module { name, imports, items },
            DdlRoot::Theory { name, parameters, body } => Task::Theory { name, parameters, body },
        };
        let mut tasks = vec![Task::Node {
            tag: DDL_AST_ENVELOPE_V2,
            children: vec![root],
        }];
        let mut operations = Vec::new();
        let mut processes = Vec::new();

        loop {
            admission::parts(2, 0, 0, reserve)?;
            let Some(task) = tasks.pop() else {
                break;
            };
            admission::expansion(&task, reserve)?;
            let (pending, emitted, process_count) = match &task {
                Task::Text(_)
                | Task::QuotedText(_)
                | Task::Number(_)
                | Task::Integer(_)
                | Task::BigInt(_)
                | Task::BigRat(_)
                | Task::Fixed(_)
                | Task::Bytes(_)
                | Task::Float(_)
                | Task::FinishNode { .. } => (0, 1, 0),
                Task::Process(_) => (0, 1, 1),
                Task::Node { children, .. } => (
                    children
                        .len()
                        .checked_add(1)
                        .ok_or(RholangAstLowerError::PreparationSizeOverflow)?,
                    0,
                    0,
                ),
                _ => (1, 0, 0),
            };
            tasks
                .len()
                .checked_add(pending)
                .ok_or(RholangAstLowerError::PreparationSizeOverflow)?;
            operations
                .len()
                .checked_add(emitted)
                .ok_or(RholangAstLowerError::PreparationSizeOverflow)?;
            processes
                .len()
                .checked_add(process_count)
                .ok_or(RholangAstLowerError::PreparationSizeOverflow)?;
            match task {
                Task::Text(value) => operations.push(WireOp::Text(value)),
                Task::QuotedText(value) => operations.push(WireOp::QuotedText(value)),
                Task::Number(value) => operations.push(WireOp::Number(value)),
                Task::Integer(value) => operations.push(WireOp::Integer(value)),
                Task::BigInt(value) => operations.push(WireOp::BigInt(value)),
                Task::BigRat(value) => operations.push(WireOp::BigRat(value)),
                Task::Fixed(value) => operations.push(WireOp::Fixed(value)),
                Task::Bytes(value) => operations.push(WireOp::Bytes(value)),
                Task::Float(value) => operations.push(WireOp::Float(value)),
                Task::Process(process) => {
                    let index = processes.len();
                    processes.push(process);
                    operations.push(WireOp::Process(index));
                },
                Task::Node { tag, children } => {
                    let child_count = children.len();
                    tasks.push(Task::FinishNode { tag, child_count });
                    tasks.extend(children.into_iter().rev());
                },
                Task::FinishNode { tag, child_count } => {
                    operations.push(WireOp::Node { tag, child_count });
                },
                Task::Module { name, imports, items } => {
                    let items = items
                        .iter()
                        .map(|item| match item {
                            DdlModuleItem::DdlModuleTheoryItem(expression) => Task::Node {
                                tag: "module-theory-entry",
                                children: vec![Task::TheoryExpr(expression.as_ref())],
                            },
                            DdlModuleItem::DdlModuleProcItem(process) => match process.as_ref() {
                                Proc::DdlTheory(name, parameters, body) => Task::Node {
                                    tag: "module-theory-declaration",
                                    children: vec![Task::Theory {
                                        name,
                                        parameters,
                                        body: body.as_ref(),
                                    }],
                                },
                                process => Task::Node {
                                    tag: "module-program",
                                    children: vec![Task::Process(process)],
                                },
                            },
                        })
                        .collect();
                    let imports = imports.map(import_tasks).unwrap_or_default();
                    tasks.push(Task::Node {
                        tag: "module",
                        children: vec![Task::Text(name), sequence(imports), sequence(items)],
                    });
                },
                Task::Theory { name, parameters, body } => {
                    tasks.push(Task::Node {
                        tag: "theory",
                        children: vec![
                            Task::Text(name),
                            sequence(parameters.iter().map(Task::Param).collect()),
                            Task::TheoryExpr(body),
                        ],
                    });
                },
                Task::Param(parameter) => match parameter {
                    DdlParam::DdlParamDecl(name, path) => tasks.push(Task::Node {
                        tag: "param",
                        children: vec![Task::Text(name), Task::Path(path.as_ref())],
                    }),
                },
                Task::Path(path) => match path {
                    DdlPath::DdlPathQualified(head, tail) => tasks.push(Task::Node {
                        tag: "path-qualified",
                        children: vec![Task::Text(head), Task::Path(tail.as_ref())],
                    }),
                    DdlPath::DdlPathName(name) => tasks.push(Task::Node {
                        tag: "path-name",
                        children: vec![Task::Text(name)],
                    }),
                },
                Task::TheoryExpr(expression) => {
                    let node = theory_expression_task(expression);
                    tasks.push(node);
                },
                Task::CatDecl(declaration) => match declaration {
                    DdlCatDecl::DdlCategory(category) => tasks.push(Task::Node {
                        tag: "category",
                        children: vec![Task::Text(category)],
                    }),
                    DdlCatDecl::DdlCategoryNoAdmit(category) => tasks.push(Task::Node {
                        tag: "category-noadmit",
                        children: vec![Task::Text(category)],
                    }),
                    DdlCatDecl::DdlCategoryCarrier(category, carrier) => tasks.push(Task::Node {
                        tag: "category-carrier",
                        children: vec![Task::Text(category), Task::Text(carrier_spelling(carrier))],
                    }),
                    DdlCatDecl::DdlCategoryNoAdmitCarrier(category, carrier) => {
                        tasks.push(Task::Node {
                            tag: "category-noadmit-carrier",
                            children: vec![
                                Task::Text(category),
                                Task::Text(carrier_spelling(carrier)),
                            ],
                        });
                    },
                },
                Task::OptionSection(section) => match section {
                    DdlOptionSection::DdlOptionSemanticsLimits(entries) => {
                        tasks.push(Task::Node {
                            tag: "option-semantics-limits",
                            children: vec![sequence(
                                entries.iter().map(Task::LimitEntry).collect(),
                            )],
                        });
                    },
                },
                Task::LimitEntry(entry) => match entry {
                    DdlLimitEntry::DdlLimitAssignment(name, value) => {
                        tasks.push(Task::Node {
                            tag: "limit-assignment",
                            children: vec![Task::Text(name), Task::Number(value.as_ref())],
                        });
                    },
                },
                Task::Export(export) => match export {
                    DdlExport::DdlExportDirect(category) => tasks.push(Task::Node {
                        tag: "export",
                        children: vec![Task::Text(category), none()],
                    }),
                    DdlExport::DdlExportRename(category, replacement) => {
                        tasks.push(Task::Node {
                            tag: "export",
                            children: vec![Task::Text(category), some(Task::Text(replacement))],
                        });
                    },
                },
                Task::Replacement(replacement) => match replacement {
                    DdlReplacement::DdlReplacementRule(target, rule) => tasks.push(Task::Node {
                        tag: "replacement",
                        children: vec![Task::Text(target), Task::TermRule(rule.as_ref())],
                    }),
                },
                Task::TermRule(rule) => match rule {
                    DdlTermRule::DdlTerm(label, bindings, syntax, result) => {
                        tasks.push(Task::Node {
                            tag: "term",
                            children: vec![
                                Task::Text(label),
                                sequence(bindings.iter().map(Task::Binding).collect()),
                                sequence(syntax.iter().map(Task::SyntaxItem).collect()),
                                Task::Text(result),
                            ],
                        });
                    },
                    DdlTermRule::DdlTermAttributed(
                        label,
                        bindings,
                        syntax,
                        result,
                        first,
                        rest,
                    ) => {
                        let attributes = std::iter::once(first.as_ref())
                            .chain(rest.iter())
                            .map(Task::TermAttr)
                            .collect();
                        tasks.push(Task::Node {
                            tag: "term-attributed",
                            children: vec![
                                Task::Text(label),
                                sequence(bindings.iter().map(Task::Binding).collect()),
                                sequence(syntax.iter().map(Task::SyntaxItem).collect()),
                                Task::Text(result),
                                sequence(attributes),
                            ],
                        });
                    },
                    DdlTermRule::DdlToken(name, _, pieces, _) => tasks.push(Task::Node {
                        tag: "token",
                        children: vec![
                            Task::Text(name),
                            sequence(pieces.iter().map(Task::RegPiece).collect()),
                        ],
                    }),
                },
                Task::RegPiece(piece) => match piece {
                    DdlRegPiece::DdlRegLiteral(text) => tasks.push(Task::Node {
                        tag: "regex-literal",
                        children: vec![Task::Text(text)],
                    }),
                    DdlRegPiece::DdlRegEscape(text) => tasks.push(Task::Node {
                        tag: "regex-escape",
                        children: vec![Task::Text(text)],
                    }),
                    DdlRegPiece::DdlRegOperator(text) => tasks.push(Task::Node {
                        tag: "regex-operator",
                        children: vec![Task::Text(text)],
                    }),
                    DdlRegPiece::DdlRegClass(_, pieces, _) => tasks.push(Task::Node {
                        tag: "regex-class",
                        children: vec![sequence(pieces.iter().map(Task::RegClassPiece).collect())],
                    }),
                },
                Task::RegClassPiece(piece) => {
                    let (tag, text) = match piece {
                        DdlRegClassPiece::DdlRegClassLiteral(text) => ("regex-class-literal", text),
                        DdlRegClassPiece::DdlRegClassEscape(text) => ("regex-class-escape", text),
                        DdlRegClassPiece::DdlRegClassHyphen(text) => ("regex-class-hyphen", text),
                        DdlRegClassPiece::DdlRegClassCaret(text) => ("regex-class-caret", text),
                    };
                    tasks.push(Task::Node { tag, children: vec![Task::Text(text)] });
                },
                Task::TermAttr(attribute) => match attribute {
                    DdlTermAttr::DdlTermAttrWord(word) => tasks.push(Task::Node {
                        tag: "term-attr-word",
                        children: vec![Task::Text(word)],
                    }),
                    DdlTermAttr::DdlTermAttrCall(word, value) => tasks.push(Task::Node {
                        tag: "term-attr-call",
                        children: vec![Task::Text(word), Task::Number(value.as_ref())],
                    }),
                },
                Task::Binding(binding) => match binding {
                    DdlBinding::DdlBindingPlain(name, sort) => tasks.push(Task::Node {
                        tag: "binding",
                        children: vec![Task::Text(name), Task::RewriteContextType(sort, true)],
                    }),
                    DdlBinding::DdlBindingBinder(binder, body, sort) => {
                        let legacy = match sort.as_ref() {
                            DdlRewriteContextType::DdlRewriteContextArrow(from, to) => {
                                match (from.as_ref(), to.as_ref()) {
                                    (
                                        DdlRewriteContextType::DdlRewriteContextCategory(from),
                                        DdlRewriteContextType::DdlRewriteContextCategory(to),
                                    ) => Some((from, to)),
                                    _ => None,
                                }
                            },
                            _ => None,
                        };
                        tasks.push(match legacy {
                            Some((from, to)) => Task::Node {
                                tag: "binder",
                                children: vec![
                                    Task::Text(binder),
                                    Task::Text(body),
                                    Task::Text(from),
                                    Task::Text(to),
                                ],
                            },
                            None => Task::Node {
                                tag: "binder-typed",
                                children: vec![
                                    Task::Text(binder),
                                    Task::Text(body),
                                    Task::RewriteContextType(sort, true),
                                ],
                            },
                        });
                    },
                },
                Task::Sort(sort) => {
                    let (tag, category) = match sort {
                        DdlSort::DdlSortHashBag(category) => ("sort-bag", category),
                        DdlSort::DdlSortSet(category) => ("sort-set", category),
                        DdlSort::DdlSortList(category) => ("sort-list", category),
                        DdlSort::DdlSortCategory(category) => ("sort-category", category),
                    };
                    tasks.push(Task::Node {
                        tag,
                        children: vec![Task::Text(category)],
                    });
                },
                Task::SyntaxItem(item) => match item {
                    DdlSyntaxItem::DdlSyntaxProjection(argument, separator) => {
                        tasks.push(Task::Node {
                            tag: "syntax-projection",
                            children: vec![Task::Text(argument), Task::QuotedText(separator)],
                        });
                    },
                    DdlSyntaxItem::DdlSyntaxTerminal(terminal) => tasks.push(Task::Node {
                        tag: "syntax-terminal",
                        children: vec![Task::QuotedText(terminal)],
                    }),
                    DdlSyntaxItem::DdlSyntaxArgument(argument) => tasks.push(Task::Node {
                        tag: "syntax-argument",
                        children: vec![Task::Text(argument)],
                    }),
                },
                Task::Equation(equation) => match equation {
                    DdlEquation::DdlEquationTypedDirect(name, context, left, right) => {
                        tasks.push(Task::Node {
                            tag: "equation-typed",
                            children: vec![
                                Task::Text(name),
                                sequence(context.iter().map(Task::RewriteContextBinding).collect()),
                                sequence(Vec::new()),
                                Task::RuleAst(left),
                                Task::RuleAst(right),
                            ],
                        });
                    },
                    DdlEquation::DdlEquationTypedConditional(
                        name,
                        context,
                        freshness,
                        left,
                        right,
                    ) => {
                        tasks.push(Task::Node {
                            tag: "equation-typed",
                            children: vec![
                                Task::Text(name),
                                sequence(context.iter().map(Task::RewriteContextBinding).collect()),
                                sequence(freshness_tasks(freshness)),
                                Task::RuleAst(left),
                                Task::RuleAst(right),
                            ],
                        });
                    },
                    DdlEquation::DdlEquationDirect(left, right) => tasks.push(Task::Node {
                        tag: "equation",
                        children: vec![
                            sequence(Vec::new()),
                            Task::RuleAst(left.as_ref()),
                            Task::RuleAst(right.as_ref()),
                        ],
                    }),
                    DdlEquation::DdlEquationConditional(freshness, left, right) => {
                        tasks.push(Task::Node {
                            tag: "equation",
                            children: vec![
                                sequence(freshness_tasks(freshness.as_ref())),
                                Task::RuleAst(left.as_ref()),
                                Task::RuleAst(right.as_ref()),
                            ],
                        });
                    },
                },
                Task::Freshness(freshness) => match freshness {
                    DdlFreshness::DdlFreshness(left, right) => tasks.push(Task::Node {
                        tag: "freshness",
                        children: vec![Task::Text(left), Task::Text(right)],
                    }),
                },
                Task::Rewrite(rewrite) => match rewrite {
                    DdlRewrite::DdlRewriteDirect(name, left, right) => tasks.push(Task::Node {
                        tag: "rewrite",
                        children: vec![
                            Task::Text(name),
                            sequence(Vec::new()),
                            Task::RuleAst(left.as_ref()),
                            Task::RuleAst(right.as_ref()),
                        ],
                    }),
                    DdlRewrite::DdlRewriteConditional(name, premises, left, right) => {
                        tasks.push(Task::Node {
                            tag: "rewrite",
                            children: vec![
                                Task::Text(name),
                                sequence(premise_tasks(premises.as_ref())),
                                Task::RuleAst(left.as_ref()),
                                Task::RuleAst(right.as_ref()),
                            ],
                        });
                    },
                    DdlRewrite::DdlRewriteTypedDirect(name, context, left, right) => {
                        tasks.push(Task::Node {
                            tag: "rewrite-typed",
                            children: vec![
                                Task::Text(name),
                                sequence(context.iter().map(Task::RewriteContextBinding).collect()),
                                sequence(Vec::new()),
                                Task::RuleAst(left.as_ref()),
                                Task::RuleAst(right.as_ref()),
                            ],
                        });
                    },
                    DdlRewrite::DdlRewriteTypedConditional(
                        name,
                        context,
                        premises,
                        left,
                        right,
                    ) => {
                        tasks.push(Task::Node {
                            tag: "rewrite-typed",
                            children: vec![
                                Task::Text(name),
                                sequence(context.iter().map(Task::RewriteContextBinding).collect()),
                                sequence(premise_tasks(premises.as_ref())),
                                Task::RuleAst(left.as_ref()),
                                Task::RuleAst(right.as_ref()),
                            ],
                        });
                    },
                    DdlRewrite::DdlRewriteProjection(name, guest, direction, host, rules) => {
                        tasks.push(Task::Node {
                            tag: "projection-group",
                            children: vec![
                                Task::Text(name),
                                Task::Text(guest),
                                direction_task(direction.as_ref()),
                                Task::Text(host),
                                sequence(rules.iter().map(Task::ProjectionRule).collect()),
                            ],
                        });
                    },
                    DdlRewrite::DdlRewriteCarrierProjection(name, guest, direction, host, _) => {
                        tasks.push(Task::Node {
                            tag: "projection-carrier",
                            children: vec![
                                Task::Text(name),
                                Task::Text(guest),
                                direction_task(direction.as_ref()),
                                Task::Text(host),
                            ],
                        });
                    },
                },
                Task::ProjectionRule(rule) => match rule {
                    DdlProjectionRule::DdlProjectionRuleDirect(head, left, direction, right) => {
                        tasks.push(Task::Node {
                            tag: "projection-rule",
                            children: vec![
                                Task::ProjectionHead(head.as_ref()),
                                sequence(Vec::new()),
                                Task::RuleAst(left.as_ref()),
                                direction_task(direction.as_ref()),
                                Task::RuleAst(right.as_ref()),
                            ],
                        });
                    },
                    DdlProjectionRule::DdlProjectionRuleConditional(
                        head,
                        premises,
                        left,
                        direction,
                        right,
                    ) => tasks.push(Task::Node {
                        tag: "projection-rule",
                        children: vec![
                            Task::ProjectionHead(head.as_ref()),
                            Task::ProjectionPremises(premises.as_ref()),
                            Task::RuleAst(left.as_ref()),
                            direction_task(direction.as_ref()),
                            Task::RuleAst(right.as_ref()),
                        ],
                    }),
                },
                Task::ProjectionHead(head) => match head {
                    DdlProjectionRowHead::DdlProjectionHeadPlain(name) => {
                        tasks.push(Task::Node {
                            tag: "projection-head",
                            children: vec![Task::Text(name), sequence(Vec::new())],
                        });
                    },
                    DdlProjectionRowHead::DdlProjectionHeadContext(name, bindings) => {
                        tasks.push(Task::Node {
                            tag: "projection-head",
                            children: vec![
                                Task::Text(name),
                                sequence(bindings.iter().map(Task::ProjectionBinding).collect()),
                            ],
                        });
                    },
                },
                Task::ProjectionBinding(binding) => match binding {
                    DdlProjectionBinding::DdlProjectionBindingGuest(name, sort) => {
                        tasks.push(Task::Node {
                            tag: "projection-guest-binding",
                            children: vec![Task::Text(name), Task::Text(sort)],
                        });
                    },
                    DdlProjectionBinding::DdlProjectionBindingHost(name, sort) => {
                        tasks.push(Task::Node {
                            tag: "projection-host-binding",
                            children: vec![Task::Text(name), Task::Text(sort)],
                        });
                    },
                },
                Task::ProjectionPremises(premises) => match premises {
                    DdlProjectionPremises::DdlProjectionPremisesList(clauses) => {
                        tasks.push(Task::Node {
                            tag: "projection-premises",
                            children: vec![sequence(
                                clauses.iter().map(Task::ProjectionPremise).collect(),
                            )],
                        });
                    },
                },
                Task::ProjectionPremise(premise) => match premise {
                    DdlProjectionPremise::DdlProjectionPremiseCall(name, guest, host) => {
                        tasks.push(Task::Node {
                            tag: "projection-call",
                            children: vec![Task::Text(name), Task::Text(guest), Task::Text(host)],
                        });
                    },
                    DdlProjectionPremise::DdlProjectionPremiseTransition(left, right) => {
                        tasks.push(Task::Node {
                            tag: "projection-transition",
                            children: vec![Task::Text(left), Task::Text(right)],
                        });
                    },
                },
                Task::Premise(premise) => match premise {
                    DdlPremise::DdlPremise(left, right) => tasks.push(Task::Node {
                        tag: "premise",
                        children: vec![Task::Text(left), Task::Text(right)],
                    }),
                    DdlPremise::DdlIntrinsicPremise(op, inputs, outputs) => {
                        tasks.push(Task::Node {
                            tag: "premise-intrinsic",
                            children: vec![
                                Task::Text(op),
                                sequence(inputs.iter().map(Task::PremiseInput).collect()),
                                sequence(outputs.iter().map(Task::RewriteBinding).collect()),
                            ],
                        })
                    },
                },
                Task::PremiseInput(input) => match input {
                    DdlPremiseInput::DdlPremiseInput(name) => tasks.push(Task::Text(name)),
                },
                Task::RewriteBinding(binding) => match binding {
                    DdlRewriteBinding::DdlRewriteBinding(name, sort) => tasks.push(Task::Node {
                        tag: "rewrite-binding",
                        children: vec![Task::Text(name), Task::Sort(sort.as_ref())],
                    }),
                },
                Task::RewriteContextBinding(
                    DdlRewriteContextBinding::DdlRewriteContextBinding(name, sort),
                ) => {
                    tasks.push(Task::Node {
                        tag: "rewrite-binding",
                        children: vec![
                            Task::Text(name),
                            Task::RewriteContextType(sort.as_ref(), true),
                        ],
                    });
                },
                Task::RewriteContextType(sort, legacy) => {
                    let task = match sort {
                        DdlRewriteContextType::DdlRewriteContextCategory(name) => {
                            if legacy {
                                Task::Node {
                                    tag: "sort-category",
                                    children: vec![Task::Text(name)],
                                }
                            } else {
                                Task::Text(name)
                            }
                        },
                        DdlRewriteContextType::DdlRewriteContextArrow(domain, codomain) => {
                            Task::Node {
                                tag: "arrow",
                                children: vec![
                                    Task::RewriteContextType(domain, false),
                                    Task::RewriteContextType(codomain, false),
                                ],
                            }
                        },
                        DdlRewriteContextType::DdlRewriteContextMulti(element) => {
                            context_unary_task("multi", element, None)
                        },
                        DdlRewriteContextType::DdlRewriteContextHashBag(_, element) => {
                            context_unary_task("bag", element, legacy.then_some("sort-bag"))
                        },
                        DdlRewriteContextType::DdlRewriteContextSet(_, element) => {
                            context_unary_task("set", element, legacy.then_some("sort-set"))
                        },
                        DdlRewriteContextType::DdlRewriteContextList(_, element) => {
                            context_unary_task("vec", element, legacy.then_some("sort-list"))
                        },
                        DdlRewriteContextType::DdlRewriteContextRewrite(_, element) => {
                            context_unary_task("rewrite", element, None)
                        },
                        DdlRewriteContextType::DdlRewriteContextMap(_, key, value) => Task::Node {
                            tag: "map",
                            children: vec![
                                Task::RewriteContextType(key, false),
                                Task::RewriteContextType(value, false),
                            ],
                        },
                        DdlRewriteContextType::DdlRewriteContextPathMap(_, key, value) => {
                            Task::Node {
                                tag: "pathmap",
                                children: vec![
                                    Task::RewriteContextType(key, false),
                                    Task::RewriteContextType(value, false),
                                ],
                            }
                        },
                    };
                    tasks.push(task);
                },
                Task::RuleAst(ast) => {
                    let node = rule_ast_task(ast)?;
                    tasks.push(node);
                },
            }
        }

        Ok(Self { operations, processes })
    }

    pub(crate) fn process_jobs(&self) -> impl ExactSizeIterator<Item = &'a Proc> + '_ {
        self.processes.iter().copied()
    }

    pub(crate) fn finish(self, process_values: Vec<Par>) -> Result<Par, String> {
        self.try_finish(process_values, &mut |_, _| Ok(()))
            .map_err(|error| match error {
                RholangAstLowerError::DdlWire(message) => message,
                other => format!("{other:?}"),
            })
    }

    pub(crate) fn try_finish(
        self,
        process_values: Vec<Par>,
        reserve: &mut Reservation<'_>,
    ) -> Result<Par, RholangAstLowerError> {
        self.try_finish_with(process_values, reserve)
    }

    pub(crate) fn try_finish_with<V: DdlWireValue>(
        self,
        process_values: Vec<V>,
        reserve: &mut Reservation<'_>,
    ) -> Result<V, RholangAstLowerError> {
        admission::parts(2, 0, 0, reserve)?;
        if process_values.len() != self.processes.len() {
            admission::parts(8, 1, 128, reserve)?;
            return Err(RholangAstLowerError::DdlWire(format!(
                "DDL structural plan received {} process values; expected {}",
                process_values.len(),
                self.processes.len()
            )));
        }
        admission::rosters(2, process_values.len(), reserve)?;
        std::alloc::Layout::array::<Option<V>>(process_values.len())
            .map_err(|_| RholangAstLowerError::PreparationSizeOverflow)?;
        let mut process_values: Vec<Option<V>> = process_values.into_iter().map(Some).collect();
        let mut values = Vec::new();
        admission::parts(3, 1, 0, reserve)?;
        for operation in self.operations {
            // Iterator advance, dispatch, one output slot and its normal cleanup.
            admission::parts(5, 1, 0, reserve)?;
            let next_len = values
                .len()
                .checked_add(1)
                .ok_or(RholangAstLowerError::PreparationSizeOverflow)?;
            std::alloc::Layout::array::<V>(next_len)
                .map_err(|_| RholangAstLowerError::PreparationSizeOverflow)?;
            match operation {
                WireOp::Text(value) => {
                    admission::text(value.len(), false, reserve)?;
                    values.push(V::text(value.to_string(), reserve)?);
                },
                WireOp::QuotedText(value) => {
                    admission::text(value.len(), true, reserve)?;
                    values.push(V::text(
                        decode_captured_string(value).map_err(RholangAstLowerError::DdlWire)?,
                        reserve,
                    )?);
                },
                WireOp::Number(value) => {
                    let Int::NumLit(number) = value else {
                        let message = "DDL term binding power must be an integer literal";
                        admission::parts(1, 1, message.len(), reserve)?;
                        return Err(RholangAstLowerError::DdlWire(message.into()));
                    };
                    let spelling = number.to_string();
                    admission::text(spelling.len(), false, reserve)?;
                    values.push(V::text(spelling, reserve)?);
                },
                WireOp::Integer(value) => {
                    let Int::NumLit(number) = value else {
                        let message = "DDL projection integer must be an integer literal";
                        admission::parts(1, 1, message.len(), reserve)?;
                        return Err(RholangAstLowerError::DdlWire(message.into()));
                    };
                    let value = i64::try_from(*number).map_err(|_| {
                        RholangAstLowerError::DdlWire(
                            "DDL projection integer is outside the Rholang i64 range".into(),
                        )
                    })?;
                    admission::parts(8, 2, 0, reserve)?;
                    values.push(V::integer(value, reserve)?);
                },
                WireOp::BigInt(value) => {
                    let BigInt::NumLit(number) = value else {
                        return Err(RholangAstLowerError::DdlWire(
                            "DDL projection BigInt must be a native literal".into(),
                        ));
                    };
                    let bytes = number.get().to_signed_bytes_be();
                    admission::parts(8, 2, bytes.len(), reserve)?;
                    values.push(V::big_int(bytes, reserve)?);
                },
                WireOp::BigRat(value) => {
                    let BigRat::RatLit(rational) = value else {
                        return Err(RholangAstLowerError::DdlWire(
                            "DDL projection BigRat must be a native literal".into(),
                        ));
                    };
                    let numerator = rational.get().numer().to_signed_bytes_be();
                    let denominator = rational.get().denom().to_signed_bytes_be();
                    let bytes = numerator
                        .len()
                        .checked_add(denominator.len())
                        .ok_or(RholangAstLowerError::PreparationSizeOverflow)?;
                    admission::parts(8, 2, bytes, reserve)?;
                    values.push(V::big_rat(numerator, denominator, reserve)?);
                },
                WireOp::Fixed(value) => {
                    let Fixed::FixedLit(value) = value else {
                        return Err(RholangAstLowerError::DdlWire(
                            "DDL projection Fixed must be a native literal".into(),
                        ));
                    };
                    let bytes = value.unscaled().to_signed_bytes_be();
                    let charged = bytes
                        .len()
                        .checked_add(4)
                        .ok_or(RholangAstLowerError::PreparationSizeOverflow)?;
                    admission::parts(8, 2, charged, reserve)?;
                    values.push(V::fixed_point(bytes, value.places(), reserve)?);
                },
                WireOp::Bytes(value) => {
                    let Bytes::BytesLit(bytes) = value else {
                        let message = "DDL projection bytes must be a byte-array literal";
                        admission::parts(1, 1, message.len(), reserve)?;
                        return Err(RholangAstLowerError::DdlWire(message.into()));
                    };
                    admission::text(bytes.len(), false, reserve)?;
                    values.push(V::bytes(bytes.clone(), reserve)?);
                },
                WireOp::Float(value) => {
                    let Float::FloatLit(value) = value else {
                        let message = "DDL projection float must be a float literal";
                        admission::parts(1, 1, message.len(), reserve)?;
                        return Err(RholangAstLowerError::DdlWire(message.into()));
                    };
                    let number = value.get();
                    if !number.is_finite() {
                        let message = "DDL projection float must be finite";
                        admission::parts(1, 1, message.len(), reserve)?;
                        return Err(RholangAstLowerError::DdlWire(message.into()));
                    }
                    admission::parts(8, 2, 0, reserve)?;
                    values.push(V::float_bits(number.to_bits(), reserve)?);
                },
                WireOp::Process(index) => {
                    let value = process_values.get_mut(index).and_then(Option::take);
                    match value {
                        Some(value) => values.push(value),
                        None => {
                            let message =
                                "DDL structural plan has an absent or repeated process slot";
                            admission::parts(1, 1, message.len(), reserve)?;
                            return Err(RholangAstLowerError::DdlWire(message.into()));
                        },
                    }
                },
                WireOp::Node { tag, child_count } => {
                    let Some(start) = values.len().checked_sub(child_count) else {
                        admission::parts(8, 1, 128, reserve)?;
                        return Err(RholangAstLowerError::DdlWire(format!(
                            "DDL structural plan underflow while assembling `{tag}`"
                        )));
                    };
                    admission::node(child_count, tag.len(), reserve)?;
                    let width = child_count
                        .checked_add(1)
                        .ok_or(RholangAstLowerError::PreparationSizeOverflow)?;
                    std::alloc::Layout::array::<V>(width)
                        .map_err(|_| RholangAstLowerError::PreparationSizeOverflow)?;
                    let mut children = values.split_off(start);
                    children.insert(0, V::text(tag.to_string(), reserve)?);
                    values.push(V::closed_list(children, reserve)?);
                },
            }
        }
        admission::parts(3, 0, 0, reserve)?;
        let mut unused = process_values.iter();
        loop {
            admission::parts(1, 0, 0, reserve)?;
            let Some(slot) = unused.next() else {
                break;
            };
            if slot.is_some() {
                let message = "DDL structural plan left an embedded process slot unused";
                admission::parts(1, 1, message.len(), reserve)?;
                return Err(RholangAstLowerError::DdlWire(message.into()));
            }
        }
        if values.len() != 1 {
            admission::parts(8, 1, 128, reserve)?;
            return Err(RholangAstLowerError::DdlWire(format!(
                "DDL structural plan produced {} root values; expected one",
                values.len()
            )));
        }
        Ok(values.pop().expect("checked one DDL structural root"))
    }
}

fn string_par(value: String) -> Par {
    new_gstring_par(value, Vec::new(), false)
}

fn carrier_spelling(carrier: &DdlCarrier) -> &str {
    match carrier {
        DdlCarrier::DdlCarrierIdent(name) => name,
        DdlCarrier::DdlCarrierBool => "bool",
        DdlCarrier::DdlCarrierStr => "str",
    }
}

fn decode_captured_string(raw: &str) -> Result<String, String> {
    mettail_elab::lex::decode_rholang_string_literal(raw)
}

fn sequence<'a>(children: Vec<Task<'a>>) -> Task<'a> {
    Task::Node { tag: "sequence", children }
}

fn none<'a>() -> Task<'a> {
    Task::Node { tag: "none", children: Vec::new() }
}

fn some<'a>(value: Task<'a>) -> Task<'a> {
    Task::Node { tag: "some", children: vec![value] }
}

fn import_tasks<'a>(imports: &'a DdlImports) -> Vec<Task<'a>> {
    match imports {
        DdlImports::DdlImportsNonEmpty(head, tail) => std::iter::once(head.as_ref())
            .chain(tail.iter())
            .map(|import| match import {
                DdlImport::DdlImportModuleAs(url, alias) => Task::Node {
                    tag: "import-module-as",
                    children: vec![Task::QuotedText(url), Task::Text(alias)],
                },
                DdlImport::DdlImportFromModule(name, url) => Task::Node {
                    tag: "import-from-module",
                    children: vec![Task::Text(name), Task::QuotedText(url)],
                },
            })
            .collect(),
    }
}

fn theory_expression_task<'a>(expression: &'a DdlTheoryExpr) -> Task<'a> {
    use DdlTheoryExpr::*;
    match expression {
        DdlTheoryDiff(left, right) => binary("difference", left, right),
        DdlTheoryJoin(left, right) => binary("join", left, right),
        DdlTheoryMeet(left, right) => binary("meet", left, right),
        DdlTheoryTypes(base, entries) => {
            build(base, "types", entries.iter().map(Task::CatDecl).collect())
        },
        DdlTheoryExports(base, entries) => {
            build(base, "exports", entries.iter().map(Task::Export).collect())
        },
        DdlTheoryReplacements(base, entries) => {
            build(base, "replacements", entries.iter().map(Task::Replacement).collect())
        },
        DdlTheoryTerms(base, entries) => {
            build(base, "terms", entries.iter().map(Task::TermRule).collect())
        },
        DdlTheoryEquations(base, entries) => {
            build(base, "equations", entries.iter().map(Task::Equation).collect())
        },
        DdlTheoryRewritesNamed(base, name, endpoint, entries) => {
            named_rewrites(Task::TheoryExpr(base), name, endpoint, entries)
        },
        DdlTheoryRewrites(base, entries) => {
            build(base, "rewrites", entries.iter().map(Task::Rewrite).collect())
        },
        DdlTheoryOptions(base, sections) => {
            build(base, "options", sections.iter().map(Task::OptionSection).collect())
        },
        DdlTheoryData(base, value) => Task::Node {
            tag: "build",
            children: vec![
                Task::TheoryExpr(base.as_ref()),
                Task::Node {
                    tag: "data",
                    children: vec![Task::Process(value.as_ref())],
                },
            ],
        },
        DdlTheoryEmpty => Task::Node { tag: "empty", children: Vec::new() },
        DdlTheoryFree(path) => Task::Node {
            tag: "free",
            children: vec![Task::Path(path.as_ref())],
        },
        DdlTheoryLet(name, bound, body) => Task::Node {
            tag: "let",
            children: vec![
                Task::Text(name),
                Task::TheoryExpr(bound.as_ref()),
                Task::TheoryExpr(body.as_ref()),
            ],
        },
        DdlTheoryBraceGroup(body) | DdlTheoryParenGroup(body) => Task::TheoryExpr(body.as_ref()),
        DdlTheoryApply(path, arguments) => Task::Node {
            tag: "apply",
            children: vec![
                Task::Path(path.as_ref()),
                sequence(arguments.iter().map(Task::TheoryExpr).collect()),
            ],
        },
        DdlTheoryRef(path) => Task::Node {
            tag: "apply",
            children: vec![Task::Path(path.as_ref()), sequence(Vec::new())],
        },
        DdlTheoryTypesImplicit(entries) => {
            implicit_build("types", entries.iter().map(Task::CatDecl).collect())
        },
        DdlTheoryExportsImplicit(entries) => {
            implicit_build("exports", entries.iter().map(Task::Export).collect())
        },
        DdlTheoryReplacementsImplicit(entries) => {
            implicit_build("replacements", entries.iter().map(Task::Replacement).collect())
        },
        DdlTheoryTermsImplicit(entries) => {
            implicit_build("terms", entries.iter().map(Task::TermRule).collect())
        },
        DdlTheoryEquationsImplicit(entries) => {
            implicit_build("equations", entries.iter().map(Task::Equation).collect())
        },
        DdlTheoryRewritesNamedImplicit(name, endpoint, entries) => named_rewrites(
            Task::Node { tag: "empty", children: Vec::new() },
            name,
            endpoint,
            entries,
        ),
        DdlTheoryRewritesImplicit(entries) => {
            implicit_build("rewrites", entries.iter().map(Task::Rewrite).collect())
        },
        DdlTheoryOptionsImplicit(sections) => {
            implicit_build("options", sections.iter().map(Task::OptionSection).collect())
        },
        DdlTheoryDataImplicit(value) => Task::Node {
            tag: "build",
            children: vec![
                Task::Node { tag: "empty", children: Vec::new() },
                Task::Node {
                    tag: "data",
                    children: vec![Task::Process(value.as_ref())],
                },
            ],
        },
    }
}

fn binary<'a>(
    tag: &'static str,
    left: &'a std::sync::Arc<DdlTheoryExpr>,
    right: &'a std::sync::Arc<DdlTheoryExpr>,
) -> Task<'a> {
    Task::Node {
        tag,
        children: vec![Task::TheoryExpr(left.as_ref()), Task::TheoryExpr(right.as_ref())],
    }
}

fn build<'a>(
    base: &'a std::sync::Arc<DdlTheoryExpr>,
    tag: &'static str,
    entries: Vec<Task<'a>>,
) -> Task<'a> {
    Task::Node {
        tag: "build",
        children: vec![
            Task::TheoryExpr(base.as_ref()),
            Task::Node { tag, children: vec![sequence(entries)] },
        ],
    }
}

fn implicit_build<'a>(tag: &'static str, entries: Vec<Task<'a>>) -> Task<'a> {
    Task::Node {
        tag: "build",
        children: vec![
            Task::Node { tag: "empty", children: Vec::new() },
            Task::Node { tag, children: vec![sequence(entries)] },
        ],
    }
}

fn named_rewrites<'a>(
    base: Task<'a>,
    name: &'a str,
    endpoint: &'a str,
    entries: &'a [DdlRewrite],
) -> Task<'a> {
    Task::Node {
        tag: "build",
        children: vec![
            base,
            Task::Node {
                tag: "rewrites-named",
                children: vec![
                    Task::Text(name),
                    Task::Text(endpoint),
                    sequence(entries.iter().map(Task::Rewrite).collect()),
                ],
            },
        ],
    }
}

fn freshness_tasks<'a>(freshnesses: &'a DdlFreshnesses) -> Vec<Task<'a>> {
    let mut values = Vec::new();
    let mut cursor = freshnesses;
    loop {
        match cursor {
            DdlFreshnesses::DdlFreshnessOne(value) => {
                values.push(Task::Freshness(value.as_ref()));
                break;
            },
            DdlFreshnesses::DdlFreshnessMore(value, tail) => {
                values.push(Task::Freshness(value.as_ref()));
                cursor = tail.as_ref();
            },
        }
    }
    values
}

fn premise_tasks<'a>(premises: &'a DdlPremises) -> Vec<Task<'a>> {
    let mut values = Vec::new();
    let mut cursor = premises;
    loop {
        match cursor {
            DdlPremises::DdlPremiseOne(value) => {
                values.push(Task::Premise(value.as_ref()));
                break;
            },
            DdlPremises::DdlPremiseMore(value, tail) => {
                values.push(Task::Premise(value.as_ref()));
                cursor = tail.as_ref();
            },
        }
    }
    values
}

fn rule_ast_items<'a>(items: &'a DdlRuleAstItems) -> Vec<Task<'a>> {
    let mut values = Vec::new();
    let mut cursor = items;
    loop {
        match cursor {
            DdlRuleAstItems::DdlRuleAstItemOne(value) => {
                values.push(Task::RuleAst(value.as_ref()));
                break;
            },
            DdlRuleAstItems::DdlRuleAstItemMore(value, tail) => {
                values.push(Task::RuleAst(value.as_ref()));
                cursor = tail.as_ref();
            },
        }
    }
    values
}

fn rule_ast_remainder_tail<'a>(tail: &'a DdlRuleAstRemainderTail) -> (Vec<Task<'a>>, &'a str) {
    let mut values = Vec::new();
    let mut cursor = tail;
    loop {
        match cursor {
            DdlRuleAstRemainderTail::DdlRuleAstTailRemainder(name) => {
                return (values, name);
            },
            DdlRuleAstRemainderTail::DdlRuleAstTailMore(value, rest) => {
                values.push(Task::RuleAst(value.as_ref()));
                cursor = rest.as_ref();
            },
        }
    }
}

fn rule_ast_task<'a>(ast: &'a DdlRuleAst) -> Result<Task<'a>, RholangAstLowerError> {
    Ok(match ast {
        DdlRuleAst::DdlRuleAstSubst(body, argument) => Task::Node {
            tag: "ast-subst",
            children: vec![Task::RuleAst(body.as_ref()), Task::RuleAst(argument.as_ref())],
        },
        DdlRuleAst::DdlRuleAstSExp(label, arguments) => Task::Node {
            tag: "ast-sexp",
            children: vec![
                Task::Text(label),
                sequence(arguments.iter().map(Task::RuleAst).collect()),
            ],
        },
        DdlRuleAst::DdlRuleAstHostSExp(label, arguments) => Task::Node {
            tag: "ast-host-sexp",
            children: vec![
                Task::Text(label),
                sequence(arguments.iter().map(Task::RuleAst).collect()),
            ],
        },
        DdlRuleAst::DdlRuleAstBoolean(value) => {
            let tag = match value.as_ref() {
                Bool::BoolLit(true) => "ast-boolean-true",
                Bool::BoolLit(false) => "ast-boolean-false",
                _ => {
                    return Err(RholangAstLowerError::DdlWire(
                        "a projection Boolean literal must be an exact true or false value".into(),
                    ));
                },
            };
            Task::Node { tag, children: Vec::new() }
        },
        DdlRuleAst::DdlRuleAstString(raw) => Task::Node {
            tag: "ast-string",
            children: vec![Task::QuotedText(raw)],
        },
        DdlRuleAst::DdlRuleAstInteger(value) => Task::Node {
            tag: "ast-integer",
            children: vec![Task::Integer(value.as_ref())],
        },
        DdlRuleAst::DdlRuleAstBigInt(value) => Task::Node {
            tag: "ast-bigint",
            children: vec![Task::BigInt(value.as_ref())],
        },
        DdlRuleAst::DdlRuleAstBigRat(value) => Task::Node {
            tag: "ast-bigrat",
            children: vec![Task::BigRat(value.as_ref())],
        },
        DdlRuleAst::DdlRuleAstFixed(value) => Task::Node {
            tag: "ast-fixed",
            children: vec![Task::Fixed(value.as_ref())],
        },
        DdlRuleAst::DdlRuleAstBytes(value) => Task::Node {
            tag: "ast-bytes",
            children: vec![Task::Bytes(value.as_ref())],
        },
        DdlRuleAst::DdlRuleAstFloat(value) => Task::Node {
            tag: "ast-float",
            children: vec![Task::Float(value.as_ref())],
        },
        DdlRuleAst::DdlRuleAstAbs(binder, body) => Task::Node {
            tag: "ast-abs",
            children: vec![Task::Text(binder), Task::RuleAst(body.as_ref())],
        },
        DdlRuleAst::DdlRuleAstCollectionEmpty => Task::Node {
            tag: "ast-collection",
            children: vec![sequence(Vec::new())],
        },
        DdlRuleAst::DdlRuleAstCollection(items) => Task::Node {
            tag: "ast-collection",
            children: vec![sequence(rule_ast_items(items.as_ref()))],
        },
        DdlRuleAst::DdlRuleAstRemainderOnly(remainder) => Task::Node {
            tag: "ast-remainder",
            children: vec![Task::Text(remainder_name(remainder.as_ref()))],
        },
        DdlRuleAst::DdlRuleAstCollectionRemainder(first, tail) => {
            let (rest, name) = rule_ast_remainder_tail(tail.as_ref());
            let mut children = Vec::with_capacity(
                rest.len()
                    .checked_add(2)
                    .expect("DDL roster width was checked before helper construction"),
            );
            children.push(Task::RuleAst(first.as_ref()));
            children.extend(rest);
            children.push(Task::Node {
                tag: "ast-remainder",
                children: vec![Task::Text(name)],
            });
            Task::Node {
                tag: "ast-collection",
                children: vec![sequence(children)],
            }
        },
        DdlRuleAst::DdlRuleAstTypedCollectionEmpty(sort) => Task::Node {
            tag: "ast-typed-collection",
            children: vec![
                Task::Sort(sort.as_ref()),
                sequence(Vec::new()),
                Task::Node {
                    tag: "ast-no-remainder",
                    children: Vec::new(),
                },
            ],
        },
        DdlRuleAst::DdlRuleAstTypedCollection(items, sort) => Task::Node {
            tag: "ast-typed-collection",
            children: vec![
                Task::Sort(sort.as_ref()),
                sequence(rule_ast_items(items.as_ref())),
                Task::Node {
                    tag: "ast-no-remainder",
                    children: Vec::new(),
                },
            ],
        },
        DdlRuleAst::DdlRuleAstTypedRemainderOnly(remainder, sort) => Task::Node {
            tag: "ast-typed-collection",
            children: vec![
                Task::Sort(sort.as_ref()),
                sequence(Vec::new()),
                Task::Node {
                    tag: "ast-remainder",
                    children: vec![Task::Text(remainder_name(remainder.as_ref()))],
                },
            ],
        },
        DdlRuleAst::DdlRuleAstTypedCollectionRemainder(first, tail, sort) => {
            let (rest, name) = rule_ast_remainder_tail(tail.as_ref());
            let mut items = Vec::with_capacity(
                rest.len()
                    .checked_add(1)
                    .expect("DDL roster width was checked before helper construction"),
            );
            items.push(Task::RuleAst(first.as_ref()));
            items.extend(rest);
            Task::Node {
                tag: "ast-typed-collection",
                children: vec![
                    Task::Sort(sort.as_ref()),
                    sequence(items),
                    Task::Node {
                        tag: "ast-remainder",
                        children: vec![Task::Text(name)],
                    },
                ],
            }
        },
        DdlRuleAst::DdlRuleAstVar(name) => Task::Node {
            tag: "ast-var",
            children: vec![Task::Text(name)],
        },
    })
}

fn remainder_name(remainder: &DdlRuleAstRemainderName) -> &str {
    match remainder {
        DdlRuleAstRemainderName::DdlRuleAstRemainderName(name) => name,
    }
}

fn direction_task(direction: &DdlProjectionDirection) -> Task<'_> {
    let tag = match direction {
        DdlProjectionDirection::DdlProjectionForward => "guest-to-host",
        DdlProjectionDirection::DdlProjectionBackward => "host-to-guest",
        DdlProjectionDirection::DdlProjectionBoth => "bidirectional",
    };
    Task::Node { tag, children: Vec::new() }
}

enum Task<'a> {
    Text(&'a str),
    QuotedText(&'a str),
    Number(&'a Int),
    Integer(&'a Int),
    BigInt(&'a BigInt),
    BigRat(&'a BigRat),
    Fixed(&'a Fixed),
    Bytes(&'a Bytes),
    Float(&'a Float),
    Process(&'a Proc),
    Node {
        tag: &'static str,
        children: Vec<Task<'a>>,
    },
    FinishNode {
        tag: &'static str,
        child_count: usize,
    },
    Module {
        name: &'a str,
        imports: Option<&'a DdlImports>,
        items: &'a [DdlModuleItem],
    },
    Theory {
        name: &'a str,
        parameters: &'a [DdlParam],
        body: &'a DdlTheoryExpr,
    },
    Param(&'a DdlParam),
    Path(&'a DdlPath),
    TheoryExpr(&'a DdlTheoryExpr),
    CatDecl(&'a DdlCatDecl),
    OptionSection(&'a DdlOptionSection),
    LimitEntry(&'a DdlLimitEntry),
    Export(&'a DdlExport),
    Replacement(&'a DdlReplacement),
    TermRule(&'a DdlTermRule),
    RegPiece(&'a DdlRegPiece),
    RegClassPiece(&'a DdlRegClassPiece),
    TermAttr(&'a DdlTermAttr),
    Binding(&'a DdlBinding),
    Sort(&'a DdlSort),
    SyntaxItem(&'a DdlSyntaxItem),
    Equation(&'a DdlEquation),
    Freshness(&'a DdlFreshness),
    Rewrite(&'a DdlRewrite),
    ProjectionRule(&'a DdlProjectionRule),
    ProjectionHead(&'a DdlProjectionRowHead),
    ProjectionBinding(&'a DdlProjectionBinding),
    ProjectionPremises(&'a DdlProjectionPremises),
    ProjectionPremise(&'a DdlProjectionPremise),
    Premise(&'a DdlPremise),
    PremiseInput(&'a DdlPremiseInput),
    RewriteBinding(&'a DdlRewriteBinding),
    RewriteContextBinding(&'a DdlRewriteContextBinding),
    RewriteContextType(&'a DdlRewriteContextType, bool),
    RuleAst(&'a DdlRuleAst),
}

fn context_unary_task<'a>(
    tag: &'static str,
    element: &'a DdlRewriteContextType,
    legacy_tag: Option<&'static str>,
) -> Task<'a> {
    if let Some(tag) = legacy_tag {
        if let DdlRewriteContextType::DdlRewriteContextCategory(name) = element {
            return Task::Node { tag, children: vec![Task::Text(name)] };
        }
    }
    Task::Node {
        tag,
        children: vec![Task::RewriteContextType(element, false)],
    }
}

#[cfg(test)]
#[path = "ddl_ast/carrier_tests.rs"]
mod carrier_tests;

#[cfg(test)]
#[path = "ddl_ast/context_tests.rs"]
mod context_tests;

#[cfg(test)]
#[path = "ddl_ast/admission_tests.rs"]
mod admission_tests;

#[cfg(test)]
mod tests {
    use super::decode_captured_string;
    use mettail_languages::rholang::Str;

    #[test]
    fn captured_string_decoding_matches_the_generated_rholang_literal_action() {
        assert_eq!(decode_captured_string(r#""rho:registry/a@1""#).unwrap(), "rho:registry/a@1");
        let raw = r#""a\\\"b\\\\c""#;
        let expected = "a\\\"b\\\\c";
        assert_eq!(decode_captured_string(raw).as_deref(), Ok(expected));
        assert_eq!(
            Str::parse_via_wpda(raw).expect("the generated parser accepts the string token"),
            Str::StringLit(expected.to_string())
        );
        let rendered = Str::StringLit(expected.to_string()).to_string();
        assert_eq!(rendered, raw);
        assert_eq!(
            Str::parse_via_wpda(&rendered).expect("the generated display output parses"),
            Str::StringLit(expected.to_string())
        );
        assert_eq!(decode_captured_string(r#""\n\t\x""#).unwrap(), r"\n\t\x");
        assert!(decode_captured_string("not-quoted").is_err());
    }
}
