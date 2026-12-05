//! DDL append receipts for the original token-kind writer, not another lexer.

use super::*;
use mettail_grammar_core::term_param_walk::{TermParamLeafKind, TermParamLeaves};
use mettail_prattail::lexer::{collect_terminal_observations, TerminalObservation as O};
use mettail_prattail::token_declarations::{
    prepare_literal_patterns, project_global_tokens, project_mode_token, TokenDeclarationFields,
    TokenDeclarationReader,
};
use mettail_prattail::wpda_owned::token_bindings::TokenObservationProducer;
use mettail_prattail::wpda_rule_analysis::authored::{collection_kind, AuthoredRuleReader};
use mettail_prattail::wpda_rule_analysis::binder::rule::{BinderRuleReader, BinderTypeObservation};
use mettail_prattail::wpda_rule_analysis::collection::kv_sep_for;

pub(super) struct Prepared {
    pub producer: TokenObservationProducer,
    pub source_variants: Vec<String>,
    /// Same original collected terminals feed the observation roster AND the
    /// existing Core fixed-token append sites (including arbitrary separators).
    pub terminals: BTreeSet<String>,
}

#[derive(Clone, Copy)]
enum SourceToken<'a> {
    Explicit(&'a TokenDecl),
    Literal(&'a LiteralDecl),
}

impl SourceToken<'_> {
    fn category(&self) -> Option<&str> {
        match self {
            Self::Explicit(token) => token.category.as_deref(),
            Self::Literal(token) => Some(&token.category),
        }
    }
}

struct Reader<'a> {
    schema: &'a LanguageSchema,
    names: Vec<&'a str>,
    tokens: Vec<SourceToken<'a>>,
}

impl TokenDeclarationReader for Reader<'_> {
    type Token = usize;
    type Output = TokenDeclarationFields;
    fn name(&self, source: usize) -> String {
        self.names[source].to_owned()
    }
    fn native_kind(&self, source: usize) -> Option<core::NativeKind> {
        self.tokens[source].category().and_then(|name| {
            self.schema
                .types
                .iter()
                .find(|ty| ty.name == name)
                .and_then(|ty| ty.native)
        })
    }
    fn pattern(&self, source: usize) -> String {
        match self.tokens[source] {
            SourceToken::Explicit(token) => token.pattern.clone(),
            SourceToken::Literal(token) => token.pattern.clone(),
        }
    }
    fn from_literals(&self, source: usize) -> bool {
        matches!(self.tokens[source], SourceToken::Literal(_))
    }
    fn category_native_type(&self, source: usize) -> Option<String> {
        self.tokens[source].category().and_then(|name| {
            self.schema
                .types
                .iter()
                .find(|ty| ty.name == name)
                .and_then(|ty| ty.native_type_spelling.clone())
        })
    }
    fn finish(&self, _: usize, fields: TokenDeclarationFields) -> Self::Output {
        fields
    }
}

fn direct_separator(
    reader: &AuthoredRuleReader<'_>,
    rule: core::AuthoredRuleId,
    name: &str,
    separator: &String,
    output: &mut BTreeSet<String>,
) -> bool {
    let Some(params) = reader.term_context(rule) else {
        return false;
    };
    if TermParamLeaves::new(reader, params, false).any(|leaf| {
        matches!(leaf.kind, TermParamLeafKind::MultiAbstraction { binder, .. }
            if reader.name_spelling(binder) == name)
    }) {
        output.extend(collect_terminal_observations([O::BinderCollection { separator }]));
        return true;
    }
    let found = TermParamLeaves::new(reader, params, false).find(|leaf| match leaf.kind {
        TermParamLeafKind::Simple { name: candidate, .. }
        | TermParamLeafKind::GuardBody { name: candidate, .. } => {
            reader.name_spelling(candidate) == name
        },
        TermParamLeafKind::Abstraction { binder, body, .. }
        | TermParamLeafKind::MultiAbstraction { binder, body, .. } => {
            reader.name_spelling(binder) == name || reader.name_spelling(body) == name
        },
    });
    let Some(TermParamLeafKind::Simple { ty, .. }) = found.map(|leaf| leaf.kind) else {
        return false;
    };
    let kind = match reader.ty(ty) {
        BinderTypeObservation::Collection { coll_type, .. } => coll_type,
        BinderTypeObservation::Map { .. } => collection_kind(core::CollectionKind::Map),
        _ => return false,
    };
    let key_val_separator = kv_sep_for(kind, || None);
    output.extend(collect_terminal_observations([O::Collection {
        separator,
        key_val_separator: key_val_separator.as_ref(),
    }]));
    true
}

fn term_observations(
    term: &TermDecl,
    reader: &AuthoredRuleReader<'_>,
    rule: core::AuthoredRuleId,
    output: &mut BTreeSet<String>,
) -> bool {
    if matches!(&term.body, TermBody::Bnf(items)
        if items.iter().any(|item| matches!(item, BnfNode::Collection { .. })))
    {
        return false;
    }
    collect_term_literals(&term.body, output, |node, output| match node {
        SyntaxNode::Separated(source, separator) => match source.as_ref() {
            SyntaxNode::Reference(name) => direct_separator(reader, rule, name, separator, output),
            SyntaxNode::Map { source, body, .. }
                if matches!(source.as_ref(), SyntaxNode::Zip(_, _))
                    && body.iter().all(|node| {
                        matches!(
                            node,
                            SyntaxNode::Literal(_)
                                | SyntaxNode::Reference(_)
                                | SyntaxNode::Token { .. }
                                | SyntaxNode::ForeignLanguage { .. }
                        )
                    }) =>
            {
                output.extend(collect_terminal_observations([O::Sep { separator }]));
                true
            },
            _ => false,
        },
        SyntaxNode::Map { source, .. } => {
            matches!(source.as_ref(), SyntaxNode::Reference(_) | SyntaxNode::Zip(_, _))
        },
        _ => true,
    })
}

fn collection_observations(collection: &CollectionDecl, output: &mut BTreeSet<String>) {
    let defaults = if collection.open.is_none()
        || collection.close.is_none()
        || collection.separator.is_none()
    {
        Some(match collection.kind {
            core::CollectionKind::List => core::collection_declaration::list_defaults(),
            core::CollectionKind::Bag => core::collection_declaration::bag_defaults(),
            core::CollectionKind::Set => core::collection_declaration::set_defaults(),
            core::CollectionKind::Map => core::collection_declaration::map_defaults(),
            core::CollectionKind::PathMap => core::collection_declaration::pathmap_defaults(),
        })
    } else {
        None
    };
    let open = collection.open.as_ref().unwrap_or_else(|| {
        &defaults
            .as_ref()
            .expect("missing opener selected defaults")
            .open
    });
    let close = collection.close.as_ref().unwrap_or_else(|| {
        &defaults
            .as_ref()
            .expect("missing closer selected defaults")
            .close
    });
    let separator = collection.separator.as_ref().unwrap_or_else(|| {
        &defaults
            .as_ref()
            .expect("missing separator selected defaults")
            .sep
    });
    let key_val_separator =
        kv_sep_for(collection_kind(collection.kind), || collection.key_value_separator.as_deref());
    let trimmed_open = open.trim_end_matches('(').to_owned();
    let paren = (trimmed_open != *open).then(|| "(".to_owned());
    output.extend(collect_terminal_observations(
        [O::Terminal(&trimmed_open)]
            .into_iter()
            .chain(paren.as_ref().map(O::Terminal))
            .chain([
                O::Collection {
                    separator,
                    key_val_separator: key_val_separator.as_ref(),
                },
                O::Terminal(close),
            ]),
    ));
}

pub(super) fn prepare(
    schema: &LanguageSchema,
    store: &core::AuthoredRuleStore,
    roots: &[u32],
) -> Result<Option<Prepared>, ValueDecodeError> {
    // Observe actual retained rules with the existing source binder traversal.
    // Even a flat BNF Binding is not silently treated as binder absence.
    let rule_reader = AuthoredRuleReader::new(store).map_err(|error| {
        ValueDecodeError::new("$", format!("token observation source: {error}"))
    })?;
    let has_binders = core::term_param_walk::declares_binder(
        &rule_reader,
        roots.iter().copied().map(core::AuthoredRuleId),
    );
    let header = store.declarations().ok_or_else(|| {
        ValueDecodeError::new("$", "token observation source omitted declarations")
    })?;
    let names = header
        .tokens
        .iter()
        .map(|token| match store.get(token.name.0) {
            Some(core::AuthoredNode::Name(name)) => Ok(name.spelling.as_str()),
            _ => Err(ValueDecodeError::new("$", "token observation source name is not retained")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let tokens = schema
        .tokens
        .iter()
        .map(SourceToken::Explicit)
        .chain(schema.literals.iter().map(SourceToken::Literal))
        .chain(
            schema
                .modes
                .iter()
                .flat_map(|mode| mode.tokens.iter().map(SourceToken::Explicit)),
        )
        .collect::<Vec<_>>();
    if names.len() != tokens.len() {
        return Err(ValueDecodeError::new(
            "$",
            "token observation source roster differs from declarations",
        ));
    }
    let reader = Reader { schema, names, tokens };
    let globals = schema.tokens.len() + schema.literals.len();
    let (patterns, origins, global) = project_global_tokens(&reader, 0..globals);
    let mut next = globals;
    let modes = schema
        .modes
        .iter()
        .map(|mode| {
            let rows = (next..next + mode.tokens.len())
                .map(|source| project_mode_token(&reader, source))
                .collect::<Vec<_>>();
            next += mode.tokens.len();
            rows
        })
        .collect::<Vec<_>>();
    let source_variants = global
        .iter()
        .zip(&origins.builtin_overrides)
        .map(|(token, family)| {
            family
                .map(str::to_owned)
                .unwrap_or_else(|| token.name.clone())
        })
        .chain(modes.iter().flatten().map(|token| token.name.clone()))
        .collect();
    let types = schema
        .types
        .iter()
        .map(|ty| mettail_prattail::lexer::TypeInfo {
            name: ty.name.clone(),
            language_name: schema.name.clone(),
            native_type_name: ty.native_type_spelling.clone(),
        })
        .collect::<Vec<_>>();
    let mut terminals = BTreeSet::new();
    for (term, root) in schema.terms.iter().zip(roots) {
        if !term_observations(term, &rule_reader, core::AuthoredRuleId(*root), &mut terminals) {
            return Ok(None);
        }
    }
    for collection in schema.types.iter().filter_map(|ty| ty.collection.as_ref()) {
        collection_observations(collection, &mut terminals);
    }
    let category_names = schema
        .types
        .iter()
        .filter(|ty| ty.admits_variables)
        .map(|ty| ty.name.clone())
        .collect::<Vec<_>>();
    let mut input = mettail_prattail::lexer::extract_terminals_from_source(
        &terminals,
        &types,
        has_binders,
        &category_names,
    );
    prepare_literal_patterns(&mut input, &patterns);
    let producer =
        TokenObservationProducer::for_metadata(&input, &global, modes.iter().map(Vec::as_slice));
    let terminals = input
        .terminals
        .iter()
        .map(|terminal| terminal.text.clone())
        .collect();
    Ok(Some(Prepared { producer, source_variants, terminals }))
}
