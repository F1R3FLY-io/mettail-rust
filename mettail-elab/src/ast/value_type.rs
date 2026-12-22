//! Complete value types of term fields, binders and equation contexts.

use super::{CollKind, Ident, Sort};
use crate::canonical::{RhoValue, ValueDecodeError};

/// A complete value type in its canonical value form.
///
/// The value is a base name (a category such as `"Proc"`, or a rewrite graph
/// such as `"R"`) or a tagged list: `["arrow", "R", "R"]` for `[R -> R]`,
/// `["vec", ["vec", "Proc"]]` for `List(List(Proc))`, `["rewrite", "Proc"]`
/// for `Rewrite(Proc)`, and so on. Construction checks the value with the
/// value-type decoder of the canonical schema, so every held value renders and
/// lowers through one grammar.
///
/// The legacy sorts (`Proc`, `HashBag(Proc)`, `Set(Proc)`, `List(Proc)`) and
/// the legacy scope `[A -> B]` keep their own AST forms; [`Self::legacy_sort`]
/// and [`Self::legacy_scope`] recognize them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueType(RhoValue);

impl ValueType {
    pub fn try_new(value: RhoValue) -> Result<Self, ValueDecodeError> {
        Self::try_new_at(value, "$.type")
    }

    pub(crate) fn try_new_at(value: RhoValue, path: &str) -> Result<Self, ValueDecodeError> {
        crate::schema::validate_value_type(&value, path)?;
        Ok(Self(value))
    }

    pub fn value(&self) -> &RhoValue {
        &self.0
    }

    /// The module spelling of this type, for example `[R -> R]`.
    pub fn render(&self) -> String {
        render_type_value(&self.0)
    }

    /// The legacy sort that this type spells: a bare base name, or a bag, a
    /// set or a list of a bare base name.
    pub fn legacy_sort(&self) -> Option<Sort> {
        match &self.0 {
            RhoValue::String(category) => Some(Sort::Cat(category.clone())),
            RhoValue::List(fields) => match fields.as_slice() {
                [RhoValue::String(tag), RhoValue::String(of)] => {
                    let kind = match tag.as_str() {
                        "bag" => CollKind::HashBag,
                        "set" => CollKind::Set,
                        "vec" => CollKind::List,
                        _ => return None,
                    };
                    Some(Sort::Coll { kind, of: of.clone() })
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether this type is a map from one bare base name to another. A key
    /// or a value that is itself a collection is not one.
    pub fn is_map(&self) -> bool {
        match &self.0 {
            RhoValue::List(fields) => matches!(
                fields.as_slice(),
                [RhoValue::String(tag), RhoValue::String(_), RhoValue::String(_)] if tag == "map"
            ),
            _ => false,
        }
    }

    /// Whether this type is a path map.
    pub fn is_path_map(&self) -> bool {
        match &self.0 {
            RhoValue::List(fields) => {
                matches!(fields.first(), Some(RhoValue::String(tag)) if tag == "pathmap")
            },
            _ => false,
        }
    }

    /// The legacy scope `[from -> to]` that this type spells: an arrow
    /// between two bare base names.
    pub fn legacy_scope(&self) -> Option<(Ident, Ident)> {
        let RhoValue::List(fields) = &self.0 else {
            return None;
        };
        match fields.as_slice() {
            [RhoValue::String(tag), RhoValue::String(from), RhoValue::String(to)]
                if tag == "arrow" =>
            {
                Some((from.clone(), to.clone()))
            },
            _ => None,
        }
    }

    /// Whether this type is a scope type `[A -> B]`.
    pub fn is_scope(&self) -> bool {
        match &self.0 {
            RhoValue::List(fields) => {
                matches!(fields.first(), Some(RhoValue::String(tag)) if tag == "arrow")
            },
            _ => false,
        }
    }

    /// Every base name of this type (categories and rewrite graphs), in
    /// source order.
    pub fn base_names(&self) -> Vec<&str> {
        let mut names = Vec::new();
        let mut work = vec![&self.0];
        while let Some(value) = work.pop() {
            match value {
                RhoValue::String(name) => names.push(name.as_str()),
                RhoValue::List(fields) => work.extend(fields.iter().skip(1).rev()),
                _ => {},
            }
        }
        names
    }

    /// Rename the base name `from` to `to` at every position.
    pub(crate) fn rename_base(&mut self, from: &str, to: &str) {
        rename_type_value(&mut self.0, from, to);
    }
}

/// Render one validated complete type value in module notation. The caller
/// guarantees validation; every value of [`ValueType`] and of a rewrite
/// context binding is validated on construction.
pub(super) fn render_type_value(value: &RhoValue) -> String {
    enum Task<'a> {
        Visit(&'a RhoValue),
        Text(&'static str),
    }
    let mut tasks = vec![Task::Visit(value)];
    let mut output = String::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Text(text) => output.push_str(text),
            Task::Visit(RhoValue::String(name)) => output.push_str(name),
            Task::Visit(RhoValue::List(values)) => {
                let RhoValue::String(tag) = &values[0] else {
                    unreachable!("types are validated on construction");
                };
                match tag.as_str() {
                    "arrow" => {
                        tasks.push(Task::Text("]"));
                        tasks.push(Task::Visit(&values[2]));
                        tasks.push(Task::Text(" -> "));
                        tasks.push(Task::Visit(&values[1]));
                        tasks.push(Task::Text("["));
                    },
                    "multi" => {
                        tasks.push(Task::Text("*"));
                        tasks.push(Task::Visit(&values[1]));
                    },
                    "bag" | "set" | "vec" | "map" | "pathmap" | "rewrite" => {
                        let name = match tag.as_str() {
                            "bag" => "HashBag(",
                            "set" => "Set(",
                            "vec" => "List(",
                            "map" => "Map(",
                            "pathmap" => "PathMap(",
                            _ => "Rewrite(",
                        };
                        tasks.push(Task::Text(")"));
                        if values.len() == 3 {
                            tasks.push(Task::Visit(&values[2]));
                            tasks.push(Task::Text(", "));
                        }
                        tasks.push(Task::Visit(&values[1]));
                        tasks.push(Task::Text(name));
                    },
                    _ => unreachable!("types are validated on construction"),
                }
            },
            Task::Visit(_) => unreachable!("types are validated on construction"),
        }
    }
    output
}

/// Rename the base name `from` to `to` at every position of one validated
/// complete type value. Tags are never renamed.
pub(super) fn rename_type_value(value: &mut RhoValue, from: &str, to: &str) {
    let mut work = vec![value];
    while let Some(value) = work.pop() {
        match value {
            RhoValue::String(name) => {
                if name == from {
                    *name = to.to_owned();
                }
            },
            RhoValue::List(fields) => work.extend(fields.iter_mut().skip(1)),
            _ => {},
        }
    }
}
