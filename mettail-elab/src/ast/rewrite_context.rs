use super::Ident;
use crate::canonical::{RhoValue, ValueDecodeError};
use crate::schema::rule_context::decode_rule_context_type;

#[derive(Clone, Debug)]
pub struct RewriteContextBinding {
    pub name: Ident,
    sort: RhoValue,
}

impl RewriteContextBinding {
    pub fn try_new(name: Ident, sort: RhoValue) -> Result<Self, ValueDecodeError> {
        Self::try_new_at(name, sort, "$.context.type")
    }

    pub(crate) fn try_new_at(
        name: Ident,
        sort: RhoValue,
        path: &str,
    ) -> Result<Self, ValueDecodeError> {
        decode_rule_context_type(&sort, path, true)?;
        Ok(Self { name, sort })
    }

    pub fn sort(&self) -> &RhoValue {
        &self.sort
    }

    pub fn render_sort(&self) -> String {
        super::value_type::render_type_value(&self.sort)
    }
}
