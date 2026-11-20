#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActionSource {
    Parameter {
        declaration_index: usize,
        syntax_index: usize,
    },
    Capture {
        syntax_index: usize,
    },
    Legacy {
        item_index: usize,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ActionOccurrence {
    pub input_index: usize,
    pub source: ActionSource,
}

impl ActionOccurrence {
    pub const fn parameter(
        input_index: usize,
        declaration_index: usize,
        syntax_index: usize,
    ) -> Self {
        Self {
            input_index,
            source: ActionSource::Parameter { declaration_index, syntax_index },
        }
    }

    pub const fn capture(input_index: usize, syntax_index: usize) -> Self {
        Self {
            input_index,
            source: ActionSource::Capture { syntax_index },
        }
    }

    pub const fn legacy(input_index: usize, item_index: usize) -> Self {
        Self {
            input_index,
            source: ActionSource::Legacy { item_index },
        }
    }
}

pub(crate) fn retained<const N: usize>(
    retain: bool,
    rows: [ActionOccurrence; N],
) -> Vec<ActionOccurrence> {
    if retain {
        rows.into_iter().collect()
    } else {
        Vec::new()
    }
}
