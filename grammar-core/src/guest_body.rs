#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GuestBodyData {
    /// Explicit lexical handle reference before the category separator.
    pub selector_name: String,
    /// Explicit result category before the delimiter.
    pub category: String,
    /// The exact opener token text. This is retained independently from `tag`
    /// so generalized, structurally delimited host forms can preserve their
    /// complete header without reconstructing it from semantic fields.
    pub open_src: String,
    /// The verbatim guest-body source `source_slice(open.end, close.start)`.
    pub body_src: String,
    /// The `${…}` telescope, in first-occurrence order.
    pub holes: Vec<GuestBodyHole>,
    /// Ordered guest-text and hole terminals. This, not `body_src`, is the
    /// parser input for structural FLTs.
    pub pieces: Vec<GuestBodyPiece>,
    /// The exact closer token text.
    pub close_src: String,
    /// The opener's start position in the original source.
    pub position: usize,
}

/// L9-4: one `${name}` / `${name:Cat}` hole (see [`GuestBodyData`]).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GuestBodyHole {
    pub id: u32,
    pub name: String,
    pub category: Option<String>,
    pub first_occurrence: GuestBodySourceRange,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum GuestBodyPiece {
    Text {
        text: String,
        range: GuestBodySourceRange,
    },
    Hole {
        id: u32,
        range: GuestBodySourceRange,
    },
}

/// Half-open byte range relative to the beginning of `body_src`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct GuestBodySourceRange {
    pub start: usize,
    pub end: usize,
}
