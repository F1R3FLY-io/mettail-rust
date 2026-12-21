//! The ground scalars of rholang as they are written in a term.
//!
//! The written forms are the literal tokens of
//! `rholang-tree-sitter/grammar.js` (lines 722 to 731 at rholang-rs
//! `360a286`), token for token:
//!
//! ```text
//! bool_literal         true | false
//! signed_int_literal   -?\d+i[1-9]\d*
//! unsigned_int_literal \d+u[1-9]\d*
//! bigint_literal       -?\d+n
//! bigrat_literal       -?\d+r
//! float_literal        -?(?:\d+\.\d*|\.\d+|\d+)(?:[eE][+-]?\d+)?f(?:32|64|128|256)
//! fixed_point_literal  -?(?:\d+\.\d*|\.\d+|\d+)p\d+
//! long_literal         -?\d+
//! string_literal       "([^"\\]|(\\[0nrt\\"])|(\\[0-9]+))*"
//! uri_literal          `[^`]+`
//! ```
//!
//! Nothing here decodes a value. The driver hands the node the kind and the
//! text as written, and the node's `normalize_ground` decides the stored
//! bytes.

use mettail_grammar_core::{BuiltinCarrier, Carrier, Category};

/// The fifteen ground scalar sorts, named as rholang names its simple types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum GroundKind {
    Bool,
    Int,
    String,
    Uri,
    ByteArray,
    Int32,
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    BigInt,
    BigRat,
    FixedPoint,
    Float64,
    Float32,
}

impl GroundKind {
    pub const ALL: [Self; 15] = [
        Self::Bool,
        Self::Int,
        Self::String,
        Self::Uri,
        Self::ByteArray,
        Self::Int32,
        Self::UInt8,
        Self::UInt16,
        Self::UInt32,
        Self::UInt64,
        Self::BigInt,
        Self::BigRat,
        Self::FixedPoint,
        Self::Float64,
        Self::Float32,
    ];

    /// The reserved sort name.
    pub fn name(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
            Self::Int => "Int",
            Self::String => "String",
            Self::Uri => "Uri",
            Self::ByteArray => "ByteArray",
            Self::Int32 => "Int32",
            Self::UInt8 => "UInt8",
            Self::UInt16 => "UInt16",
            Self::UInt32 => "UInt32",
            Self::UInt64 => "UInt64",
            Self::BigInt => "BigInt",
            Self::BigRat => "BigRat",
            Self::FixedPoint => "FixedPoint",
            Self::Float64 => "Float64",
            Self::Float32 => "Float32",
        }
    }

    pub fn of_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| kind.name() == name)
    }

    /// The ground kind of a sort: by its name if the name is reserved, and
    /// for a sort of another name by its carrier, which does not say a
    /// width.
    pub fn of(category: &Category) -> Option<Self> {
        if let Some(kind) = Self::of_name(&category.name) {
            return Some(kind);
        }
        match category.carrier {
            Carrier::Builtin(BuiltinCarrier::Boolean) => Some(Self::Bool),
            Carrier::Builtin(BuiltinCarrier::Integer) => Some(Self::Int),
            Carrier::Builtin(BuiltinCarrier::String) => Some(Self::String),
            Carrier::Builtin(BuiltinCarrier::Bytes) => Some(Self::ByteArray),
            Carrier::Builtin(BuiltinCarrier::Rational) => Some(Self::BigRat),
            Carrier::Builtin(BuiltinCarrier::FixedPoint) => Some(Self::FixedPoint),
            Carrier::Builtin(BuiltinCarrier::Float) => Some(Self::Float64),
            _ => None,
        }
    }
}

/// Which literal token of rholang a written scalar is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroundForm {
    Bool,
    Long,
    SignedInt,
    UnsignedInt,
    BigInt,
    BigRat,
    Float,
    FixedPoint,
    String,
    Uri,
}

impl GroundForm {
    /// Whether a literal of this form can be a value of the kind.
    pub fn may_be(self, kind: GroundKind) -> bool {
        use GroundKind as K;
        match self {
            Self::Bool => kind == K::Bool,
            Self::Long => kind == K::Int,
            Self::SignedInt => matches!(kind, K::Int | K::Int32),
            Self::UnsignedInt => matches!(kind, K::UInt8 | K::UInt16 | K::UInt32 | K::UInt64),
            Self::BigInt => kind == K::BigInt,
            Self::BigRat => kind == K::BigRat,
            Self::Float => matches!(kind, K::Float64 | K::Float32),
            Self::FixedPoint => kind == K::FixedPoint,
            Self::String => kind == K::String,
            Self::Uri => kind == K::Uri,
        }
    }
}

fn digits(bytes: &[u8], from: usize) -> usize {
    bytes[from.min(bytes.len())..]
        .iter()
        .take_while(|byte| byte.is_ascii_digit())
        .count()
}

fn width(bytes: &[u8], from: usize) -> usize {
    match bytes.get(from) {
        Some(b'1'..=b'9') => 1 + digits(bytes, from + 1),
        _ => 0,
    }
}

fn string_length(text: &str) -> usize {
    let bytes = text.as_bytes();
    if bytes.first() != Some(&b'"') {
        return 0;
    }
    let mut at = 1;
    while let Some(byte) = bytes.get(at) {
        match byte {
            b'"' => return at + 1,
            b'\\' => match bytes.get(at + 1) {
                Some(b'0' | b'n' | b'r' | b't' | b'\\' | b'"') => at += 2,
                Some(b'1'..=b'9') => at += 1 + digits(bytes, at + 1),
                _ => return 0,
            },
            _ => at += 1,
        }
    }
    0
}

fn uri_length(text: &str) -> usize {
    let bytes = text.as_bytes();
    if bytes.first() != Some(&b'`') {
        return 0;
    }
    match bytes[1..].iter().position(|byte| *byte == b'`') {
        Some(0) | None => 0,
        Some(inner) => inner + 2,
    }
}

/// Every literal token of rholang that begins `text`, with its length. A
/// form appears once, at the one length its pattern matches.
pub fn matches(text: &str) -> Vec<(GroundForm, usize)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    for (word, form) in [("true", GroundForm::Bool), ("false", GroundForm::Bool)] {
        if text.starts_with(word) {
            found.push((form, word.len()));
        }
    }
    let string = string_length(text);
    if string > 0 {
        found.push((GroundForm::String, string));
    }
    let uri = uri_length(text);
    if uri > 0 {
        found.push((GroundForm::Uri, uri));
    }
    let negative = bytes.first() == Some(&b'-');
    let from = usize::from(negative);
    let whole = digits(bytes, from);
    let after = from + whole;
    if whole > 0 {
        found.push((GroundForm::Long, after));
        match bytes.get(after) {
            Some(b'i') => {
                let bits = width(bytes, after + 1);
                if bits > 0 {
                    found.push((GroundForm::SignedInt, after + 1 + bits));
                }
            },
            Some(b'u') if !negative => {
                let bits = width(bytes, after + 1);
                if bits > 0 {
                    found.push((GroundForm::UnsignedInt, after + 1 + bits));
                }
            },
            Some(b'n') => found.push((GroundForm::BigInt, after + 1)),
            Some(b'r') => found.push((GroundForm::BigRat, after + 1)),
            _ => {},
        }
    }
    let mantissa = match (whole, bytes.get(after)) {
        (0, Some(b'.')) => match digits(bytes, after + 1) {
            0 => None,
            fraction => Some(after + 1 + fraction),
        },
        (0, _) => None,
        (_, Some(b'.')) => Some(after + 1 + digits(bytes, after + 1)),
        _ => Some(after),
    };
    if let Some(mantissa) = mantissa {
        if bytes.get(mantissa) == Some(&b'p') {
            let scale = digits(bytes, mantissa + 1);
            if scale > 0 {
                found.push((GroundForm::FixedPoint, mantissa + 1 + scale));
            }
        }
        let exponent = match bytes.get(mantissa) {
            Some(b'e' | b'E') => {
                let sign = usize::from(matches!(bytes.get(mantissa + 1), Some(b'+' | b'-')));
                match digits(bytes, mantissa + 1 + sign) {
                    0 => None,
                    power => Some(mantissa + 1 + sign + power),
                }
            },
            _ => Some(mantissa),
        };
        if let Some(exponent) = exponent {
            if bytes.get(exponent) == Some(&b'f') {
                let rest = &text[exponent + 1..];
                for bits in ["128", "256", "32", "64"] {
                    if rest.starts_with(bits) {
                        found.push((GroundForm::Float, exponent + 1 + bits.len()));
                        break;
                    }
                }
            }
        }
    }
    found
}

/// The ground kind a written literal has by its form, or the node's own
/// refusal for a width the node does not have. Whether the value fits its
/// kind is not looked at: that is the node's, from the same text.
pub fn kind(form: GroundForm, written: &str) -> Result<GroundKind, String> {
    use GroundKind as K;
    Ok(match form {
        GroundForm::Bool => K::Bool,
        GroundForm::Long => K::Int,
        GroundForm::BigInt => K::BigInt,
        GroundForm::BigRat => K::BigRat,
        GroundForm::FixedPoint => K::FixedPoint,
        GroundForm::String => K::String,
        GroundForm::Uri => K::Uri,
        GroundForm::SignedInt | GroundForm::UnsignedInt => {
            let sign = if form == GroundForm::SignedInt {
                'i'
            } else {
                'u'
            };
            let (value, bits) = written.rsplit_once(sign).unwrap_or((written, ""));
            match (sign, bits) {
                ('i', "64") => K::Int,
                ('i', "32") => K::Int32,
                ('u', "64") => K::UInt64,
                ('u', "32") => K::UInt32,
                ('u', "16") => K::UInt16,
                ('u', "8") => K::UInt8,
                _ => {
                    return Err(format!(
                        "Integer width {sign}{bits} is not supported by this interpreter: only \
                         i32, i64, u8, u16, u32 and u64 integers are supported, found \
                         {value}{sign}{bits}"
                    ))
                },
            }
        },
        GroundForm::Float => {
            let (value, bits) = written.rsplit_once('f').unwrap_or((written, ""));
            match bits {
                "64" => K::Float64,
                "32" => K::Float32,
                _ => {
                    return Err(format!(
                        "Float width f{bits} is not supported: only f32 and f64 floats are \
                         supported, found {value}f{bits}"
                    ))
                },
            }
        },
    })
}
