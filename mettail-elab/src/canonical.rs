//! Canonical Rholang-value projection and `GrammarCore` lowering.

use crate::ast::{
    Ast, Binding, CollKind, Equation, Item, NativeLiteral, ProjectionBinding, ProjectionBody,
    ProjectionDecl, ProjectionDirection, ProjectionPremise, RewriteBinding, RewriteContextBinding,
    RewriteDecl, RewritePremise, Sort, TermAssociativity, TermRule,
};
use crate::lex::Span;
use crate::pres::{CatEntry, ElemId, EqEntry, Presentation, RwEntry, TermEntry};
pub use crate::schema::stored_layouts::prepare_source_stored_layouts;
use mettail_grammar_core as core;
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;

/// The subset of ordinary Rholang values used by the `language/2` schema.
pub enum RhoValue {
    Map(BTreeMap<String, RhoValue>),
    List(Vec<RhoValue>),
    String(String),
    Bytes(Vec<u8>),
    Integer(i128),
    /// Minimal signed big-endian two's-complement bytes, as in `GBigInt`.
    BigInt(Vec<u8>),
    /// Reduced numerator and positive denominator, using `GBigRational` bytes.
    BigRat {
        numerator: Vec<u8>,
        denominator: Vec<u8>,
    },
    /// `GFixedPoint`'s unscaled signed integer and declared scale.
    FixedPoint {
        unscaled: Vec<u8>,
        scale: u32,
    },
    FloatBits(u64),
    Boolean(bool),
    Nil,
}

impl Clone for RhoValue {
    fn clone(&self) -> Self {
        enum Task<'a> {
            Visit(&'a RhoValue),
            FinishList(usize),
            FinishMap(Vec<&'a str>),
        }

        let mut tasks = vec![Task::Visit(self)];
        let mut values = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(RhoValue::Map(map)) => {
                    let keys: Vec<_> = map.keys().map(String::as_str).collect();
                    tasks.push(Task::FinishMap(keys));
                    tasks.extend(map.values().rev().map(Task::Visit));
                },
                Task::Visit(RhoValue::List(list)) => {
                    tasks.push(Task::FinishList(list.len()));
                    tasks.extend(list.iter().rev().map(Task::Visit));
                },
                Task::Visit(RhoValue::String(value)) => {
                    values.push(RhoValue::String(value.clone()));
                },
                Task::Visit(RhoValue::Bytes(value)) => values.push(RhoValue::Bytes(value.clone())),
                Task::Visit(RhoValue::Integer(value)) => values.push(RhoValue::Integer(*value)),
                Task::Visit(RhoValue::BigInt(value)) => {
                    values.push(RhoValue::BigInt(value.clone()))
                },
                Task::Visit(RhoValue::BigRat { numerator, denominator }) => {
                    values.push(RhoValue::BigRat {
                        numerator: numerator.clone(),
                        denominator: denominator.clone(),
                    })
                },
                Task::Visit(RhoValue::FixedPoint { unscaled, scale }) => {
                    values.push(RhoValue::FixedPoint {
                        unscaled: unscaled.clone(),
                        scale: *scale,
                    })
                },
                Task::Visit(RhoValue::FloatBits(bits)) => values.push(RhoValue::FloatBits(*bits)),
                Task::Visit(RhoValue::Boolean(value)) => values.push(RhoValue::Boolean(*value)),
                Task::Visit(RhoValue::Nil) => values.push(RhoValue::Nil),
                Task::FinishList(length) => {
                    let start = values.len() - length;
                    let children = values.drain(start..).collect();
                    values.push(RhoValue::List(children));
                },
                Task::FinishMap(keys) => {
                    let start = values.len() - keys.len();
                    let children: Vec<_> = values.drain(start..).collect();
                    values.push(RhoValue::Map(
                        keys.into_iter().map(str::to_string).zip(children).collect(),
                    ));
                },
            }
        }
        values
            .pop()
            .expect("RhoValue clone machine produces one value")
    }
}

impl PartialEq for RhoValue {
    fn eq(&self, other: &Self) -> bool {
        let mut work = vec![(self, other)];
        while let Some((left, right)) = work.pop() {
            match (left, right) {
                (RhoValue::Map(left), RhoValue::Map(right)) => {
                    if left.len() != right.len() {
                        return false;
                    }
                    for ((left_key, left_value), (right_key, right_value)) in
                        left.iter().zip(right.iter()).rev()
                    {
                        if left_key != right_key {
                            return false;
                        }
                        work.push((left_value, right_value));
                    }
                },
                (RhoValue::List(left), RhoValue::List(right)) => {
                    if left.len() != right.len() {
                        return false;
                    }
                    work.extend(left.iter().zip(right.iter()).rev());
                },
                (RhoValue::String(left), RhoValue::String(right)) if left == right => {},
                (RhoValue::Bytes(left), RhoValue::Bytes(right)) if left == right => {},
                (RhoValue::Integer(left), RhoValue::Integer(right)) if left == right => {},
                (RhoValue::BigInt(left), RhoValue::BigInt(right)) if left == right => {},
                (
                    RhoValue::BigRat { numerator: ln, denominator: ld },
                    RhoValue::BigRat { numerator: rn, denominator: rd },
                ) if ln == rn && ld == rd => {},
                (
                    RhoValue::FixedPoint { unscaled: lu, scale: ls },
                    RhoValue::FixedPoint { unscaled: ru, scale: rs },
                ) if lu == ru && ls == rs => {},
                (RhoValue::FloatBits(left), RhoValue::FloatBits(right)) if left == right => {},
                (RhoValue::Boolean(left), RhoValue::Boolean(right)) if left == right => {},
                (RhoValue::Nil, RhoValue::Nil) => {},
                _ => return false,
            }
        }
        true
    }
}

impl Eq for RhoValue {}

impl Ord for RhoValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.canonical_bytes().cmp(&other.canonical_bytes())
    }
}

impl PartialOrd for RhoValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for RhoValue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        enum Task<'a> {
            Value(&'a RhoValue),
            Key(&'a str),
            Text(&'static str),
        }

        let mut tasks = vec![Task::Value(self)];
        while let Some(task) = tasks.pop() {
            match task {
                Task::Text(text) => formatter.write_str(text)?,
                Task::Key(key) => write!(formatter, "{key:?}")?,
                Task::Value(RhoValue::Map(values)) => {
                    formatter.write_str("Map({")?;
                    tasks.push(Task::Text("})"));
                    for (index, (key, value)) in values.iter().enumerate().rev() {
                        tasks.push(Task::Value(value));
                        tasks.push(Task::Text(": "));
                        tasks.push(Task::Key(key));
                        if index > 0 {
                            tasks.push(Task::Text(", "));
                        }
                    }
                },
                Task::Value(RhoValue::List(values)) => {
                    formatter.write_str("List([")?;
                    tasks.push(Task::Text("])"));
                    for (index, value) in values.iter().enumerate().rev() {
                        tasks.push(Task::Value(value));
                        if index > 0 {
                            tasks.push(Task::Text(", "));
                        }
                    }
                },
                Task::Value(RhoValue::String(value)) => {
                    write!(formatter, "String({value:?})")?;
                },
                Task::Value(RhoValue::Bytes(value)) => {
                    write!(formatter, "Bytes({value:?})")?;
                },
                Task::Value(RhoValue::Integer(value)) => {
                    write!(formatter, "Integer({value:?})")?;
                },
                Task::Value(RhoValue::BigInt(value)) => {
                    write!(formatter, "BigInt({:?})", BigInt::from_signed_bytes_be(value))?;
                },
                Task::Value(RhoValue::BigRat { numerator, denominator }) => {
                    write!(
                        formatter,
                        "BigRat({:?}/{:?})",
                        BigInt::from_signed_bytes_be(numerator),
                        BigInt::from_signed_bytes_be(denominator)
                    )?;
                },
                Task::Value(RhoValue::FixedPoint { unscaled, scale }) => {
                    write!(
                        formatter,
                        "FixedPoint({:?}, {scale})",
                        BigInt::from_signed_bytes_be(unscaled)
                    )?;
                },
                Task::Value(RhoValue::FloatBits(value)) => {
                    write!(formatter, "FloatBits({value:?})")?;
                },
                Task::Value(RhoValue::Boolean(value)) => {
                    write!(formatter, "Boolean({value:?})")?;
                },
                Task::Value(RhoValue::Nil) => formatter.write_str("Nil")?,
            }
        }
        Ok(())
    }
}

impl Drop for RhoValue {
    fn drop(&mut self) {
        let mut work = Vec::new();
        detach_rho_children(self, &mut work);
        while let Some(mut value) = work.pop() {
            detach_rho_children(&mut value, &mut work);
        }
    }
}

fn detach_rho_children(value: &mut RhoValue, work: &mut Vec<RhoValue>) {
    match value {
        RhoValue::Map(values) => {
            work.extend(std::mem::take(values).into_values());
        },
        RhoValue::List(values) => work.append(values),
        RhoValue::String(_)
        | RhoValue::Bytes(_)
        | RhoValue::Integer(_)
        | RhoValue::BigInt(_)
        | RhoValue::BigRat { .. }
        | RhoValue::FixedPoint { .. }
        | RhoValue::FloatBits(_)
        | RhoValue::Boolean(_)
        | RhoValue::Nil => {},
    }
}

pub const MAX_CANONICAL_VALUE_NODES: usize = 1_000_000;
pub const MAX_CANONICAL_COLLECTION_ITEMS: usize = 1_000_000;
pub const MAX_CANONICAL_STRING_BYTES: usize = 4 * 1024 * 1024;
pub const MAX_CANONICAL_TOTAL_STRING_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_CANONICAL_BYTE_ARRAY_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_CANONICAL_TOTAL_BYTE_ARRAY_BYTES: usize = 64 * 1024 * 1024;

impl RhoValue {
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut output = Vec::new();
        encode_value(self, &mut output);
        output
    }

    pub fn fingerprint(&self) -> [u8; 32] {
        *blake3::hash(&self.canonical_bytes()).as_bytes()
    }
}

/// Why a byte string is not the canonical encoding of a [`RhoValue`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonicalBytesError {
    /// The input ended inside a value.
    Truncated,
    /// A byte that starts no value.
    UnknownTag(u8),
    /// A length that exceeds the bytes that remain.
    LengthOutOfRange,
    /// A string or map key that is not UTF-8.
    InvalidUtf8,
    /// Map keys that are not strictly ascending.
    UnorderedMapKeys,
    /// Bytes after the end of the value.
    TrailingBytes,
}

impl std::fmt::Display for CanonicalBytesError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Truncated => write!(f, "canonical value bytes end inside a value"),
            Self::UnknownTag(tag) => write!(f, "canonical value bytes hold unknown tag {tag:#04x}"),
            Self::LengthOutOfRange => write!(f, "canonical value bytes hold a length past the end"),
            Self::InvalidUtf8 => write!(f, "canonical value bytes hold a string that is not UTF-8"),
            Self::UnorderedMapKeys => {
                write!(f, "canonical value bytes hold map keys that are not strictly ascending")
            },
            Self::TrailingBytes => write!(f, "canonical value bytes continue past the value"),
        }
    }
}

impl std::error::Error for CanonicalBytesError {}

impl RhoValue {
    /// Decode the output of [`RhoValue::canonical_bytes`].
    ///
    /// The decoder accepts exactly the canonical encoding: map keys must be
    /// strictly ascending, every length must fit the remaining input, and no
    /// byte may follow the value. So `from_canonical_bytes(b)` succeeds only
    /// if `canonical_bytes()` of the result is `b` again, and the fingerprint
    /// of the result is the BLAKE3 hash of `b`. It does not recurse, and it
    /// allocates no more than the input's own length allows.
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<RhoValue, CanonicalBytesError> {
        enum Frame {
            List { remaining: usize, items: Vec<RhoValue> },
            Map { remaining: usize, entries: BTreeMap<String, RhoValue>, key: Option<String> },
        }

        struct Reader<'a> {
            bytes: &'a [u8],
            at: usize,
        }

        impl<'a> Reader<'a> {
            fn take(&mut self, count: usize) -> Result<&'a [u8], CanonicalBytesError> {
                let end = self.at.checked_add(count).ok_or(CanonicalBytesError::LengthOutOfRange)?;
                let slice = self.bytes.get(self.at..end).ok_or(CanonicalBytesError::Truncated)?;
                self.at = end;
                Ok(slice)
            }

            fn array<const N: usize>(&mut self) -> Result<[u8; N], CanonicalBytesError> {
                let mut out = [0_u8; N];
                out.copy_from_slice(self.take(N)?);
                Ok(out)
            }

            fn len(&mut self) -> Result<usize, CanonicalBytesError> {
                let value = u64::from_be_bytes(self.array()?);
                let value =
                    usize::try_from(value).map_err(|_| CanonicalBytesError::LengthOutOfRange)?;
                if value > self.bytes.len() - self.at {
                    return Err(CanonicalBytesError::LengthOutOfRange);
                }
                Ok(value)
            }

            fn blob(&mut self) -> Result<Vec<u8>, CanonicalBytesError> {
                let count = self.len()?;
                Ok(self.take(count)?.to_vec())
            }

            fn string(&mut self) -> Result<String, CanonicalBytesError> {
                String::from_utf8(self.blob()?).map_err(|_| CanonicalBytesError::InvalidUtf8)
            }
        }

        fn next_key(
            reader: &mut Reader<'_>,
            entries: &BTreeMap<String, RhoValue>,
        ) -> Result<String, CanonicalBytesError> {
            let key = reader.string()?;
            match entries.last_key_value() {
                Some((last, _)) if *last >= key => Err(CanonicalBytesError::UnorderedMapKeys),
                _ => Ok(key),
            }
        }

        let mut reader = Reader { bytes, at: 0 };
        let mut frames: Vec<Frame> = Vec::new();
        let value = loop {
            let tag = reader.array::<1>()?[0];
            let mut done = match tag {
                b'm' => {
                    let remaining = reader.len()?;
                    let entries = BTreeMap::new();
                    if remaining == 0 {
                        Some(RhoValue::Map(entries))
                    } else {
                        let key = Some(next_key(&mut reader, &entries)?);
                        frames.push(Frame::Map { remaining, entries, key });
                        None
                    }
                },
                b'l' => {
                    let remaining = reader.len()?;
                    if remaining == 0 {
                        Some(RhoValue::List(Vec::new()))
                    } else {
                        frames.push(Frame::List { remaining, items: Vec::new() });
                        None
                    }
                },
                b's' => Some(RhoValue::String(reader.string()?)),
                b'b' => Some(RhoValue::Bytes(reader.blob()?)),
                b'i' => Some(RhoValue::Integer(i128::from_be_bytes(reader.array()?))),
                b'I' => Some(RhoValue::BigInt(reader.blob()?)),
                b'R' => {
                    let numerator = reader.blob()?;
                    let denominator = reader.blob()?;
                    Some(RhoValue::BigRat { numerator, denominator })
                },
                b'F' => {
                    let unscaled = reader.blob()?;
                    let scale = u32::from_be_bytes(reader.array()?);
                    Some(RhoValue::FixedPoint { unscaled, scale })
                },
                b'd' => Some(RhoValue::FloatBits(u64::from_be_bytes(reader.array()?))),
                b't' => Some(RhoValue::Boolean(true)),
                b'f' => Some(RhoValue::Boolean(false)),
                b'n' => Some(RhoValue::Nil),
                other => return Err(CanonicalBytesError::UnknownTag(other)),
            };

            while let Some(value) = done.take() {
                match frames.pop() {
                    None => {
                        done = Some(value);
                        break;
                    },
                    Some(Frame::List { remaining, mut items }) => {
                        items.push(value);
                        if remaining == 1 {
                            done = Some(RhoValue::List(items));
                        } else {
                            frames.push(Frame::List { remaining: remaining - 1, items });
                        }
                    },
                    Some(Frame::Map { remaining, mut entries, key }) => {
                        let key = key.expect("a map frame waiting for a value holds its key");
                        entries.insert(key, value);
                        if remaining == 1 {
                            done = Some(RhoValue::Map(entries));
                        } else {
                            let key = Some(next_key(&mut reader, &entries)?);
                            frames.push(Frame::Map { remaining: remaining - 1, entries, key });
                        }
                    },
                }
            }
            if let Some(value) = done {
                break value;
            }
        };
        if reader.at != bytes.len() {
            return Err(CanonicalBytesError::TrailingBytes);
        }
        Ok(value)
    }
}

fn encode_value(value: &RhoValue, output: &mut Vec<u8>) {
    enum Task<'a> {
        Value(&'a RhoValue),
        Key(&'a str),
    }

    let mut tasks = vec![Task::Value(value)];
    while let Some(task) = tasks.pop() {
        match task {
            Task::Key(key) => put_string(key, output),
            Task::Value(RhoValue::Map(values)) => {
                output.push(b'm');
                put_len(values.len(), output);
                for (key, value) in values.iter().rev() {
                    tasks.push(Task::Value(value));
                    tasks.push(Task::Key(key));
                }
            },
            Task::Value(RhoValue::List(values)) => {
                output.push(b'l');
                put_len(values.len(), output);
                tasks.extend(values.iter().rev().map(Task::Value));
            },
            Task::Value(RhoValue::String(value)) => {
                output.push(b's');
                put_string(value, output);
            },
            Task::Value(RhoValue::Bytes(value)) => {
                output.push(b'b');
                put_len(value.len(), output);
                output.extend_from_slice(value);
            },
            Task::Value(RhoValue::Integer(value)) => {
                output.push(b'i');
                output.extend_from_slice(&value.to_be_bytes());
            },
            Task::Value(RhoValue::BigInt(value)) => {
                output.push(b'I');
                put_len(value.len(), output);
                output.extend_from_slice(value);
            },
            Task::Value(RhoValue::BigRat { numerator, denominator }) => {
                output.push(b'R');
                put_len(numerator.len(), output);
                output.extend_from_slice(numerator);
                put_len(denominator.len(), output);
                output.extend_from_slice(denominator);
            },
            Task::Value(RhoValue::FixedPoint { unscaled, scale }) => {
                output.push(b'F');
                put_len(unscaled.len(), output);
                output.extend_from_slice(unscaled);
                output.extend_from_slice(&scale.to_be_bytes());
            },
            Task::Value(RhoValue::FloatBits(bits)) => {
                output.push(b'd');
                output.extend_from_slice(&bits.to_be_bytes());
            },
            Task::Value(RhoValue::Boolean(value)) => {
                output.push(if *value { b't' } else { b'f' });
            },
            Task::Value(RhoValue::Nil) => output.push(b'n'),
        }
    }
}

/// Admit an ordinary Rholang value before any schema-specific traversal.
/// This is shared by direct values, `Data(v)`, and Registry-resolved values.
pub fn admit_canonical_value(value: &RhoValue) -> Result<(), ValueDecodeError> {
    admit_canonical_value_impl(value, true)
}

/// Charge every resource in a structural DDL envelope without treating its
/// fixed ABI lists and tags as recursive grammar constructors.
///
/// The wire decoder must subsequently enforce the semantic DDL depth and call
/// [`admit_canonical_value`] for every opaque `Data(v)` payload. Keeping this
/// function crate-private prevents schema decoders from accidentally bypassing
/// canonical-value depth admission.
pub(crate) fn admit_canonical_value_resources(value: &RhoValue) -> Result<(), ValueDecodeError> {
    admit_canonical_value_impl(value, false)
}

fn admit_canonical_value_impl(
    value: &RhoValue,
    enforce_canonical_depth: bool,
) -> Result<(), ValueDecodeError> {
    let mut work = vec![(value, 1usize)];
    let mut nodes = 0usize;
    let mut collection_items = 0usize;
    let mut total_string_bytes = 0usize;
    let mut total_byte_array_bytes = 0usize;
    while let Some((value, depth)) = work.pop() {
        nodes = nodes
            .checked_add(1)
            .ok_or_else(|| ValueDecodeError::new("$", "canonical value node count overflowed"))?;
        if nodes > MAX_CANONICAL_VALUE_NODES {
            return Err(ValueDecodeError::new(
                "$",
                format!("canonical value exceeds {MAX_CANONICAL_VALUE_NODES} nodes"),
            ));
        }
        if enforce_canonical_depth && depth > crate::parse::MAX_DDL_STRUCTURAL_DEPTH {
            return Err(ValueDecodeError::new(
                "$",
                format!(
                    "canonical value nesting exceeds {}",
                    crate::parse::MAX_DDL_STRUCTURAL_DEPTH
                ),
            ));
        }
        match value {
            RhoValue::Map(values) => {
                collection_items = collection_items.checked_add(values.len()).ok_or_else(|| {
                    ValueDecodeError::new("$", "canonical collection item count overflowed")
                })?;
                let child_depth = depth.checked_add(1).ok_or_else(|| {
                    ValueDecodeError::new("$", "canonical value depth overflowed")
                })?;
                for (key, value) in values.iter().rev() {
                    account_canonical_string(key, &mut total_string_bytes)?;
                    work.push((value, child_depth));
                }
            },
            RhoValue::List(values) => {
                collection_items = collection_items.checked_add(values.len()).ok_or_else(|| {
                    ValueDecodeError::new("$", "canonical collection item count overflowed")
                })?;
                let child_depth = depth.checked_add(1).ok_or_else(|| {
                    ValueDecodeError::new("$", "canonical value depth overflowed")
                })?;
                work.extend(values.iter().rev().map(|value| (value, child_depth)));
            },
            RhoValue::String(value) => {
                account_canonical_string(value, &mut total_string_bytes)?;
            },
            RhoValue::Bytes(value) => {
                account_canonical_bytes(value, &mut total_byte_array_bytes)?;
            },
            RhoValue::BigInt(value) => {
                admit_signed_big_endian(value)?;
                account_canonical_bytes(value, &mut total_byte_array_bytes)?;
            },
            RhoValue::BigRat { numerator, denominator } => {
                admit_signed_big_endian(numerator)?;
                admit_signed_big_endian(denominator)?;
                account_canonical_bytes(numerator, &mut total_byte_array_bytes)?;
                account_canonical_bytes(denominator, &mut total_byte_array_bytes)?;
                let n = BigInt::from_signed_bytes_be(numerator);
                let d = BigInt::from_signed_bytes_be(denominator);
                if d.sign() != Sign::Plus || n.gcd(&d) != BigInt::from(1) {
                    return Err(ValueDecodeError::new(
                        "$",
                        "rational must be reduced with positive denominator",
                    ));
                }
            },
            RhoValue::FixedPoint { unscaled, .. } => {
                admit_signed_big_endian(unscaled)?;
                account_canonical_bytes(unscaled, &mut total_byte_array_bytes)?;
            },
            RhoValue::Integer(_)
            | RhoValue::FloatBits(_)
            | RhoValue::Boolean(_)
            | RhoValue::Nil => {},
        }
        if collection_items > MAX_CANONICAL_COLLECTION_ITEMS {
            return Err(ValueDecodeError::new(
                "$",
                format!(
                    "canonical value exceeds {MAX_CANONICAL_COLLECTION_ITEMS} collection items"
                ),
            ));
        }
    }
    Ok(())
}

/// The host numeric leaves use signed, minimal, big-endian two's-complement bytes.
/// Admission makes their byte equality identical to numerical equality.
pub(crate) fn admit_signed_big_endian(bytes: &[u8]) -> Result<(), ValueDecodeError> {
    if bytes.is_empty()
        || bytes.len() > 1
            && (bytes[0] == 0 && bytes[1] & 0x80 == 0 || bytes[0] == 0xff && bytes[1] & 0x80 != 0)
    {
        return Err(ValueDecodeError::new("$", "noncanonical signed big-endian integer"));
    }
    Ok(())
}

fn account_canonical_bytes(
    value: &[u8],
    total_byte_array_bytes: &mut usize,
) -> Result<(), ValueDecodeError> {
    if value.len() > MAX_CANONICAL_BYTE_ARRAY_BYTES {
        return Err(ValueDecodeError::new(
            "$",
            format!("canonical byte array exceeds {MAX_CANONICAL_BYTE_ARRAY_BYTES} bytes"),
        ));
    }
    *total_byte_array_bytes = total_byte_array_bytes
        .checked_add(value.len())
        .ok_or_else(|| {
            ValueDecodeError::new("$", "canonical total byte-array byte count overflowed")
        })?;
    if *total_byte_array_bytes > MAX_CANONICAL_TOTAL_BYTE_ARRAY_BYTES {
        return Err(ValueDecodeError::new(
            "$",
            format!(
                "canonical byte arrays exceed {MAX_CANONICAL_TOTAL_BYTE_ARRAY_BYTES} total bytes"
            ),
        ));
    }
    Ok(())
}

pub(crate) fn account_canonical_string(
    value: &str,
    total_string_bytes: &mut usize,
) -> Result<(), ValueDecodeError> {
    if value.len() > MAX_CANONICAL_STRING_BYTES {
        return Err(ValueDecodeError::new(
            "$",
            format!("canonical string exceeds {MAX_CANONICAL_STRING_BYTES} bytes"),
        ));
    }
    *total_string_bytes = total_string_bytes.checked_add(value.len()).ok_or_else(|| {
        ValueDecodeError::new("$", "canonical total string byte count overflowed")
    })?;
    if *total_string_bytes > MAX_CANONICAL_TOTAL_STRING_BYTES {
        return Err(ValueDecodeError::new(
            "$",
            format!("canonical strings exceed {MAX_CANONICAL_TOTAL_STRING_BYTES} total bytes"),
        ));
    }
    Ok(())
}

fn put_len(value: usize, output: &mut Vec<u8>) {
    output.extend_from_slice(&(value as u64).to_be_bytes());
}

fn put_string(value: &str, output: &mut Vec<u8>) {
    put_len(value.len(), output);
    output.extend_from_slice(value.as_bytes());
}

fn map(entries: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
    RhoValue::Map(
        entries
            .into_iter()
            .map(|(key, value)| (key.to_string(), value))
            .collect(),
    )
}

fn list(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(values.into_iter().collect())
}

fn string(value: impl Into<String>) -> RhoValue {
    RhoValue::String(value.into())
}

/// Normalize an elaborated surface module to the data-structure-faithful
/// `language/2` or `language/3` value. Replacements and theory composition have
/// already been applied by elaboration, so the value contains their semantic
/// result. An OSLF `Data(v)` fragment promotes the result to `language/3`, and
/// so does a named rewrite graph: its header becomes one `rewrite_graphs`
/// entry and each of its rules carries the `graph` name.
pub fn presentation_to_value(
    name: &str,
    presentation: &Presentation,
) -> Result<RhoValue, ValueDecodeError> {
    if let Some(core) = presentation.completed_core() {
        if core.grammar.name != name {
            return Err(ValueDecodeError::new(
                "$.name",
                format!(
                    "Theory name `{name}` does not match completed GrammarCore name `{}`",
                    core.grammar.name
                ),
            ));
        }
        return crate::core_value::language_core_to_value(core);
    }
    let mut spec = BTreeMap::new();
    spec.insert("mettail".into(), string("language/2"));
    spec.insert("name".into(), string(name));
    let mut events = Vec::new();
    for entry in &presentation.types {
        if !presentation.data_derived.contains(&entry.id) {
            let category = if entry.admits_variables && entry.carrier.is_none() {
                string(entry.cat.clone())
            } else {
                let mut attributes = BTreeMap::from([("name".into(), string(entry.cat.clone()))]);
                attributes
                    .insert("admits_variables".into(), RhoValue::Boolean(entry.admits_variables));
                if let Some(carrier) = &entry.carrier {
                    attributes.insert("carrier".into(), string(carrier.clone()));
                }
                RhoValue::Map(attributes)
            };
            events.push((entry.id, map([("types", list([category]))])));
        }
    }
    for (index, (from, to)) in presentation.exports.iter().enumerate() {
        let id = presentation
            .export_origins
            .get(index)
            .copied()
            .unwrap_or(ElemId(u64::MAX - index as u64));
        if !presentation.data_derived_exports.contains(&id) {
            events.push((
                id,
                map([("exports", list([list([string(from.clone()), string(to.clone())])]))]),
            ));
        }
    }
    for entry in &presentation.terms {
        if !presentation.data_derived.contains(&entry.id) {
            events.push((entry.id, map([("terms", list([term_to_value(&entry.rule)]))])));
        }
    }
    for entry in &presentation.equations {
        if !presentation.data_derived.contains(&entry.id) {
            events.push((entry.id, map([("equations", list([equation_to_value(entry)]))])));
        }
    }
    for entry in &presentation.rewrite_graphs {
        events.push((
            entry.id,
            map([(
                "rewrite_graphs",
                list([map([
                    ("name", string(entry.name.clone())),
                    ("endpoint", string(entry.endpoint.clone())),
                ])]),
            )]),
        ));
    }
    for entry in &presentation.rewrites {
        if !presentation.data_derived.contains(&entry.id) {
            let mut fields = BTreeMap::from([
                ("name".into(), string(entry.rw.name.clone())),
                ("left".into(), ast_to_value(&entry.rw.lhs)),
                ("right".into(), ast_to_value(&entry.rw.rhs)),
            ]);
            if let Some(graph) = &entry.rw.graph {
                fields.insert("graph".into(), string(graph.clone()));
            }
            if !entry.rw.context.is_empty() {
                fields.insert(
                    "context".into(),
                    list(
                        entry
                            .rw
                            .context
                            .iter()
                            .map(rewrite_context_binding_to_value),
                    ),
                );
            }
            if !entry.rw.premises.is_empty() {
                fields.insert(
                    "premises".into(),
                    list(entry.rw.premises.iter().map(rewrite_premise_to_value)),
                );
            }
            events.push((entry.id, map([("rewrites", list([RhoValue::Map(fields)]))])));
        }
    }
    for entry in &presentation.projections {
        if !presentation.data_derived.contains(&entry.id) {
            events.push((
                entry.id,
                map([("projections", list([projection_to_value(&entry.projection)]))]),
            ));
        }
    }
    events.extend(
        presentation
            .canonical_fragments
            .iter()
            .map(|fragment| (fragment.id, fragment.value.clone())),
    );
    events.sort_by_key(|(id, _)| *id);
    let mut composed = RhoValue::Map(BTreeMap::new());
    for (_, fragment) in events {
        merge_values(&mut composed, fragment, "$")?;
    }
    let RhoValue::Map(composed_values) = &mut composed else {
        unreachable!()
    };
    let composed = std::mem::take(composed_values);
    spec.extend(composed);
    if spec.contains_key("projections") {
        spec.insert("mettail".into(), string("language/4"));
    } else if spec.contains_key("oslf") || spec.contains_key("rewrite_graphs") {
        spec.insert("mettail".into(), string("language/3"));
    }
    Ok(RhoValue::Map(spec))
}

fn rewrite_binding_to_value(binding: &RewriteBinding) -> RhoValue {
    list([string("typed"), string(binding.name.clone()), sort_to_value(&binding.sort)])
}

fn rewrite_context_binding_to_value(binding: &RewriteContextBinding) -> RhoValue {
    list([string("typed"), string(binding.name.clone()), binding.sort().clone()])
}

fn rewrite_premise_to_value(premise: &RewritePremise) -> RhoValue {
    match premise {
        RewritePremise::Transition { source, target } => {
            list([string("~>"), string(source.clone()), string(target.clone())])
        },
        RewritePremise::Intrinsic { op, inputs, outputs } => list([
            string("intrinsic"),
            map([
                ("op", string(op.clone())),
                ("inputs", list(inputs.iter().cloned().map(string))),
                ("outputs", list(outputs.iter().map(rewrite_binding_to_value))),
            ]),
        ]),
    }
}

fn projection_direction_value(direction: ProjectionDirection) -> RhoValue {
    string(match direction {
        ProjectionDirection::GuestToHost => "guest-to-host",
        ProjectionDirection::HostToGuest => "host-to-guest",
        ProjectionDirection::Both => "bidirectional",
    })
}

fn projection_to_value(projection: &ProjectionDecl) -> RhoValue {
    let (kind, rows) = match &projection.body {
        ProjectionBody::Carrier => ("carrier", Vec::new()),
        ProjectionBody::Rules(rows) => (
            "rules",
            rows.iter()
                .map(|row| {
                    map([
                        ("name", string(row.name.clone())),
                        ("direction", projection_direction_value(row.direction)),
                        (
                            "bindings",
                            list(row.bindings.iter().map(|binding| match binding {
                                ProjectionBinding::Guest { name, category } => map([
                                    ("endpoint", string("guest")),
                                    ("name", string(name.clone())),
                                    ("category", string(category.clone())),
                                ]),
                                ProjectionBinding::Host { name, category } => map([
                                    ("endpoint", string("host")),
                                    ("name", string(name.clone())),
                                    ("category", string(category.clone())),
                                ]),
                            })),
                        ),
                        (
                            "premises",
                            list(row.premises.iter().map(|premise| match premise {
                                ProjectionPremise::Call { name, guest, host } => map([
                                    ("kind", string("projection-call")),
                                    ("name", string(name.clone())),
                                    ("guest", string(guest.clone())),
                                    ("host", string(host.clone())),
                                ]),
                                ProjectionPremise::Transition { left, right } => map([
                                    ("kind", string("transition")),
                                    ("left", string(left.clone())),
                                    ("right", string(right.clone())),
                                ]),
                            })),
                        ),
                        ("guest", row.guest.clone()),
                        ("host", row.host.clone()),
                    ])
                })
                .collect(),
        ),
    };
    map([
        ("name", string(projection.name.clone())),
        ("guest", string(projection.guest.clone())),
        ("host", string(projection.host.clone())),
        ("direction", projection_direction_value(projection.direction)),
        ("kind", string(kind)),
        ("rules", list(rows)),
    ])
}

fn merge_values(
    target: &mut RhoValue,
    incoming: RhoValue,
    path: &str,
) -> Result<(), ValueDecodeError> {
    enum Job {
        Merge {
            target: RhoValue,
            incoming: RhoValue,
            path: String,
        },
        ContinueMap {
            target: BTreeMap<String, RhoValue>,
            incoming: std::collections::btree_map::IntoIter<String, RhoValue>,
            path: String,
        },
        InsertMerged {
            target: BTreeMap<String, RhoValue>,
            incoming: std::collections::btree_map::IntoIter<String, RhoValue>,
            path: String,
            key: String,
        },
    }

    let original = std::mem::replace(target, RhoValue::Nil);
    let mut jobs = vec![Job::Merge {
        target: original,
        incoming,
        path: path.to_owned(),
    }];
    let mut values = Vec::new();
    while let Some(job) = jobs.pop() {
        match job {
            Job::Merge { mut target, mut incoming, path } => {
                let both_maps =
                    matches!(&target, RhoValue::Map(_)) && matches!(&incoming, RhoValue::Map(_));
                let both_lists =
                    matches!(&target, RhoValue::List(_)) && matches!(&incoming, RhoValue::List(_));
                if both_maps {
                    let RhoValue::Map(target) = &mut target else {
                        unreachable!()
                    };
                    let RhoValue::Map(incoming) = &mut incoming else {
                        unreachable!()
                    };
                    jobs.push(Job::ContinueMap {
                        target: std::mem::take(target),
                        incoming: std::mem::take(incoming).into_iter(),
                        path,
                    });
                } else if both_lists {
                    let RhoValue::List(target) = &mut target else {
                        unreachable!()
                    };
                    let RhoValue::List(incoming) = &mut incoming else {
                        unreachable!()
                    };
                    target.append(incoming);
                    values.push(RhoValue::List(std::mem::take(target)));
                } else if target == incoming {
                    values.push(target);
                } else {
                    return Err(ValueDecodeError::new(
                        path,
                        "unequal scalar collision during Data(v) composition",
                    ));
                }
            },
            Job::ContinueMap { mut target, mut incoming, path } => {
                let Some((key, value)) = incoming.next() else {
                    values.push(RhoValue::Map(target));
                    continue;
                };
                if let Some(existing) = target.remove(&key) {
                    let child_path = format!("{path}.{key}");
                    jobs.push(Job::InsertMerged { target, incoming, path, key });
                    jobs.push(Job::Merge {
                        target: existing,
                        incoming: value,
                        path: child_path,
                    });
                } else {
                    target.insert(key, value);
                    jobs.push(Job::ContinueMap { target, incoming, path });
                }
            },
            Job::InsertMerged { mut target, incoming, path, key } => {
                let merged = values
                    .pop()
                    .expect("a nested map merge result is scheduled");
                target.insert(key, merged);
                jobs.push(Job::ContinueMap { target, incoming, path });
            },
        }
    }
    if values.len() != 1 {
        return Err(ValueDecodeError::new(path, "Data(v) merge produced an invalid value stack"));
    }
    *target = values.pop().expect("checked one merged value");
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueDecodeError {
    pub path: String,
    pub message: String,
}

impl ValueDecodeError {
    pub(crate) fn new(path: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            path: path.into(),
            message: message.into(),
        }
    }
}

impl fmt::Display for ValueDecodeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}: {}", self.path, self.message)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValueToCoreError {
    Decode(ValueDecodeError),
    Resolve { language: String, message: String },
    Lower(LoweringError),
}

/// Complete immutable language identity paired with its declarative install
/// request. Requested rights are intentionally outside `GrammarCoreV1` and
/// `LanguageCoreV1`: changing attenuation demand cannot invalidate a parser or
/// semantic artifact, and this value never grants authority by itself.
#[derive(Clone, Debug, PartialEq)]
pub struct InstallableLanguageCore {
    pub language: core::LanguageCoreV1,
    pub requested_rights: core::LanguageRights,
}

/// Projection-bearing semantic identity remains distinct from the legacy V1
/// core; requested rights remain a separate attenuation request.
#[derive(Clone, Debug, PartialEq)]
pub struct InstallableProjectedLanguageCore {
    pub language: core::ProjectedLanguageCoreV1,
    pub requested_rights: core::LanguageRights,
}

#[derive(Clone, Debug, PartialEq)]
pub enum InstallableAnyLanguageCore {
    Legacy(InstallableLanguageCore),
    Projected(InstallableProjectedLanguageCore),
}

/// One closed canonical-value admission route for module elaboration. A
/// projection-bearing value requires the independently supplied host binding;
/// it never falls through to the legacy `LanguageCoreV1` installer.
pub fn value_to_installable_any_language_core(
    value: &RhoValue,
    host: Option<&core::ProjectionHostSignatureV1>,
) -> Result<InstallableAnyLanguageCore, ValueToCoreError> {
    value_to_installable_any_language_core_resolving(value, None, host)
}

/// Resolve Registry references under the same checked host endpoint used by
/// direct DDL elaboration. A Registry value cannot supply its own host roster
/// or codec authority; callers must obtain `host` from a live installation.
pub fn value_to_installable_any_language_core_with_resolver(
    value: &RhoValue,
    resolver: &dyn LanguageValueResolver,
    host: Option<&core::ProjectionHostSignatureV1>,
) -> Result<InstallableAnyLanguageCore, ValueToCoreError> {
    value_to_installable_any_language_core_resolving(value, Some(resolver), host)
}

fn value_to_installable_any_language_core_resolving(
    value: &RhoValue,
    resolver: Option<&dyn LanguageValueResolver>,
    host: Option<&core::ProjectionHostSignatureV1>,
) -> Result<InstallableAnyLanguageCore, ValueToCoreError> {
    if crate::core_value::is_language_core_value(value) {
        return value_to_installable_language_core(value).map(InstallableAnyLanguageCore::Legacy);
    }
    admit_canonical_value(value).map_err(ValueToCoreError::Decode)?;
    let schema =
        crate::schema::decode_composed(value, resolver).map_err(ValueToCoreError::Decode)?;
    let requested_rights = schema.requested_rights();
    if schema.has_projections() {
        let host = host.ok_or_else(|| {
            ValueToCoreError::Decode(ValueDecodeError::new(
                "$.projections",
                "a projection-bearing language requires a bound host signature",
            ))
        })?;
        let language = schema
            .lower_projected_language(host)
            .map_err(ValueToCoreError::Decode)?;
        Ok(InstallableAnyLanguageCore::Projected(InstallableProjectedLanguageCore {
            language,
            requested_rights,
        }))
    } else {
        let language = schema.lower_language().map_err(ValueToCoreError::Decode)?;
        Ok(InstallableAnyLanguageCore::Legacy(InstallableLanguageCore {
            language,
            requested_rights,
        }))
    }
}

pub trait LanguageValueResolver {
    fn resolve_language(&self, name: &str) -> Result<Option<RhoValue>, String>;
}

/// Decode the canonical ordinary-Rholang representation back to a
/// presentation. Unknown keys and malformed tagged lists are rejected rather
/// than ignored, so programmatically constructed grammars use the same closed
/// schema as the surface elaborator.
pub fn value_to_presentation(value: &RhoValue) -> Result<(String, Presentation), ValueDecodeError> {
    admit_canonical_value(value)?;
    let schema = crate::schema::decode(value)?;
    if schema.has_projections() {
        return Err(ValueDecodeError::new(
            "$.projections",
            "projection-bearing language/4 values require the versioned projection presentation decoder",
        ));
    }
    let spec = expect_map(value, "$".into())?;
    let mut legacy = BTreeMap::from([
        ("mettail".into(), string("language/2")),
        ("name".into(), string(schema.name.clone())),
        ("types".into(), list([])),
        ("exports".into(), list([])),
        ("terms".into(), list([])),
        ("equations".into(), list([])),
        ("rewrites".into(), list([])),
    ]);
    for key in ["types", "exports", "terms", "equations", "rewrites"] {
        if let Some(value) = spec.get(key) {
            legacy.insert(key.into(), value.clone());
        }
    }
    legacy_value_to_presentation(&RhoValue::Map(legacy)).or_else(|_| {
        let mut projection = Presentation::default();
        projection
            .opaque_categories
            .extend(schema.category_names().map(str::to_string));
        projection
            .opaque_labels
            .extend(schema.term_labels().map(str::to_string));
        Ok((schema.name, projection))
    })
}

fn legacy_value_to_presentation(
    value: &RhoValue,
) -> Result<(String, Presentation), ValueDecodeError> {
    let spec = expect_map(value, "$".into())?;
    const KEYS: &[&str] =
        &["mettail", "name", "types", "exports", "terms", "equations", "rewrites"];
    if let Some(key) = spec.keys().find(|key| !KEYS.contains(&key.as_str())) {
        return Err(ValueDecodeError::new(format!("$.{key}"), "unknown key"));
    }
    let schema = expect_string(field(spec, "mettail", "$")?, "$.mettail".into())?;
    if schema != "language/2" {
        return Err(ValueDecodeError::new("$.mettail", format!("unsupported schema `{schema}`")));
    }
    let name = expect_string(field(spec, "name", "$")?, "$.name".into())?.to_string();
    let span = Span { line: 0, col: 0 };
    let types = expect_list(field(spec, "types", "$")?, "$.types".into())?
        .iter()
        .enumerate()
        .map(|(index, value)| {
            let path = format!("$.types[{index}]");
            let (cat, admits_variables, carrier) = match value {
                RhoValue::String(cat) => (cat.clone(), true, None),
                RhoValue::Map(fields) => {
                    if let Some(key) = fields.keys().find(|key| {
                        key.as_str() != "name"
                            && key.as_str() != "admits_variables"
                            && key.as_str() != "carrier"
                    }) {
                        return Err(ValueDecodeError::new(
                            format!("{path}.{key}"),
                            "not a presentation category field",
                        ));
                    }
                    let cat = expect_string(field(fields, "name", &path)?, format!("{path}.name"))?
                        .to_string();
                    let admits_variables = match fields.get("admits_variables") {
                        None => true,
                        Some(RhoValue::Boolean(value)) => *value,
                        Some(_) => {
                            return Err(ValueDecodeError::new(
                                format!("{path}.admits_variables"),
                                "expected boolean",
                            ));
                        },
                    };
                    let carrier = fields
                        .get("carrier")
                        .map(|value| {
                            expect_string(value, format!("{path}.carrier")).map(str::to_string)
                        })
                        .transpose()?;
                    (cat, admits_variables, carrier)
                },
                _ => {
                    return Err(ValueDecodeError::new(
                        path,
                        "expected a category name or category map",
                    ));
                },
            };
            Ok(CatEntry {
                id: ElemId(index as u64 + 1),
                cat,
                admits_variables,
                carrier,
                span,
            })
        })
        .collect::<Result<Vec<_>, ValueDecodeError>>()?;
    let exports = expect_list(field(spec, "exports", "$")?, "$.exports".into())?
        .iter()
        .enumerate()
        .map(|(index, value)| {
            let path = format!("$.exports[{index}]");
            let pair = expect_list(value, path.clone())?;
            require_len(pair, 2, &path)?;
            Ok((
                expect_string(&pair[0], format!("{path}[0]"))?.to_string(),
                expect_string(&pair[1], format!("{path}[1]"))?.to_string(),
            ))
        })
        .collect::<Result<Vec<_>, ValueDecodeError>>()?;
    let terms = expect_list(field(spec, "terms", "$")?, "$.terms".into())?
        .iter()
        .enumerate()
        .map(|(index, value)| {
            let path = format!("$.terms[{index}]");
            Ok(TermEntry {
                id: ElemId(types.len() as u64 + index as u64 + 1),
                rule: decode_term(value, &path)?,
                span,
            })
        })
        .collect::<Result<Vec<_>, ValueDecodeError>>()?;
    let equations = expect_list(field(spec, "equations", "$")?, "$.equations".into())?
        .iter()
        .enumerate()
        .map(|(index, value)| {
            let path = format!("$.equations[{index}]");
            let item = expect_map(value, path.clone())?;
            reject_unknown_keys(item, &["name", "premises", "left", "right"], &path)?;
            let _name = expect_string(field(item, "name", &path)?, format!("{path}.name"))?;
            Ok(EqEntry {
                id: ElemId(types.len() as u64 + terms.len() as u64 + index as u64 + 1),
                eq: Equation {
                    header: None,
                    freshness: decode_pairs(
                        field(item, "premises", &path)?,
                        "fresh",
                        &format!("{path}.premises"),
                    )?,
                    lhs: decode_ast(field(item, "left", &path)?, &format!("{path}.left"))?,
                    rhs: decode_ast(field(item, "right", &path)?, &format!("{path}.right"))?,
                    span,
                },
            })
        })
        .collect::<Result<Vec<_>, ValueDecodeError>>()?;
    let rewrites = expect_list(field(spec, "rewrites", "$")?, "$.rewrites".into())?
        .iter()
        .enumerate()
        .map(|(index, value)| {
            let path = format!("$.rewrites[{index}]");
            let item = expect_map(value, path.clone())?;
            reject_unknown_keys(item, &["name", "premises", "context", "left", "right"], &path)?;
            Ok(RwEntry {
                id: ElemId(
                    types.len() as u64
                        + terms.len() as u64
                        + equations.len() as u64
                        + index as u64
                        + 1,
                ),
                rw: RewriteDecl {
                    name: expect_string(field(item, "name", &path)?, format!("{path}.name"))?
                        .to_string(),
                    context: item
                        .get("context")
                        .map(|value| {
                            decode_rewrite_context_bindings(value, &format!("{path}.context"))
                        })
                        .transpose()?
                        .unwrap_or_default(),
                    premises: item
                        .get("premises")
                        .map(|value| decode_rewrite_premises(value, &format!("{path}.premises")))
                        .transpose()?
                        .unwrap_or_default(),
                    lhs: decode_ast(field(item, "left", &path)?, &format!("{path}.left"))?,
                    rhs: decode_ast(field(item, "right", &path)?, &format!("{path}.right"))?,
                    graph: None,
                    span,
                },
            })
        })
        .collect::<Result<Vec<_>, ValueDecodeError>>()?;
    Ok((
        name,
        Presentation {
            types,
            exports,
            terms,
            equations,
            rewrites,
            ..Presentation::default()
        },
    ))
}

fn decode_rewrite_binding(
    value: &RhoValue,
    path: &str,
) -> Result<RewriteBinding, ValueDecodeError> {
    let fields = expect_list(value, path.into())?;
    require_len(fields, 3, path)?;
    if expect_string(&fields[0], format!("{path}[0]"))? != "typed" {
        return Err(ValueDecodeError::new(path, "expected `typed` binding"));
    }
    Ok(RewriteBinding {
        name: expect_string(&fields[1], format!("{path}[1]"))?.to_string(),
        sort: decode_sort(&fields[2], &format!("{path}[2]"))?,
    })
}

fn decode_rewrite_bindings(
    value: &RhoValue,
    path: &str,
) -> Result<Vec<RewriteBinding>, ValueDecodeError> {
    expect_list(value, path.into())?
        .iter()
        .enumerate()
        .map(|(index, value)| decode_rewrite_binding(value, &format!("{path}[{index}]")))
        .collect()
}

fn decode_rewrite_context_bindings(
    value: &RhoValue,
    path: &str,
) -> Result<Vec<RewriteContextBinding>, ValueDecodeError> {
    expect_list(value, path.into())?
        .iter()
        .enumerate()
        .map(|(index, value)| {
            let entry_path = format!("{path}[{index}]");
            let fields = expect_list(value, entry_path.clone())?;
            require_len(fields, 3, &entry_path)?;
            if expect_string(&fields[0], format!("{entry_path}[0]"))? != "typed" {
                return Err(ValueDecodeError::new(&entry_path, "expected `typed` binding"));
            }
            RewriteContextBinding::try_new_at(
                expect_string(&fields[1], format!("{entry_path}[1]"))?.to_string(),
                fields[2].clone(),
                &format!("{entry_path}[2]"),
            )
        })
        .collect()
}

fn decode_rewrite_premises(
    value: &RhoValue,
    path: &str,
) -> Result<Vec<RewritePremise>, ValueDecodeError> {
    expect_list(value, path.into())?
        .iter()
        .enumerate()
        .map(|(index, premise)| {
            let premise_path = format!("{path}[{index}]");
            let values = expect_list(premise, premise_path.clone())?;
            let tag = expect_string(
                values
                    .first()
                    .ok_or_else(|| ValueDecodeError::new(&premise_path, "empty premise"))?,
                format!("{premise_path}[0]"),
            )?;
            match tag {
                "~>" => {
                    require_len(values, 3, &premise_path)?;
                    Ok(RewritePremise::Transition {
                        source: expect_string(&values[1], format!("{premise_path}[1]"))?
                            .to_string(),
                        target: expect_string(&values[2], format!("{premise_path}[2]"))?
                            .to_string(),
                    })
                },
                "intrinsic" => {
                    require_len(values, 2, &premise_path)?;
                    let fields = expect_map(&values[1], format!("{premise_path}[1]"))?;
                    reject_unknown_keys(fields, &["op", "inputs", "outputs"], &premise_path)?;
                    let op = expect_string(
                        field(fields, "op", &premise_path)?,
                        format!("{premise_path}.op"),
                    )?
                    .to_string();
                    let inputs = expect_list(
                        field(fields, "inputs", &premise_path)?,
                        format!("{premise_path}.inputs"),
                    )?
                    .iter()
                    .enumerate()
                    .map(|(i, value)| {
                        expect_string(value, format!("{premise_path}.inputs[{i}]"))
                            .map(str::to_string)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                    let outputs = decode_rewrite_bindings(
                        field(fields, "outputs", &premise_path)?,
                        &format!("{premise_path}.outputs"),
                    )?;
                    Ok(RewritePremise::Intrinsic { op, inputs, outputs })
                },
                _ => Err(ValueDecodeError::new(
                    premise_path,
                    format!("unsupported rewrite premise `{tag}`"),
                )),
            }
        })
        .collect()
}

pub fn value_to_core(value: &RhoValue) -> Result<core::GrammarCoreV1, ValueToCoreError> {
    Ok(value_to_language_core(value)?.grammar)
}

pub fn value_to_language_core(value: &RhoValue) -> Result<core::LanguageCoreV1, ValueToCoreError> {
    Ok(value_to_installable_language_core(value)?.language)
}

pub fn value_to_installable_language_core(
    value: &RhoValue,
) -> Result<InstallableLanguageCore, ValueToCoreError> {
    if crate::core_value::is_language_core_value(value) {
        let language = crate::core_value::decode_language_core_value(value)
            .map_err(ValueToCoreError::Decode)?
            .ok_or_else(|| {
                ValueToCoreError::Decode(ValueDecodeError::new(
                    "$.core",
                    "structural LanguageCore arm disappeared during decoding",
                ))
            })?;
        return Ok(InstallableLanguageCore {
            language,
            requested_rights: core::LanguageRights::native_flt_default(),
        });
    }
    admit_canonical_value(value).map_err(ValueToCoreError::Decode)?;
    let schema = crate::schema::decode_composed(value, None).map_err(ValueToCoreError::Decode)?;
    let requested_rights = schema.requested_rights();
    let language = schema.lower_language().map_err(ValueToCoreError::Decode)?;
    Ok(InstallableLanguageCore { language, requested_rights })
}

pub fn value_to_projected_language_core(
    value: &RhoValue,
    host: &core::ProjectionHostSignatureV1,
) -> Result<core::ProjectedLanguageCoreV1, ValueToCoreError> {
    Ok(value_to_installable_projected_language_core(value, host)?.language)
}

pub fn value_to_installable_projected_language_core(
    value: &RhoValue,
    host: &core::ProjectionHostSignatureV1,
) -> Result<InstallableProjectedLanguageCore, ValueToCoreError> {
    admit_canonical_value(value).map_err(ValueToCoreError::Decode)?;
    let schema = crate::schema::decode_composed(value, None).map_err(ValueToCoreError::Decode)?;
    let requested_rights = schema.requested_rights();
    let language = schema
        .lower_projected_language(host)
        .map_err(ValueToCoreError::Decode)?;
    Ok(InstallableProjectedLanguageCore { language, requested_rights })
}

pub fn value_to_core_with_resolver(
    value: &RhoValue,
    resolver: &dyn LanguageValueResolver,
) -> Result<core::GrammarCoreV1, ValueToCoreError> {
    Ok(value_to_language_core_with_resolver(value, resolver)?.grammar)
}

pub fn value_to_language_core_with_resolver(
    value: &RhoValue,
    resolver: &dyn LanguageValueResolver,
) -> Result<core::LanguageCoreV1, ValueToCoreError> {
    Ok(value_to_installable_language_core_with_resolver(value, resolver)?.language)
}

pub fn value_to_installable_language_core_with_resolver(
    value: &RhoValue,
    resolver: &dyn LanguageValueResolver,
) -> Result<InstallableLanguageCore, ValueToCoreError> {
    if crate::core_value::is_language_core_value(value) {
        let language = crate::core_value::decode_language_core_value(value)
            .map_err(ValueToCoreError::Decode)?
            .ok_or_else(|| {
                ValueToCoreError::Decode(ValueDecodeError::new(
                    "$.core",
                    "structural LanguageCore arm disappeared during decoding",
                ))
            })?;
        return Ok(InstallableLanguageCore {
            language,
            requested_rights: core::LanguageRights::native_flt_default(),
        });
    }
    admit_canonical_value(value).map_err(ValueToCoreError::Decode)?;
    let schema =
        crate::schema::decode_composed(value, Some(resolver)).map_err(ValueToCoreError::Decode)?;
    let requested_rights = schema.requested_rights();
    let language = schema.lower_language().map_err(ValueToCoreError::Decode)?;
    Ok(InstallableLanguageCore { language, requested_rights })
}

/// Decode a `Data(v)` fragment through the canonical schema. The two
/// whole-language identity keys are forbidden; all other supported fields are
/// decoded exactly as they are on the direct registry-value path.
pub fn partial_value_to_presentation(value: &RhoValue) -> Result<Presentation, ValueDecodeError> {
    admit_canonical_value(value)?;
    let schema = crate::schema::validate_fragment(value)?;
    let fragment = expect_map(value, "Data".into())?;
    let mut complete = BTreeMap::from([
        ("mettail".into(), string("language/2")),
        ("name".into(), string("DataFragment")),
        ("types".into(), list([])),
        ("exports".into(), list([])),
        ("terms".into(), list([])),
        ("equations".into(), list([])),
        ("rewrites".into(), list([])),
    ]);
    for (key, value) in fragment {
        if complete.contains_key(key) {
            complete.insert(key.clone(), value.clone());
        }
    }
    let mut presentation = legacy_value_to_presentation(&RhoValue::Map(complete))
        .map(|(_, presentation)| presentation)
        .unwrap_or_default();
    presentation
        .opaque_categories
        .extend(schema.category_names().map(str::to_string));
    presentation
        .opaque_labels
        .extend(schema.term_labels().map(str::to_string));
    Ok(presentation)
}

fn decode_term(value: &RhoValue, path: &str) -> Result<TermRule, ValueDecodeError> {
    let item = expect_map(value, path.into())?;
    reject_unknown_keys(
        item,
        &["label", "category", "context", "syntax", "assoc", "prefix_bp", "grouping"],
        path,
    )?;
    let associativity = item
        .get("assoc")
        .map(|value| {
            let spelling = expect_string(value, format!("{path}.assoc"))?;
            TermAssociativity::parse(spelling).ok_or_else(|| {
                ValueDecodeError::new(format!("{path}.assoc"), "expected left, right, or nonassoc")
            })
        })
        .transpose()?;
    let prefix_binding_power = item
        .get("prefix_bp")
        .map(|value| match value {
            RhoValue::Integer(power) => u16::try_from(*power).map_err(|_| {
                ValueDecodeError::new(format!("{path}.prefix_bp"), "expected a u16 integer")
            }),
            _ => Err(ValueDecodeError::new(format!("{path}.prefix_bp"), "expected a u16 integer")),
        })
        .transpose()?;
    let grouping = match item.get("grouping") {
        None => false,
        Some(RhoValue::Boolean(true)) => true,
        Some(_) => {
            return Err(ValueDecodeError::new(
                format!("{path}.grouping"),
                "expected true, or no entry",
            ))
        },
    };
    Ok(TermRule {
        label: expect_string(field(item, "label", path)?, format!("{path}.label"))?.to_string(),
        result: expect_string(field(item, "category", path)?, format!("{path}.category"))?
            .to_string(),
        context: expect_list(field(item, "context", path)?, format!("{path}.context"))?
            .iter()
            .enumerate()
            .map(|(index, value)| decode_binding(value, &format!("{path}.context[{index}]")))
            .collect::<Result<Vec<_>, _>>()?,
        syntax: expect_list(field(item, "syntax", path)?, format!("{path}.syntax"))?
            .iter()
            .enumerate()
            .map(|(index, value)| decode_item(value, &format!("{path}.syntax[{index}]")))
            .collect::<Result<Vec<_>, _>>()?,
        associativity,
        prefix_binding_power,
        grouping,
        span: Span { line: 0, col: 0 },
    })
}

fn decode_binding(value: &RhoValue, path: &str) -> Result<Binding, ValueDecodeError> {
    let values = expect_list(value, path.into())?;
    let tag = values
        .first()
        .ok_or_else(|| ValueDecodeError::new(path, "empty binding"))?;
    match expect_string(tag, format!("{path}[0]"))? {
        "param" => {
            require_len(values, 3, path)?;
            Ok(Binding::Plain {
                name: expect_string(&values[1], format!("{path}[1]"))?.to_string(),
                sort: decode_sort(&values[2], &format!("{path}[2]"))?,
                span: Span { line: 0, col: 0 },
            })
        },
        "binder" => {
            require_len(values, 4, path)?;
            let arrow = expect_list(&values[3], format!("{path}[3]"))?;
            require_len(arrow, 3, &format!("{path}[3]"))?;
            if expect_string(&arrow[0], format!("{path}[3][0]"))? != "arrow" {
                return Err(ValueDecodeError::new(format!("{path}[3][0]"), "expected `arrow`"));
            }
            Ok(Binding::Binder {
                binder: expect_string(&values[1], format!("{path}[1]"))?.to_string(),
                body: expect_string(&values[2], format!("{path}[2]"))?.to_string(),
                from: expect_string(&arrow[1], format!("{path}[3][1]"))?.to_string(),
                to: expect_string(&arrow[2], format!("{path}[3][2]"))?.to_string(),
                span: Span { line: 0, col: 0 },
            })
        },
        other => Err(ValueDecodeError::new(path, format!("unknown binding tag `{other}`"))),
    }
}

fn decode_sort(value: &RhoValue, path: &str) -> Result<Sort, ValueDecodeError> {
    if let RhoValue::String(category) = value {
        return Ok(Sort::Cat(category.clone()));
    }
    let values = expect_list(value, path.into())?;
    require_len(values, 2, path)?;
    let kind = match expect_string(&values[0], format!("{path}[0]"))? {
        "bag" => CollKind::HashBag,
        "set" => CollKind::Set,
        "vec" => CollKind::List,
        other => return Err(ValueDecodeError::new(path, format!("unknown sort tag `{other}`"))),
    };
    Ok(Sort::Coll {
        kind,
        of: expect_string(&values[1], format!("{path}[1]"))?.to_string(),
    })
}

fn decode_item(value: &RhoValue, path: &str) -> Result<Item, ValueDecodeError> {
    if let RhoValue::String(argument) = value {
        return Ok(Item::ArgRef(argument.clone()));
    }
    let values = expect_list(value, path.into())?;
    let tag = expect_string(
        values
            .first()
            .ok_or_else(|| ValueDecodeError::new(path, "empty syntax item"))?,
        format!("{path}[0]"),
    )?;
    match tag {
        "lit" => {
            require_len(values, 2, path)?;
            Ok(Item::Terminal(expect_string(&values[1], format!("{path}[1]"))?.to_string()))
        },
        "sep" => {
            require_len(values, 3, path)?;
            Ok(Item::Projection {
                arg: expect_string(&values[1], format!("{path}[1]"))?.to_string(),
                sep: expect_string(&values[2], format!("{path}[2]"))?.to_string(),
            })
        },
        other => Err(ValueDecodeError::new(path, format!("unknown syntax tag `{other}`"))),
    }
}

fn decode_pairs(
    value: &RhoValue,
    expected_tag: &str,
    path: &str,
) -> Result<Vec<(String, String)>, ValueDecodeError> {
    expect_list(value, path.into())?
        .iter()
        .enumerate()
        .map(|(index, value)| {
            let item_path = format!("{path}[{index}]");
            let values = expect_list(value, item_path.clone())?;
            require_len(values, 3, &item_path)?;
            if expect_string(&values[0], format!("{item_path}[0]"))? != expected_tag {
                return Err(ValueDecodeError::new(
                    format!("{item_path}[0]"),
                    format!("expected `{expected_tag}`"),
                ));
            }
            Ok((
                expect_string(&values[1], format!("{item_path}[1]"))?.to_string(),
                expect_string(&values[2], format!("{item_path}[2]"))?.to_string(),
            ))
        })
        .collect()
}

fn decode_ast(value: &RhoValue, path: &str) -> Result<Ast, ValueDecodeError> {
    enum Task<'a> {
        Visit {
            value: &'a RhoValue,
            path: String,
        },
        FinishSubst,
        FinishAbs(String),
        FinishColl {
            count: usize,
            remainder: Option<String>,
        },
        FinishTypedColl {
            element: String,
            count: usize,
            remainder: Option<String>,
        },
        FinishSExp {
            label: String,
            count: usize,
        },
    }

    let span = Span { line: 0, col: 0 };
    let mut tasks = vec![Task::Visit { value, path: path.into() }];
    let mut output = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit { value: RhoValue::String(name), .. } => {
                output.push(Ast::Var(name.clone(), span));
            },
            Task::Visit { value, path } => {
                let values = expect_list(value, path.clone())?;
                let tag = expect_string(
                    values
                        .first()
                        .ok_or_else(|| ValueDecodeError::new(&path, "empty AST node"))?,
                    format!("{path}[0]"),
                )?;
                match tag {
                    "lit" => {
                        require_len(values, 3, &path)?;
                        let literal = match expect_string(&values[1], format!("{path}[1]"))? {
                            "bool" => match &values[2] {
                                RhoValue::Boolean(value) => NativeLiteral::Boolean(*value),
                                _ => {
                                    return Err(ValueDecodeError::new(
                                        format!("{path}[2]"),
                                        "expected native boolean",
                                    ))
                                },
                            },
                            "str" => NativeLiteral::String(
                                expect_string(&values[2], format!("{path}[2]"))?.to_string(),
                            ),
                            "i128" => match &values[2] {
                                RhoValue::Integer(value) => NativeLiteral::Integer(*value),
                                _ => {
                                    return Err(ValueDecodeError::new(
                                        format!("{path}[2]"),
                                        "expected native signed i128 integer",
                                    ))
                                },
                            },
                            carrier => {
                                return Err(ValueDecodeError::new(
                                    format!("{path}[1]"),
                                    format!("unsupported native literal carrier `{carrier}`"),
                                ))
                            },
                        };
                        output.push(Ast::Literal(literal, span));
                    },
                    "eval" => {
                        require_len(values, 3, &path)?;
                        tasks.push(Task::FinishSubst);
                        tasks.push(Task::Visit {
                            value: &values[2],
                            path: format!("{path}[2]"),
                        });
                        tasks.push(Task::Visit {
                            value: &values[1],
                            path: format!("{path}[1]"),
                        });
                    },
                    "^" => {
                        require_len(values, 3, &path)?;
                        let binder = expect_string(&values[1], format!("{path}[1]"))?.to_string();
                        tasks.push(Task::FinishAbs(binder));
                        tasks.push(Task::Visit {
                            value: &values[2],
                            path: format!("{path}[2]"),
                        });
                    },
                    "coll" => {
                        require_len(values, 3, &path)?;
                        let elements = expect_list(&values[1], format!("{path}[1]"))?;
                        let remainder = match &values[2] {
                            RhoValue::Nil => None,
                            RhoValue::String(name) => Some(name.clone()),
                            _ => {
                                return Err(ValueDecodeError::new(
                                    format!("{path}[2]"),
                                    "expected remainder name or Nil",
                                ))
                            },
                        };
                        tasks.push(Task::FinishColl { count: elements.len(), remainder });
                        for (index, element) in elements.iter().enumerate().rev() {
                            tasks.push(Task::Visit {
                                value: element,
                                path: format!("{path}[1][{index}]"),
                            });
                        }
                    },
                    "coll_typed" => {
                        require_len(values, 4, &path)?;
                        let element = expect_string(&values[1], format!("{path}[1]"))?.to_string();
                        let elements = expect_list(&values[2], format!("{path}[2]"))?;
                        let remainder = match &values[3] {
                            RhoValue::Nil => None,
                            RhoValue::String(name) => Some(name.clone()),
                            _ => {
                                return Err(ValueDecodeError::new(
                                    format!("{path}[3]"),
                                    "expected remainder name or Nil",
                                ))
                            },
                        };
                        tasks.push(Task::FinishTypedColl {
                            element,
                            count: elements.len(),
                            remainder,
                        });
                        for (index, item) in elements.iter().enumerate().rev() {
                            tasks.push(Task::Visit {
                                value: item,
                                path: format!("{path}[2][{index}]"),
                            });
                        }
                    },
                    label => {
                        tasks.push(Task::FinishSExp {
                            label: label.to_string(),
                            count: values.len() - 1,
                        });
                        for (index, argument) in values[1..].iter().enumerate().rev() {
                            tasks.push(Task::Visit {
                                value: argument,
                                path: format!("{path}[{}]", index + 1),
                            });
                        }
                    },
                }
            },
            Task::FinishSubst => {
                let argument = output.pop().expect("substitution argument is scheduled");
                let abstraction = output.pop().expect("substitution abstraction is scheduled");
                output.push(Ast::Subst(Box::new(abstraction), Box::new(argument), span));
            },
            Task::FinishAbs(binder) => {
                let body = output.pop().expect("abstraction body is scheduled");
                output.push(Ast::Abs(binder, Box::new(body), span));
            },
            Task::FinishColl { count, remainder } => {
                let start = output.len() - count;
                let mut elements = output.drain(start..).collect::<Vec<_>>();
                if let Some(name) = remainder {
                    elements.push(Ast::Remainder(name, span));
                }
                output.push(Ast::Coll(elements, span));
            },
            Task::FinishTypedColl { element, count, remainder } => {
                let start = output.len() - count;
                let elements = output.drain(start..).collect();
                output.push(Ast::TypedColl { element, elements, remainder, span });
            },
            Task::FinishSExp { label, count } => {
                let start = output.len() - count;
                let arguments = output.drain(start..).collect();
                output.push(Ast::SExp(label, arguments, span));
            },
        }
    }
    if output.len() != 1 {
        return Err(ValueDecodeError::new(path, "AST decoder produced an invalid value stack"));
    }
    Ok(output.pop().expect("checked one AST value"))
}

fn field<'a>(
    map: &'a BTreeMap<String, RhoValue>,
    key: &str,
    path: &str,
) -> Result<&'a RhoValue, ValueDecodeError> {
    map.get(key)
        .ok_or_else(|| ValueDecodeError::new(format!("{path}.{key}"), "missing required field"))
}

fn expect_map(
    value: &RhoValue,
    path: String,
) -> Result<&BTreeMap<String, RhoValue>, ValueDecodeError> {
    match value {
        RhoValue::Map(value) => Ok(value),
        _ => Err(ValueDecodeError::new(path, "expected map")),
    }
}

fn expect_list(value: &RhoValue, path: String) -> Result<&[RhoValue], ValueDecodeError> {
    match value {
        RhoValue::List(value) => Ok(value),
        _ => Err(ValueDecodeError::new(path, "expected list")),
    }
}

fn expect_string(value: &RhoValue, path: String) -> Result<&str, ValueDecodeError> {
    match value {
        RhoValue::String(value) => Ok(value),
        _ => Err(ValueDecodeError::new(path, "expected string")),
    }
}

fn require_len(values: &[RhoValue], expected: usize, path: &str) -> Result<(), ValueDecodeError> {
    if values.len() == expected {
        Ok(())
    } else {
        Err(ValueDecodeError::new(
            path,
            format!("expected {expected} items, found {}", values.len()),
        ))
    }
}

fn reject_unknown_keys(
    map: &BTreeMap<String, RhoValue>,
    allowed: &[&str],
    path: &str,
) -> Result<(), ValueDecodeError> {
    if let Some(key) = map.keys().find(|key| !allowed.contains(&key.as_str())) {
        Err(ValueDecodeError::new(format!("{path}.{key}"), "unknown key"))
    } else {
        Ok(())
    }
}

fn term_to_value(rule: &TermRule) -> RhoValue {
    let mut fields = BTreeMap::from([
        ("label".into(), string(rule.label.clone())),
        ("category".into(), string(rule.result.clone())),
        ("context".into(), list(rule.context.iter().map(binding_to_value))),
        ("syntax".into(), list(rule.syntax.iter().map(item_to_value))),
    ]);
    if let Some(associativity) = rule.associativity {
        fields.insert("assoc".into(), string(associativity.spelling()));
    }
    if let Some(power) = rule.prefix_binding_power {
        fields.insert("prefix_bp".into(), RhoValue::Integer(i128::from(power)));
    }
    if rule.grouping {
        fields.insert("grouping".into(), RhoValue::Boolean(true));
    }
    RhoValue::Map(fields)
}

fn binding_to_value(binding: &Binding) -> RhoValue {
    match binding {
        Binding::Plain { name, sort, .. } => {
            list([string("param"), string(name.clone()), sort_to_value(sort)])
        },
        Binding::Binder { binder, body, from, to, .. } => list([
            string("binder"),
            string(binder.clone()),
            string(body.clone()),
            list([string("arrow"), string(from.clone()), string(to.clone())]),
        ]),
        Binding::Typed { name, ty, .. } => {
            list([string("param"), string(name.clone()), ty.value().clone()])
        },
        Binding::TypedBinder { binder, body, ty, .. } => list([
            string("binder"),
            string(binder.clone()),
            string(body.clone()),
            ty.value().clone(),
        ]),
    }
}

/// The canonical record of one equation. A typed equation keeps its authored
/// name and, when it types a variable, its context. A legacy equation is
/// named by its element identity.
fn equation_to_value(entry: &EqEntry) -> RhoValue {
    let mut fields: BTreeMap<String, RhoValue> = BTreeMap::from([
        (
            "premises".into(),
            list(entry.eq.freshness.iter().map(|(left, right)| {
                list([string("fresh"), string(left.clone()), string(right.clone())])
            })),
        ),
        ("left".into(), ast_to_value(&entry.eq.lhs)),
        ("right".into(), ast_to_value(&entry.eq.rhs)),
    ]);
    match &entry.eq.header {
        Some(header) => {
            fields.insert("name".into(), string(header.name.clone()));
            match header.context.as_slice() {
                [] => {},
                context => {
                    fields.insert(
                        "context".into(),
                        list(context.iter().map(|binding| {
                            list([
                                string("typed"),
                                string(binding.name.clone()),
                                binding.ty.value().clone(),
                            ])
                        })),
                    );
                },
            }
        },
        None => {
            fields.insert("name".into(), string(format!("Equation{}", entry.id.0)));
        },
    }
    RhoValue::Map(fields)
}

pub(crate) fn sort_to_value(sort: &Sort) -> RhoValue {
    match sort {
        Sort::Cat(category) => string(category.clone()),
        Sort::Coll { kind, of } => list([
            string(match kind {
                CollKind::HashBag => "bag",
                CollKind::Set => "set",
                CollKind::List => "vec",
            }),
            string(of.clone()),
        ]),
    }
}

fn item_to_value(item: &Item) -> RhoValue {
    match item {
        Item::Terminal(text) => list([string("lit"), string(text.clone())]),
        Item::ArgRef(name) => string(name.clone()),
        Item::Projection { arg, sep } => {
            list([string("sep"), string(arg.clone()), string(sep.clone())])
        },
    }
}

fn ast_to_value(ast: &Ast) -> RhoValue {
    enum Task<'a> {
        Visit(&'a Ast),
        FinishSExp {
            label: &'a str,
            count: usize,
        },
        FinishSubst,
        FinishAbs(&'a str),
        FinishColl {
            count: usize,
            remainder: Option<&'a str>,
        },
        FinishTypedColl {
            element: &'a str,
            count: usize,
            remainder: Option<&'a str>,
        },
    }

    let mut tasks = vec![Task::Visit(ast)];
    let mut output = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(Ast::Var(name, _)) => output.push(string(name.clone())),
            Task::Visit(Ast::Literal(literal, _)) => {
                let (carrier, value) = match literal {
                    NativeLiteral::Boolean(value) => ("bool", RhoValue::Boolean(*value)),
                    NativeLiteral::String(value) => ("str", string(value.clone())),
                    NativeLiteral::Integer(value) => ("i128", RhoValue::Integer(*value)),
                };
                output.push(list([string("lit"), string(carrier), value]));
            },
            Task::Visit(Ast::Remainder(name, _)) => {
                output.push(list([string("coll"), list(std::iter::empty()), string(name.clone())]))
            },
            Task::Visit(Ast::SExp(label, arguments, _)) => {
                tasks.push(Task::FinishSExp { label, count: arguments.len() });
                tasks.extend(arguments.iter().rev().map(Task::Visit));
            },
            Task::Visit(Ast::Subst(abstraction, argument, _)) => {
                tasks.push(Task::FinishSubst);
                tasks.push(Task::Visit(argument));
                tasks.push(Task::Visit(abstraction));
            },
            Task::Visit(Ast::Abs(binder, body, _)) => {
                tasks.push(Task::FinishAbs(binder));
                tasks.push(Task::Visit(body));
            },
            Task::Visit(Ast::Coll(elements, _)) => {
                let remainder = elements.last().and_then(|element| match element {
                    Ast::Remainder(name, _) => Some(name.as_str()),
                    _ => None,
                });
                let count = elements.len() - usize::from(remainder.is_some());
                tasks.push(Task::FinishColl { count, remainder });
                tasks.extend(elements[..count].iter().rev().map(Task::Visit));
            },
            Task::Visit(Ast::TypedColl { element, elements, remainder, .. }) => {
                tasks.push(Task::FinishTypedColl {
                    element,
                    count: elements.len(),
                    remainder: remainder.as_deref(),
                });
                tasks.extend(elements.iter().rev().map(Task::Visit));
            },
            Task::FinishSExp { label, count } => {
                let start = output.len() - count;
                let mut node = Vec::with_capacity(count + 1);
                node.push(string(label));
                node.extend(output.drain(start..));
                output.push(list(node));
            },
            Task::FinishSubst => {
                let argument = output.pop().expect("substitution argument is scheduled");
                let abstraction = output.pop().expect("substitution abstraction is scheduled");
                output.push(list([string("eval"), abstraction, argument]));
            },
            Task::FinishAbs(binder) => {
                let body = output.pop().expect("abstraction body is scheduled");
                output.push(list([string("^"), string(binder), body]));
            },
            Task::FinishColl { count, remainder } => {
                let start = output.len() - count;
                let elements = list(output.drain(start..));
                let remainder = remainder.map(string).unwrap_or(RhoValue::Nil);
                output.push(list([string("coll"), elements, remainder]));
            },
            Task::FinishTypedColl { element, count, remainder } => {
                let start = output.len() - count;
                let elements = list(output.drain(start..));
                let remainder = remainder.map(string).unwrap_or(RhoValue::Nil);
                output.push(list([string("coll_typed"), string(element), elements, remainder]));
            },
        }
    }
    output.pop().expect("AST encoder produces one value")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoweringError {
    UnknownCategory(String),
    UnknownArgument { rule: String, argument: String },
    ProjectionOfNonCollection { rule: String, argument: String },
    DuplicateArgument { rule: String, argument: String },
    InvalidCanonical(ValueDecodeError),
    InvalidCore(Vec<core::ValidationError>),
}

/// Lower an elaborated presentation into the backend-neutral parser IR.
pub fn presentation_to_core(
    name: &str,
    presentation: &Presentation,
) -> Result<core::GrammarCoreV1, LoweringError> {
    let value =
        presentation_to_value(name, presentation).map_err(LoweringError::InvalidCanonical)?;
    let schema =
        crate::schema::decode_composed(&value, None).map_err(LoweringError::InvalidCanonical)?;
    schema.lower().map_err(LoweringError::InvalidCanonical)
}

#[allow(dead_code)]
fn presentation_to_core_legacy(
    name: &str,
    presentation: &Presentation,
) -> Result<core::GrammarCoreV1, LoweringError> {
    let mut output = core::GrammarCoreV1::new(name);
    output.provenance.frontend = "mettail-module/theory-v1".into();
    output.categories = presentation
        .types
        .iter()
        .enumerate()
        .map(|(index, entry)| core::Category {
            id: core::CategoryId(index as u32),
            name: entry.cat.clone(),
            carrier: core::Carrier::Dynamic,
            primary: index == 0,
            admits_variables: true,
            scalar: None,
        })
        .collect();
    let category_ids: HashMap<&str, core::CategoryId> = output
        .categories
        .iter()
        .map(|category| (category.name.as_str(), category.id))
        .collect();

    let mut terminals = BTreeSet::new();
    for entry in &presentation.terms {
        for item in &entry.rule.syntax {
            if let Item::Terminal(text) = item {
                terminals.insert(text.clone());
            }
        }
    }
    output.tokens.push(core::TokenDefinition {
        id: core::TokenId(0),
        name: "Identifier".into(),
        pattern: core::TokenPattern::Builtin(core::BuiltinToken::Identifier),
        category: None,
        evaluation: None,
        priority: 0,
        mode: core::ModeId(0),
        channel: "main".into(),
        transition: core::ModeTransition::default(),
        decoder: core::TokenDecoder::Text,
        reservation: core::Reservation::None,
    });
    let mut terminal_ids = HashMap::new();
    for text in terminals {
        let id = core::TokenId(output.tokens.len() as u32);
        terminal_ids.insert(text.clone(), id);
        output.tokens.push(core::TokenDefinition {
            id,
            name: format!("literal/{text}"),
            pattern: core::TokenPattern::Literal(text),
            category: None,
            evaluation: None,
            priority: 1,
            mode: core::ModeId(0),
            channel: "main".into(),
            transition: core::ModeTransition::default(),
            decoder: core::TokenDecoder::Unit,
            reservation: core::Reservation::Contextual,
        });
    }
    output.modes[0].token_ids = output.tokens.iter().map(|token| token.id).collect();

    for (index, entry) in presentation.terms.iter().enumerate() {
        let rule = &entry.rule;
        let result = *category_ids
            .get(rule.result.as_str())
            .ok_or_else(|| LoweringError::UnknownCategory(rule.result.clone()))?;
        let arguments = argument_table(rule, &category_ids)?;
        let mut syntax = Vec::new();
        for item in &rule.syntax {
            match item {
                Item::Terminal(text) => {
                    syntax.push(core::SyntaxItem::Token(terminal_ids[text]));
                },
                Item::ArgRef(argument) => {
                    let descriptor = arguments.get(argument.as_str()).ok_or_else(|| {
                        LoweringError::UnknownArgument {
                            rule: rule.label.clone(),
                            argument: argument.clone(),
                        }
                    })?;
                    syntax.push(match descriptor {
                        Argument::Category(category) => core::SyntaxItem::Category {
                            category: *category,
                            slot: argument.clone(),
                        },
                        Argument::Identifier => {
                            core::SyntaxItem::CaptureIdent { slot: argument.clone() }
                        },
                        Argument::Collection { element, kind } => core::SyntaxItem::Collection {
                            slot: argument.clone(),
                            key: None,
                            element: *element,
                            separator: String::new(),
                            kind: *kind,
                            key_value_separator: None,
                            trailing_separator: false,
                        },
                    });
                },
                Item::Projection { arg, sep } => {
                    let descriptor = arguments.get(arg.as_str()).ok_or_else(|| {
                        LoweringError::UnknownArgument {
                            rule: rule.label.clone(),
                            argument: arg.clone(),
                        }
                    })?;
                    let Argument::Collection { element, kind } = descriptor else {
                        return Err(LoweringError::ProjectionOfNonCollection {
                            rule: rule.label.clone(),
                            argument: arg.clone(),
                        });
                    };
                    syntax.push(core::SyntaxItem::Collection {
                        slot: arg.clone(),
                        key: None,
                        element: *element,
                        separator: sep.clone(),
                        kind: *kind,
                        key_value_separator: None,
                        trailing_separator: false,
                    });
                },
            }
        }
        let constructor = core::ConstructorId(index as u32);
        let input_arity = rule.context.len() as u16;
        output.reductions.push(core::ReductionPlan {
            output_category: result,
            constructor,
            input_arity,
            fields: (0..input_arity).map(core::FieldSource::Input).collect(),
            evaluation: None,
            evaluation_mode: None,
            tier: None,
        });
        output.productions.push(core::Production {
            authored: None,
            id: core::ProductionId(index as u32),
            constructor,
            label: rule.label.clone(),
            result,
            syntax,
            precedence: core::Precedence::default(),
            classification: core::ProductionClass {
                binder: rule
                    .context
                    .iter()
                    .any(|binding| matches!(binding, Binding::Binder { .. })),
                collection: rule.context.iter().any(|binding| {
                    matches!(binding, Binding::Plain { sort: Sort::Coll { .. }, .. })
                }),
                ..core::ProductionClass::default()
            },
            reduction: index as u32,
            provenance: Some(core::SourceProvenance {
                uri: None,
                line: rule.span.line,
                column: rule.span.col,
            }),
        });
    }

    let constructors: HashMap<&str, core::ConstructorId> = output
        .productions
        .iter()
        .map(|production| (production.label.as_str(), production.constructor))
        .collect();
    for equation in &presentation.equations {
        let mut labels = Vec::new();
        equation.eq.lhs.labels(&mut labels);
        equation.eq.rhs.labels(&mut labels);
        output.semantic_dependencies.push(
            labels
                .iter()
                .filter_map(|label| constructors.get(label.as_str()).copied())
                .collect(),
        );
    }
    for rewrite in &presentation.rewrites {
        let mut labels = Vec::new();
        rewrite.rw.lhs.labels(&mut labels);
        rewrite.rw.rhs.labels(&mut labels);
        output.semantic_dependencies.push(
            labels
                .iter()
                .filter_map(|label| constructors.get(label.as_str()).copied())
                .collect(),
        );
    }
    output.validate().map_err(LoweringError::InvalidCore)?;
    Ok(output)
}

#[derive(Clone, Copy)]
enum Argument {
    Category(core::CategoryId),
    Identifier,
    Collection {
        element: core::CategoryId,
        kind: core::CollectionKind,
    },
}

fn argument_table<'a>(
    rule: &'a TermRule,
    categories: &HashMap<&str, core::CategoryId>,
) -> Result<HashMap<&'a str, Argument>, LoweringError> {
    let mut output = HashMap::new();
    for binding in &rule.context {
        match binding {
            Binding::Plain { name, sort, .. } => {
                let argument = match sort {
                    Sort::Cat(category) => Argument::Category(
                        *categories
                            .get(category.as_str())
                            .ok_or_else(|| LoweringError::UnknownCategory(category.clone()))?,
                    ),
                    Sort::Coll { kind, of } => Argument::Collection {
                        element: *categories
                            .get(of.as_str())
                            .ok_or_else(|| LoweringError::UnknownCategory(of.clone()))?,
                        kind: match kind {
                            CollKind::HashBag => core::CollectionKind::Bag,
                            CollKind::Set => core::CollectionKind::Set,
                            CollKind::List => core::CollectionKind::List,
                        },
                    },
                };
                if output.insert(name.as_str(), argument).is_some() {
                    return Err(LoweringError::DuplicateArgument {
                        rule: rule.label.clone(),
                        argument: name.clone(),
                    });
                }
            },
            Binding::Typed { name, .. } | Binding::TypedBinder { body: name, .. } => {
                return Err(LoweringError::InvalidCanonical(ValueDecodeError::new(
                    format!("$.terms.{}.{name}", rule.label),
                    "the legacy presentation lowering has no complete value types",
                )));
            },
            Binding::Binder { binder, body, to, .. } => {
                let category = *categories
                    .get(to.as_str())
                    .ok_or_else(|| LoweringError::UnknownCategory(to.clone()))?;
                for (name, argument) in [
                    (binder.as_str(), Argument::Identifier),
                    (body.as_str(), Argument::Category(category)),
                ] {
                    if output.insert(name, argument).is_some() {
                        return Err(LoweringError::DuplicateArgument {
                            rule: rule.label.clone(),
                            argument: name.to_string(),
                        });
                    }
                }
            },
        }
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lex::Span;
    use crate::pres::{CatEntry, ElemId, RwEntry, TermEntry};

    #[test]
    fn authored_rewrites_preserve_legacy_records_and_optional_fields() {
        let span = Span { line: 1, col: 1 };
        let typed = |name: &str, sort: Sort| RewriteBinding { name: name.into(), sort };
        let context = |name: &str, sort: Sort| {
            RewriteContextBinding::try_new(name.into(), sort_to_value(&sort)).unwrap()
        };
        let immediate = RewriteDecl {
            name: "Immediate".into(),
            context: Vec::new(),
            premises: Vec::new(),
            lhs: Ast::Var("x".into(), span),
            rhs: Ast::Literal(NativeLiteral::Integer(-7), span),
            graph: None,
            span,
        };
        let ordered = RewriteDecl {
            name: "Ordered".into(),
            context: vec![
                context("pieces", Sort::Coll { kind: CollKind::List, of: "Text".into() }),
                context("i", Sort::Cat("Nat".into())),
            ],
            premises: vec![
                RewritePremise::Intrinsic {
                    op: "utf8_concat_many".into(),
                    inputs: vec!["pieces".into()],
                    outputs: vec![typed("t", Sort::Cat("Text".into()))],
                },
                RewritePremise::Intrinsic {
                    op: "utf8_at_end".into(),
                    inputs: vec!["t".into(), "i".into()],
                    outputs: vec![typed("b", Sort::Cat("Flag".into()))],
                },
            ],
            lhs: Ast::SExp(
                "Start".into(),
                vec![Ast::Literal(NativeLiteral::Boolean(false), span)],
                span,
            ),
            rhs: Ast::TypedColl {
                element: "Text".into(),
                elements: vec![
                    Ast::Var("t".into(), span),
                    Ast::Literal(NativeLiteral::String("".into()), span),
                ],
                remainder: None,
                span,
            },
            graph: None,
            span,
        };
        let presentation = Presentation {
            rewrites: vec![
                RwEntry { id: ElemId(1), rw: immediate },
                RwEntry { id: ElemId(2), rw: ordered },
            ],
            ..Presentation::default()
        };
        let actual = presentation_to_value("Regex", &presentation).expect("canonical value");
        let expected = map([
            ("mettail", string("language/2")),
            ("name", string("Regex")),
            (
                "rewrites",
                list([
                    map([
                        ("name", string("Immediate")),
                        ("left", string("x")),
                        ("right", list([string("lit"), string("i128"), RhoValue::Integer(-7)])),
                    ]),
                    map([
                        ("name", string("Ordered")),
                        (
                            "context",
                            list([
                                list([
                                    string("typed"),
                                    string("pieces"),
                                    list([string("vec"), string("Text")]),
                                ]),
                                list([string("typed"), string("i"), string("Nat")]),
                            ]),
                        ),
                        (
                            "premises",
                            list([
                                list([
                                    string("intrinsic"),
                                    map([
                                        ("op", string("utf8_concat_many")),
                                        ("inputs", list([string("pieces")])),
                                        (
                                            "outputs",
                                            list([list([
                                                string("typed"),
                                                string("t"),
                                                string("Text"),
                                            ])]),
                                        ),
                                    ]),
                                ]),
                                list([
                                    string("intrinsic"),
                                    map([
                                        ("op", string("utf8_at_end")),
                                        ("inputs", list([string("t"), string("i")])),
                                        (
                                            "outputs",
                                            list([list([
                                                string("typed"),
                                                string("b"),
                                                string("Flag"),
                                            ])]),
                                        ),
                                    ]),
                                ]),
                            ]),
                        ),
                        (
                            "left",
                            list([
                                string("Start"),
                                list([string("lit"), string("bool"), RhoValue::Boolean(false)]),
                            ]),
                        ),
                        (
                            "right",
                            list([
                                string("coll_typed"),
                                string("Text"),
                                list([
                                    string("t"),
                                    list([string("lit"), string("str"), string("")]),
                                ]),
                                RhoValue::Nil,
                            ]),
                        ),
                    ]),
                ]),
            ),
        ]);
        assert_eq!(actual, expected);
        let RhoValue::Map(ref expected_fields) = expected else {
            unreachable!()
        };
        let (_, decoded) = legacy_value_to_presentation(&map([
            ("mettail", string("language/2")),
            ("name", string("Regex")),
            ("types", list([])),
            ("exports", list([])),
            ("terms", list([])),
            ("equations", list([])),
            ("rewrites", expected_fields.get("rewrites").unwrap().clone()),
        ]))
        .expect("legacy presentation round trip");
        assert_eq!(presentation_to_value("Regex", &decoded).unwrap(), actual);
    }

    #[test]
    fn module_result_has_language_2_value_and_valid_core() {
        let span = Span { line: 1, col: 1 };
        let presentation = Presentation {
            types: vec![CatEntry {
                id: ElemId(1),
                cat: "Expr".into(),
                admits_variables: true,
                carrier: None,
                span,
            }],
            terms: vec![TermEntry {
                id: ElemId(2),
                rule: TermRule {
                    label: "Zero".into(),
                    context: Vec::new(),
                    syntax: vec![Item::Terminal("0".into())],
                    result: "Expr".into(),
                    associativity: None,
                    prefix_binding_power: None,
                    grouping: false,
                    span,
                },
                span,
            }],
            ..Presentation::default()
        };
        let value = presentation_to_value("Tiny", &presentation).expect("canonical value");
        let RhoValue::Map(map) = &value else {
            panic!("spec must be a map")
        };
        assert_eq!(map.get("mettail"), Some(&string("language/2")));
        let core = presentation_to_core("Tiny", &presentation).expect("valid core");
        let value = presentation_to_value("Tiny", &presentation).expect("canonical value");
        let decoded = value_to_core(&value).expect("canonical value lowers");
        assert_eq!(
            core.fingerprint().expect("surface fingerprint"),
            decoded.fingerprint().expect("value fingerprint")
        );
        assert_eq!(core.productions.len(), 1);
    }

    #[test]
    fn rho_value_lifecycle_is_stack_safe_beyond_the_admission_bound() {
        std::thread::Builder::new()
            .name("rho-value-lifecycle-small-stack".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut value = RhoValue::Nil;
                for _ in 0..20_000 {
                    value = RhoValue::List(vec![value]);
                }
                let cloned = value.clone();
                assert_eq!(value, cloned);
                assert_eq!(value.cmp(&cloned), std::cmp::Ordering::Equal);
                assert_eq!(value.fingerprint(), cloned.fingerprint());
                assert!(format!("{value:?}").starts_with("List([List(["));
                let error = admit_canonical_value(&value).expect_err("depth must be rejected");
                assert!(error.message.contains("nesting exceeds"));
                drop(cloned);
                drop(value);
            })
            .expect("spawn lifecycle worker")
            .join()
            .expect("lifecycle operations must not overflow or panic");
    }

    #[test]
    fn canonical_data_merge_is_stack_safe_beyond_the_admission_bound() {
        std::thread::Builder::new()
            .name("rho-value-merge-small-stack".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut target = RhoValue::String("leaf".into());
                let mut incoming = RhoValue::String("leaf".into());
                for _ in 0..20_000 {
                    target = RhoValue::Map(BTreeMap::from([("next".into(), target)]));
                    incoming = RhoValue::Map(BTreeMap::from([("next".into(), incoming)]));
                }
                merge_values(&mut target, incoming, "$").expect("equal maps merge");
                let error = admit_canonical_value(&target).expect_err("depth must be rejected");
                assert!(error.message.contains("nesting exceeds"));
            })
            .expect("spawn merge worker")
            .join()
            .expect("canonical merge must not overflow or panic");
    }

    #[test]
    fn collection_remainder_uses_the_canonical_remainder_slot() {
        let span = Span { line: 1, col: 1 };
        let ast = Ast::Coll(
            vec![Ast::SExp("PZero".into(), Vec::new(), span), Ast::Remainder("rest".into(), span)],
            span,
        );
        let value = ast_to_value(&ast);
        let RhoValue::List(fields) = &value else {
            panic!("collection is a tagged list")
        };
        assert_eq!(fields.get(2), Some(&RhoValue::String("rest".into())));
        let decoded = decode_ast(&value, "$.ast").expect("canonical collection decodes");
        assert_eq!(crate::pres::render_ast(&decoded), "{(PZero), ...rest}");
    }
}

/// The ground sort names the stored term declarations mention: as a result
/// sort or as a sort in the type of a parameter or a binder. A parameter's
/// own name is not a mention, whatever it is.
///
/// The grammar core and the logic image both add the ground sorts a theory
/// mentions and does not declare. Both ask here, so they agree.
pub fn ground_sorts_mentioned(terms: Option<&RhoValue>) -> std::collections::BTreeSet<String> {
    fn sorts_in(ty: &RhoValue, found: &mut std::collections::BTreeSet<String>) {
        let mut pending = vec![ty];
        while let Some(value) = pending.pop() {
            match value {
                RhoValue::String(name) => {
                    if mettail_grammar_core::GroundSort::of_name(name).is_some() {
                        found.insert(name.clone());
                    }
                },
                RhoValue::List(values) => pending.extend(values),
                _ => {},
            }
        }
    }
    let mut found = std::collections::BTreeSet::new();
    let Some(RhoValue::List(terms)) = terms else {
        return found;
    };
    for term in terms {
        let RhoValue::Map(fields) = term else {
            continue;
        };
        if let Some(category) = fields.get("category") {
            sorts_in(category, &mut found);
        }
        let Some(RhoValue::List(context)) = fields.get("context") else {
            continue;
        };
        let mut pending: Vec<&RhoValue> = context.iter().collect();
        while let Some(parameter) = pending.pop() {
            let RhoValue::List(parts) = parameter else {
                continue;
            };
            match parts.as_slice() {
                [RhoValue::String(tag), _, ty, ..] if tag == "param" => sorts_in(ty, &mut found),
                [RhoValue::String(tag), _, _, ty] if tag == "binder" || tag == "binders" => {
                    sorts_in(ty, &mut found)
                },
                [RhoValue::String(tag), RhoValue::List(inner)] if tag == "optional" => {
                    pending.extend(inner)
                },
                _ => {},
            }
        }
    }
    found
}
