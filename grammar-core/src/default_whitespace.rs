#[inline(always)]
pub fn is_default_ascii_whitespace(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | b'\r')
}

pub fn try_skip_default_whitespace<E>(
    input: &str,
    mut position: usize,
    mut admit: impl FnMut(usize) -> Result<(), E>,
) -> Result<usize, E> {
    let bytes = input.as_bytes();
    loop {
        let start = position;
        while position < bytes.len() && is_default_ascii_whitespace(bytes[position]) {
            admit(1)?;
            position += 1;
        }
        while position < bytes.len() && bytes[position] >= 0x80 {
            let Some(character) = input.get(position..).and_then(|tail| tail.chars().next()) else {
                break;
            };
            if !character.is_whitespace() {
                break;
            }
            let width = character.len_utf8();
            admit(width)?;
            position += width;
        }
        if position == start {
            return Ok(position);
        }
    }
}
