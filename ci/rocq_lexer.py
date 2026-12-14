"""A small Rocq lexer for the source policy checks (ci/check_admitted.py, ci/hardware_axioms.py).

It is not a parser. It removes comments and string literals the way the Rocq
lexer does, and it splits the remaining code into sentences, so that checks can
match vernacular commands and tactics as tokens instead of as text on a line.

- Comments nest. A string literal inside a comment is lexed as a string, so a
  "*)" inside it does not close the comment (as in Rocq).
- A string literal runs to the next unpaired quote; "" is an escaped quote.
- Every removed character becomes a space, and every newline is kept, so the
  offsets and line numbers of the remaining code are those of the source.
- A sentence ends at a period followed by white space or the end of the file.
  The bullets -, +, * and the braces { and } that start a sentence are
  sentences of their own, as is a goal selector such as "2:" or "all:".
"""
import re

IDENT_CHAR = re.compile(r"[\w']")


TOKEN = re.compile(r'\(\*|\*\)|"')
STRING_BODY = re.compile(r'(?:[^"]|"")*"')
NOT_NEWLINE = re.compile(r"[^\n]")


def code_only(source):
    """The source with comments and string literals blanked; raise ValueError if one is unclosed."""
    pieces, pos, depth, kept = [], 0, 0, 0

    def blank(start, end):
        pieces.append(source[kept:start])
        pieces.append(NOT_NEWLINE.sub(" ", source[start:end]))
        return end

    comment_start = None
    while True:
        match = TOKEN.search(source, pos)
        if match is None:
            break
        token, pos = match.group(), match.end()
        if token == "(*":
            if depth == 0:
                comment_start = match.start()
            depth += 1
        elif token == "*)":
            if depth:
                depth -= 1
                if depth == 0:
                    kept = blank(comment_start, pos)
        else:
            body = STRING_BODY.match(source, pos)
            if body is None:
                raise ValueError("Unclosed string literal")
            if depth == 0:
                kept = blank(match.start(), body.end())
            pos = body.end()
    if depth:
        raise ValueError("Unclosed comment")
    pieces.append(source[kept:])
    return "".join(pieces)


SENTENCE_END = re.compile(r"\.(?=\s|$)")
# A bullet, a brace, or a goal selector at the start of a sentence (each is a sentence of its own).
LEADING = re.compile(r"\s*(?:[-+*]+|[{}]|(?:\d+(?:\s*-\s*\d+)?(?:\s*,\s*\d+(?:\s*-\s*\d+)?)*|all|par|!|\[\s*\w+\s*\])\s*:(?!=))")


def sentences(code):
    """(offset, text) of each sentence of blanked code, without its leading bullets, braces and selectors.

    offset is the position of the first character of text in code; text excludes the final period."""
    start = 0
    for match in list(SENTENCE_END.finditer(code)) + [None]:
        end = match.start() if match else len(code)
        offset = start
        while True:
            lead = LEADING.match(code, offset, end)
            if not lead or lead.end() == offset:
                break
            offset = lead.end()
        while offset < end and code[offset].isspace():
            offset += 1
        text = code[offset:end]
        if text.strip():
            yield offset, text
        start = match.end() if match else len(code)


def line_of(code, offset):
    return code.count("\n", 0, offset) + 1


def is_identifier_at(text, start, end):
    """text[start:end] is a whole, unqualified identifier: not part of a longer or qualified name."""
    before = text[start - 1] if start > 0 else " "
    after = text[end] if end < len(text) else " "
    if IDENT_CHAR.match(before) or IDENT_CHAR.match(after) or before == ".":
        return False
    return not (after == "." and end + 1 < len(text) and IDENT_CHAR.match(text[end + 1]))
