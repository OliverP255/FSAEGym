/-!
# Strict pre-scan of raw JSON text

`Lean.Json.parse` is exact (numbers become `JsonNumber`, a decimal mantissa and
exponent), but it silently accepts two things a checker must not:

* **duplicate object keys** (the last one wins, so `{"od": 25.4, "od": 50}`
  would quietly mean 50), and
* **huge number literals** (`1e100000000` makes the parser build a
  100-million-digit integer).

This pass rejects both before `Json.parse` runs, along with nesting deeper than
`maxDepth` and inputs larger than `maxBytes`. It does not validate JSON syntax;
`Json.parse` does that afterwards. Keys containing escape sequences are rejected
outright: a key written with a backslash-u escape decodes to the same text as
one written plainly, so it could hide a duplicate, and no `design.json` key
needs an escape.
-/

namespace Chassis.StrictJson

/-- Largest accepted input (bytes). -/
def maxBytes : Nat := 5000000
/-- Most digits accepted in a number's mantissa. -/
def maxDigits : Nat := 60
/-- Largest accepted decimal exponent magnitude. -/
def maxExponent : Nat := 400
/-- Deepest accepted nesting of objects and arrays (design.json needs about 6). -/
def maxDepth : Nat := 64

inductive Frame where
  | obj (keys : List String) (expectKey : Bool)
  | arr

/-- Read a string body after its opening quote. Returns the raw (still escaped)
content, whether it contained an escape, and the text after the closing quote.
`none` means the string is unterminated. -/
def readString : List Char → List Char → Bool → Option (String × Bool × List Char)
  | [], _, _ => none
  | '"' :: rest, acc, esc => some (String.ofList acc.reverse, esc, rest)
  | '\\' :: c :: rest, acc, _ => readString rest (c :: '\\' :: acc) true
  | ['\\'], _, _ => none
  | c :: rest, acc, esc => readString rest (c :: acc) esc

def isNumChar (c : Char) : Bool :=
  c.isDigit || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E'

/-- `some message` if a number literal is too large to accept. -/
def checkNumber (tok : List Char) : Option String :=
  let (mant, expPart) := tok.span (fun c => c != 'e' && c != 'E')
  if (mant.filter Char.isDigit).length > maxDigits then
    some s!"number {String.ofList tok} has more than {maxDigits} digits"
  else
    match expPart with
    | [] => none
    | _ :: e =>
      let ed := e.filter Char.isDigit
      if ed.length > 3 || ((String.ofList ed).toNat?.getD 0) > maxExponent then
        some s!"number {String.ofList tok} has an exponent larger than {maxExponent}"
      else none

partial def go (total : Nat) (cs : List Char) (stack : List Frame) : Except String Unit :=
  let at_ := fun (rest : List Char) => s!"character {total - rest.length}"
  match cs with
  | [] => .ok ()
  | c :: rest =>
    if c == '"' then
      match readString rest [] false with
      | none => .ok ()  -- unterminated string: Json.parse reports it
      | some (s, esc, rest') =>
        match stack with
        | .obj keys true :: st =>
          if esc then .error s!"{at_ cs}: object key \"{s}\" contains an escape sequence"
          else if keys.contains s then .error s!"{at_ cs}: duplicate key \"{s}\" in the same object"
          else go total rest' (.obj (s :: keys) false :: st)
        | _ => go total rest' stack
    else if (c == '{' || c == '[') && stack.length ≥ maxDepth then
      .error s!"{at_ cs}: objects and arrays are nested more than {maxDepth} deep"
    else if c == '{' then go total rest (.obj [] true :: stack)
    else if c == '[' then go total rest (.arr :: stack)
    else if c == '}' || c == ']' then go total rest stack.tail
    else if c == ',' then
      match stack with
      | .obj ks _ :: st => go total rest (.obj ks true :: st)
      | _ => go total rest stack
    else if c == ':' then
      match stack with
      | .obj ks _ :: st => go total rest (.obj ks false :: st)
      | _ => go total rest stack
    else if c == '-' || c.isDigit then
      let (tok, rest') := cs.span isNumChar
      match checkNumber tok with
      | some msg => .error s!"{at_ cs}: {msg}"
      | none => go total rest' stack
    else go total rest stack

/-- Reject duplicate keys, escaped keys, oversized numbers and oversized input. -/
def scan (s : String) : Except String Unit :=
  if s.utf8ByteSize > maxBytes then
    .error s!"input is larger than {maxBytes} bytes"
  else
    let cs := s.toList
    go cs.length cs []

end Chassis.StrictJson
