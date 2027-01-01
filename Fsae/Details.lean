import Fsae.Design
import Fsae.Exact.Tri

/-!
# Design details (`details.json`, format `fsae-car-details`) and the conditions rules put on them

The file is a set of named sections. A section is a list of items (one object counts as a list of one), and an item is a list of
typed fields: numbers, words and flags. An empty list declares that the car has no such thing; a section left out is not known.

A rule is a `Cond`: a formula over the fields. `Cond.eval` decides it in three values and `Cond.Holds` is what it means.
`FsaeProofs/Details.lean` proves once, for every `Cond`, that the two agree. A missing field or section is never a yes or a no.
-/

namespace Fsae

/-- What a condition is read against: the car, its details, and the item in hand. -/
structure Env where
  car : Design
  item : Item := []

def Env.with (e : Env) (i : Item) : Env := { e with item := i }
def Env.sect (e : Env) (s : String) : Option (List Item) := e.car.details.lookup s
/-- The only item of a section that has one item. -/
def Env.only (e : Env) (s : String) : Option Item := match e.sect s with
  | some [i] => some i
  | _ => none

def numOf (i : Item) (f : String) : Option Rat := match i.lookup f with | some (.num q) => some q | _ => none
def wordOf (i : Item) (f : String) : Option String := match i.lookup f with | some (.word s) => some s | _ => none
def flagOf (i : Item) (f : String) : Option Bool := match i.lookup f with | some (.flag b) => some b | _ => none

inductive FieldKind where
  | number | flag | word (values : List String)
  deriving Repr, Inhabited, BEq

structure FieldUse where
  sect : String
  name : String
  kind : FieldKind
  deriving Repr, Inhabited, BEq

/-- A number: a constant, a field of the item in hand, a field of a section's only item, a measurement of the car, or a calculation. -/
inductive Expr where
  | q (r : Rat)
  | f (name : String)
  | at_ (section_ name : String)
  | car (label : String) (m : Design → Option Rat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  /-- The number of items in a section. -/
  | count (section_ : String)
  /-- A calculation on the details and the car. `reads` lists every field it uses; the section "" is that of the item in hand. -/
  | calc (label : String) (reads : List FieldUse) (m : Env → Option Rat)

instance : OfNat Expr n := ⟨.q (OfNat.ofNat n)⟩
instance : Coe String Expr := ⟨.f⟩
instance : Add Expr := ⟨.add⟩
instance : Sub Expr := ⟨.sub⟩
instance : Mul Expr := ⟨.mul⟩

def both (g : Rat → Rat → Rat) : Option Rat → Option Rat → Option Rat
  | some x, some y => some (g x y)
  | _, _ => none

def Expr.val (e : Env) : Expr → Option Rat
  | .q r => some r
  | .f n => numOf e.item n
  | .at_ s n => (e.only s).bind (numOf · n)
  | .car _ m => m e.car
  | .add a b => both (· + ·) (a.val e) (b.val e)
  | .sub a b => both (· - ·) (a.val e) (b.val e)
  | .mul a b => both (· * ·) (a.val e) (b.val e)
  | .count s => (e.sect s).map fun l => (l.length : Rat)
  | .calc _ _ m => m e

inductive Cond where
  | le (a b : Expr)
  | lt (a b : Expr)
  /-- The field is one of `good`. A word of `bad` breaks it; any other word leaves it open. -/
  | word (name : String) (good bad : List String)
  | flag (name : String) (want : Bool)
  | and (a b : Cond)
  | or (a b : Cond)
  /-- `when a, b`. -/
  | imp (a b : Cond)
  /-- The section is given, and every item in it meets `c`. -/
  | all (section_ : String) (c : Cond)
  /-- The section is given, and some item in it meets `c`. -/
  | any (section_ : String) (c : Cond)

def cmp (p : Rat → Rat → Bool) : Option Rat → Option Rat → Tri
  | some x, some y => Tri.ofBool (p x y)
  | _, _ => .unknown

def Cond.eval : Cond → Env → Tri
  | .le a b, e => cmp (fun x y => decide (x ≤ y)) (a.val e) (b.val e)
  | .lt a b, e => cmp (fun x y => decide (x < y)) (a.val e) (b.val e)
  | .word n good bad, e => match wordOf e.item n with
    | some s => if s ∈ good then .yes else if s ∈ bad then .no else .unknown
    | none => .unknown
  | .flag n w, e => match flagOf e.item n with
    | some b => Tri.ofBool (b == w)
    | none => .unknown
  | .and a b, e => (a.eval e).and (b.eval e)
  | .or a b, e => (a.eval e).or (b.eval e)
  | .imp a b, e => Tri.imp (a.eval e) (b.eval e)
  | .all s c, e => match e.sect s with
    | some l => Tri.all l fun i => c.eval (e.with i)
    | none => .unknown
  | .any s c, e => match e.sect s with
    | some l => Tri.any l fun i => c.eval (e.with i)
    | none => .unknown

/-- What a condition means. -/
def Cond.Holds : Cond → Env → Prop
  | .le a b, e => ∃ x y, a.val e = some x ∧ b.val e = some y ∧ x ≤ y
  | .lt a b, e => ∃ x y, a.val e = some x ∧ b.val e = some y ∧ x < y
  | .word n good _, e => ∃ s, wordOf e.item n = some s ∧ s ∈ good
  | .flag n w, e => flagOf e.item n = some w
  | .and a b, e => a.Holds e ∧ b.Holds e
  | .or a b, e => a.Holds e ∨ b.Holds e
  | .imp a b, e => a.Holds e → b.Holds e
  | .all s c, e => ∃ l, e.sect s = some l ∧ ∀ i ∈ l, c.Holds (e.with i)
  | .any s c, e => ∃ l, e.sect s = some l ∧ ∃ i ∈ l, c.Holds (e.with i)

infix:50 " ≤. " => Cond.le
infix:50 " <. " => Cond.lt
infixr:35 " &. " => Cond.and
infixr:30 " |. " => Cond.or
infixr:25 " =>. " => Cond.imp

/-- The section has exactly one item, and it meets `c`. -/
def one (s : String) (c : Cond) : Cond := (.count s ≤. 1) &. (1 ≤. .count s) &. .all s c
/-- The section has at least one item, and every one meets `c`. -/
def some_ (s : String) (c : Cond) : Cond := (1 ≤. .count s) &. .all s c
/-- The section is declared empty. -/
def none_ (s : String) : Cond := .count s ≤. 0

/-! ## In words -/

def ratStr (r : Rat) : String :=
  if r.den = 1 then toString r.num else
    let neg := r < 0
    let n := ((if neg then -r else r) * 1000 + 1 / 2).floor.toNat
    let frac := toString (n % 1000)
    let s := toString (n / 1000) ++ "." ++ String.ofList (List.replicate (3 - frac.length) '0') ++ frac
    (if neg then "-" else "") ++ String.ofList (s.toList.reverse.dropWhile (· == '0')).reverse

def Expr.text : Expr → String
  | .q r => ratStr r
  | .f n => n
  | .at_ s n => s ++ "." ++ n
  | .car l _ => l
  | .add a b => s!"({a.text} + {b.text})"
  | .sub a b => s!"({a.text} - {b.text})"
  | .mul a b => s!"{a.text} x {b.text}"
  | .count s => s!"number of {s}"
  | .calc l _ _ => l

def Cond.text : Cond → String
  | .le a b => s!"{a.text} ≤ {b.text}"
  | .lt a b => s!"{a.text} < {b.text}"
  | .word n [g] _ => s!"{n} is {g}"
  | .word n good _ => s!"{n} is one of {", ".intercalate good}"
  | .flag n true => n
  | .flag n false => s!"not {n}"
  | .and a b => s!"{a.text} and {b.text}"
  | .or a b => s!"({a.text}, or {b.text})"
  | .imp a b => s!"(if {a.text} then {b.text})"
  | .all s c => s!"every {s}: [{c.text}]"
  | .any s c => s!"some {s}: [{c.text}]"

/-- The parts of a condition that are not a yes, each with its own answer. For reports only. -/
def Cond.why (e : Env) (where_ : String) : Cond → List (String × Tri × String)
  | .and a b => a.why e where_ ++ b.why e where_
  | .imp a b => match a.eval e with
    | .no => []
    | .yes => b.why e where_
    | .unknown => if b.eval e = .yes then [] else a.why e where_
  | .all s c => match e.sect s with
    | none => [(s, .unknown, "section not given")]
    | some l => (l.zipIdx).flatMap fun (i, n) =>
        c.why (e.with i) (s ++ match wordOf i "id" with | some x => "." ++ x | none => if l.length = 1 then "" else s!"[{n}]")
  | c@(.le a b) | c@(.lt a b) => match c.eval e with
    | .yes => []
    | t => [(where_, t, s!"needs {c.text}; got {((a.val e).map ratStr).getD "?"} and {((b.val e).map ratStr).getD "?"}")]
  | c@(.word n _ _) => match c.eval e with
    | .yes => []
    | t => [(where_, t, s!"needs {c.text}; got {(wordOf e.item n).getD "nothing"}")]
  | c@(.flag n _) => match c.eval e with
    | .yes => []
    | t => [(where_, t, s!"needs {c.text}; got {match flagOf e.item n with | some b => toString b | none => "nothing"}")]
  | c => match c.eval e with
    | .yes => []
    | t => [(where_, t, s!"needs {c.text}")]

/-! ## The file format, read off the conditions -/

def Expr.uses (s : String) : Expr → List FieldUse
  | .f n => [⟨s, n, .number⟩]
  | .at_ s' n => [⟨s', n, .number⟩]
  | .add a b | .sub a b | .mul a b => a.uses s ++ b.uses s
  | .calc _ rs _ => rs.map fun r => if r.sect == "" then { r with sect := s } else r
  | _ => []

/-- The sections an expression counts. -/
def Expr.counts : Expr → List String
  | .count s => [s]
  | .add a b | .sub a b | .mul a b => a.counts ++ b.counts
  | .calc _ rs _ => (rs.map (·.sect)).filter (· != "") |>.eraseDups
  | _ => []

def Cond.uses (s : String) : Cond → List FieldUse
  | .le a b | .lt a b => a.uses s ++ b.uses s
  | .word n g b => [⟨s, n, .word (g ++ b)⟩]
  | .flag n _ => [⟨s, n, .flag⟩]
  | .and a b | .or a b | .imp a b => a.uses s ++ b.uses s
  | .all s' c | .any s' c => c.uses s'

def Cond.sections : Cond → List String
  | .le a b | .lt a b => a.counts ++ b.counts
  | .and a b | .or a b | .imp a b => a.sections ++ b.sections
  | .all s c | .any s c => s :: c.sections
  | _ => []

/-- One rule read as a condition on the details. `exempt` names the parts of the rule that are not about the design. -/
structure DetailRule where
  id : String
  reading : String
  cond : Cond
  exempt : String := ""
  /-- The rule says "should". -/
  should : Bool := false

end Fsae
