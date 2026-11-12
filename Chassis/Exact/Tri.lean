/-!
# Three-valued answers

Every rule check answers `yes`, `no` or `unknown`. `unknown` is only used when a
quantity can't be compared exactly (it involves π or a square root) and it lies
within a certified interval of about 10⁻¹² around a limit, or when the rule
needs geometry the checker does not formalise yet. The proofs in
`ChassisProofs` show that `yes` implies the rule's statement over ℝ and `no`
implies its negation.
-/

namespace Chassis

inductive Tri where
  | yes | no | unknown
  deriving DecidableEq, Repr, Inhabited

namespace Tri

def and : Tri → Tri → Tri
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def or : Tri → Tri → Tri
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def not : Tri → Tri
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

def ofBool (b : Bool) : Tri := if b then .yes else .no

/-- `yes` if every item is `yes`, `no` if some item is `no`, otherwise `unknown`. -/
def all (l : List α) (f : α → Tri) : Tri := l.foldr (fun x acc => (f x).and acc) .yes

/-- `yes` if some item is `yes`, `no` if every item is `no`, otherwise `unknown`. -/
def any (l : List α) (f : α → Tri) : Tri := l.foldr (fun x acc => (f x).or acc) .no

/-- `a → b`, read as "if a then b". -/
def imp (a b : Tri) : Tri := a.not.or b

/-- Keep `yes`; anything else becomes `unknown`. -/
def onlyYes : Tri → Tri
  | .yes => .yes
  | _ => .unknown

/-- Turn `no` into `unknown` when `c` holds (used where a failure might be a
case the checker cannot see, such as a member split into several pieces). -/
def softenNo (c : Bool) : Tri → Tri
  | .no => if c then .unknown else .no
  | t => t

def toString : Tri → String
  | .yes => "yes" | .no => "no" | .unknown => "unknown"

instance : ToString Tri := ⟨Tri.toString⟩

end Tri

end Chassis
