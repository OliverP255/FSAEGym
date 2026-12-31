/-! # The data of `details.json`: named sections of items with typed fields. See `Fsae/Details.lean`. -/

namespace Fsae

inductive Atom where
  | num (q : Rat)
  | word (s : String)
  | flag (b : Bool)
  deriving DecidableEq, Repr, Inhabited

abbrev Item := List (String × Atom)
abbrev Details := List (String × List Item)

end Fsae
