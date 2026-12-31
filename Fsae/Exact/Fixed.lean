import Fsae.Exact.Interval

/-!
# Fixed-point intervals, and formulas read two ways

`Iv` holds two whole numbers of `1 / one`, rounded outwards after every product, so long calculations stay fast. A formula `Fm` is
written once and read over the reals (in the statements) and over `Iv` (in the checker).
`FsaeProofs/Bridge/Fixed.lean` proves that the `Iv` reading contains the real one.
-/

namespace Fsae

structure Iv where
  lo : Int
  hi : Int
  deriving Repr, Inhabited, DecidableEq

namespace Iv
def one : Int := 2 ^ 50

def down (a b : Int) : Int := a / b
def up (a b : Int) : Int := -((-a) / b)
def ofRat (q : Rat) : Iv := ⟨down (q.num * one) q.den, up (q.num * one) q.den⟩
def ofInterval (i : Interval) : Iv := ⟨(ofRat i.lo).lo, (ofRat i.hi).hi⟩
def add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩
def mul (a b : Iv) : Iv :=
  let p := a.lo * b.lo; let q := a.lo * b.hi; let r := a.hi * b.lo; let s := a.hi * b.hi
  ⟨down (min (min p q) (min r s)) one, up (max (max p q) (max r s)) one⟩
def toFloat (a : Int) : Float := Float.ofInt a / Float.ofInt one
end Iv

inductive Fm (V : Type) where
  | var (v : V)
  | int (n : Int)
  | add (a b : Fm V)
  | sub (a b : Fm V)
  | mul (a b : Fm V)

namespace Fm
instance {V} : Coe V (Fm V) := ⟨.var⟩
instance {V} {n : Nat} : OfNat (Fm V) n := ⟨.int n⟩
instance {V} : Add (Fm V) := ⟨.add⟩
instance {V} : Sub (Fm V) := ⟨.sub⟩
instance {V} : Mul (Fm V) := ⟨.mul⟩

def iv {V} (e : V → Iv) : Fm V → Iv
  | .var v => e v
  | .int n => ⟨n * Iv.one, n * Iv.one⟩
  | .add a b => (a.iv e).add (b.iv e)
  | .sub a b => (a.iv e).sub (b.iv e)
  | .mul a b => (a.iv e).mul (b.iv e)
end Fm

end Fsae
