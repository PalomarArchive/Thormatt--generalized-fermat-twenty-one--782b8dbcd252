module

public import Proofs.Beal.VariableSplitThirdPack
public import Proofs.Beal.VariableSplitThirdPair
import Mathlib.Tactic

/-! # Executable bivariate checks for the two division certificates

The integer does not have to be reduced at each multiplication.
One reduction per row keeps the substitution X ↦ w⁻¹ X inexpensive.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdCheck
open VariableSplitThirdPack VariableSplitThirdPair Polynomial
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option exponentiation.threshold 2000

structure Code where
  a : ℤ
  s : ℕ
  k : ℕ

def atom (x : ℤ) (i j : ℕ) : Code := ⟨x*(radix:ℤ)^(i+stride*j),x.natAbs,i⟩

instance : Add Code := ⟨fun x y => ⟨x.a+y.a,x.s+y.s,max x.k y.k⟩⟩
instance : Neg Code := ⟨fun x => ⟨-x.a,x.s,x.k⟩⟩
instance : Sub Code := ⟨fun x y => x + -y⟩
instance : Mul Code := ⟨fun x y => ⟨x.a*y.a,x.s*y.s,x.k+y.k⟩⟩

def trim (x : Code) : Code := ⟨x.a%modulus,x.s,x.k⟩
def test (x : Code) : Bool := decide (x.a%modulus=0 ∧ x.s+1 < radix ∧ x.k < stride)

def pack (l : List ℤ) : Code :=
  l.foldr (fun c x => atom c 0 0 + atom 1 0 1 * x) (atom 0 0 0)

def rows (k : Code) (s : Rows) : Code :=
  s.foldr (fun l p => trim (pack l + k*p)) (atom 0 0 0)

def normal (s : Rows) : Code := rows (atom 1 1 0) s
def star (s : Rows) : Code := rows (atom 1 1 28) s
def rotate (s : Rows) : Code := atom 1 0 14 * star s

variable {M : Type*} [CommRing M] {h t v u : M} {c d : Code}
def Good (h t : M) (c : Code) (v : M) : Prop := Bound h t v c.a c.s c.k

namespace Good

theorem atom (h t : M) (x : ℤ) (i j : ℕ) :
    Good h t (atom x i j) (x*(h^i*t^j)) := Bound.atom x i j

theorem scalar (h t : M) (x : ℤ) :
    Good h t (VariableSplitThirdCheck.atom x 0 0) (x:M) := by
  simpa only [pow_zero,one_mul,mul_one] using atom h t x 0 0

theorem add (p : Good h t c v) (q : Good h t d u) : Good h t (c+d) (v+u) :=
  Bound.add p q

theorem mul (p : Good h t c v) (q : Good h t d u) : Good h t (c*d) (v*u) :=
  Bound.mul p q

theorem neg (p : Good h t c v) : Good h t (-c) (-v) := Bound.neg p

theorem sub (p : Good h t c v) (q : Good h t d u) : Good h t (c-d) (v-u) := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

theorem trim (p : Good h t c v) : Good h t (trim c) v :=
  Bound.congr p (by show c.a % modulus = c.a % modulus % modulus; rw [Int.emod_emod])

theorem zero_value (p : Good h t c v) (ht : t^29=1) (e : test c = true) : v = 0 := by
  obtain ⟨a,b,k⟩ := of_decide_eq_true e
  exact Bound.zero_value p a b k ht

theorem line (h t : M) (l : List ℤ) : Good h t (pack l) (line t l) := by
  induction l with
  | nil => simpa only [Int.cast_zero] using! scalar h t 0
  | cons c l ih =>
    have e := (scalar h t c).add ((atom h t 1 0 1).mul ih)
    rw [Int.cast_one,pow_zero,pow_one,one_mul,one_mul] at e
    exact e

theorem pack (w : M) (l : List ℤ) :
    Good X (C w) (pack l) (C (VariableSplitThirdPair.line w l)) := by
  rw [line_map]
  exact line _ _ _

theorem rows (w : M) {k : Code} {x : M[X]} (hx : Good X (C w) k x) (s : Rows) :
    Good X (C w) (rows k s) ((poly w s).comp x) := by
  induction s with
  | nil =>
    change Good X (C w) _ ((0:M[X]).comp x)
    rw [zero_comp]
    simpa only [Int.cast_zero] using! scalar X (C w) 0
  | cons l s ih =>
    change Good X (C w) _ ((C (VariableSplitThirdPair.line w l) + X*poly w s).comp x)
    rw [add_comp,C_comp,mul_comp,X_comp]
    exact ((pack w l).add (hx.mul ih)).trim

theorem normal (w : M) (s : Rows) : Good X (C w) (normal s) (poly w s) := by
  have hx := atom X (C w) 1 1 0
  rw [Int.cast_one,pow_one,pow_zero,mul_one,one_mul] at hx
  simpa only [comp_X] using! rows w hx s

end Good

variable {K : Type*} [Field K] {w : K}

theorem Good.star (hw : IsPrimitiveRoot w 29) (s : Rows) :
    Good X (C w) (star s) (rescale w⁻¹ (poly w s)) := by
  have e : w^28 = w⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_succ]; exact hw.pow_eq_one)
  have hx := Good.atom X (C w) 1 1 28
  rw [Int.cast_one,pow_one,one_mul,←map_pow,e,mul_comm] at hx
  exact Good.rows w hx s

theorem Good.rotate (hw : IsPrimitiveRoot w 29) (s : Rows) :
    Good X (C w) (rotate s) (C (w^14) * rescale w⁻¹ (poly w s)) := by
  have hx := Good.atom X (C w) 1 0 14
  rw [Int.cast_one,pow_zero,one_mul,one_mul,←map_pow] at hx
  exact hx.mul (Good.star hw s)

/-- Multiplication by w−1 converts reduction by Φ₂₉ to cyclic reduction. -/
def check (x : Code) : Bool := test ((atom 1 0 1 - atom 1 0 0)*x)

theorem Good.checked {v : K[X]} (p : Good X (C w) c v)
    (hw : IsPrimitiveRoot w 29) (e : check c = true) : v = 0 := by
  have hx := ((Good.atom X (C w) 1 0 1).sub (Good.scalar X (C w) 1)).mul p
  rw [Int.cast_one,pow_zero,pow_one,one_mul,one_mul] at hx
  have hz : C w - 1 ≠ (0 : K[X]) := by
    rw [sub_ne_zero,←map_one C]
    exact C_injective.ne (hw.ne_one (by decide))
  exact (mul_eq_zero.mp (hx.zero_value (by rw [←map_pow,hw.pow_eq_one,map_one]) e)).resolve_left hz

#print axioms Good.checked
#print axioms Good.normal
#print axioms Good.rotate
end Proofs.Beal.VariableSplitThirdCheck
