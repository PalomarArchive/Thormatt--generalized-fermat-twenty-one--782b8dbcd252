module

public import Proofs.Beal.VariableR301UnitAnchor
public import Proofs.Beal.VariableR301UnitTarget
public import Proofs.Beal.VariableSplitSymbolCoordinate
import Mathlib.Tactic

/-! # Real coordinates on conductor 301

An additive functional on the multiplicative group kills seventh roots
and minus one. Subtracting half of its value on the monomial zⁱξᵃ
from its value on the difference gives a simultaneous-inversion invariant.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitReal
open VariableR301Admissible (z ξ hz hξ)
open VariableR301UnitAction
open VariableR301UnitAnchor VariableSplitSymbolCoordinate
local notation "E" => VariableOrbitUnits.E 301
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1000000

variable {φ : E → R} (h : Functional φ)
section
include h

theorem one : φ 1 = 0 := by
  have e := h.2 1 1 one_ne_zero one_ne_zero
  simpa using e.symm

theorem pw {x : E} (hx : x ≠ 0) (n : ℕ) : φ (x^n) = (n:R)*φ x := by
  induction n with
  | zero => simp [one h]
  | succ n ih =>
    rw [pow_succ,h.2 _ _ (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem div {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    φ (x/y) = φ x - φ y := by
  rw [eq_sub_iff_add_eq,←h.2 _ _ (div_ne_zero hx hy) hy,div_mul_cancel₀ _ hy]

theorem neg (x : E) : φ (-x) = φ x := by
  by_cases e : x=0
  · simp [e]
  apply mul_left_cancel₀ (by decide : ((2:ℕ):R) ≠ 0)
  rw [←pw h (neg_ne_zero.mpr e),←pw h e,neg_sq]

theorem kills : φ z = 0 := by
  apply mul_left_cancel₀ (by decide : ((7:ℕ):R) ≠ 0)
  rw [←pw h (hz.ne_zero (by decide)),hz.pow_eq_one,one h,mul_zero]

end

abbrev Plane := S → R → R
def W (i : S) (a : R) : E := z^i.val * ξ^a.val
def real (φ : E → R) (i : S) (a : R) : R := φ (1-W i a) - a * φ ξ / 2

theorem nz (i : S) (a : R) : W i a ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (hz.ne_zero (by decide))) (pow_ne_zero _ (hξ.ne_zero (by decide)))

theorem W_nat (i a : ℕ) : W i a = z^i * ξ^a := by
  rw [W,ZMod.val_natCast,ZMod.val_natCast,←pow_eq_pow_mod _ hz.pow_eq_one,
    ←pow_eq_pow_mod _ hξ.pow_eq_one]

theorem W_inv (i : S) (a : R) : W (-i) (-a) = (W i a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [W,W,mul_mul_mul_comm,←VariableSplitSymbolCochain.pow_add_mod hz,
    ←VariableSplitSymbolCochain.pow_add_mod hξ,neg_add_cancel,neg_add_cancel]
  simp

theorem W_action (d : Δ) (i a : ℕ) :
    b d (z^i*ξ^a) = W (sign7 d.1 * i) ((d.2:R)*a) := by
  rw [map_mul,map_pow (b d) z i,map_pow (b d) ξ a,b_z,b_ξ,W]
  have t (x : S) : z^(x*(i:S)).val = (z^x.val)^i := by
    rw [←pow_mul z x.val i]
    apply pow_eq_pow_of_modEq _ hz.pow_eq_one
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have u : ξ^((d.2:R)*(a:R)).val = (ξ^d.2.val.val)^a := by
    rw [←pow_mul ξ d.2.val.val a]
    apply pow_eq_pow_of_modEq _ hξ.pow_eq_one
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [u,t,sign7]
  split_ifs
  · rw [ZMod.val_one,pow_one]
  · have inv : z^(-1:S).val = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      change z^(-1:S).val * z = _
      rw [←pow_succ,show (-1:S).val+1=7 by decide,hz.pow_eq_one]
    rw [inv]

section
include h

theorem monomial (i : S) (a : R) : φ (W i a) = a * φ ξ := by
  have x : z ≠ 0 := hz.ne_zero (by decide)
  have y : ξ ≠ 0 := hξ.ne_zero (by decide)
  rw [W,h.2 _ _ (pow_ne_zero _ x) (pow_ne_zero _ y),pw h x,pw h y,kills h,
    mul_zero,zero_add,ZMod.natCast_zmod_val]

theorem symmetric (i : S) (a : R) : real φ (-i) (-a) = real φ i a := by
  rw [real,real,W_inv]
  by_cases eq : W i a = 1
  · have e : a * φ ξ = 0 := by rw [←monomial h,eq,one h]
    rw [eq,inv_one,neg_mul,e,neg_zero]
  have u := nz i a
  have t : 1-(W i a)⁻¹ = -(1-W i a)/W i a := by field_simp; ring
  rw [t,div h (neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm eq))) u,neg h,monomial h]
  have : (2:R) ≠ 0 := by decide
  field_simp
  ring

end

#print axioms W_action
#print axioms monomial
#print axioms symmetric
end
end Proofs.Beal.VariableR301UnitReal
