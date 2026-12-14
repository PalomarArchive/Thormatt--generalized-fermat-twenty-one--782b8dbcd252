module

public import Proofs.Beal.VariableSplitUnitProject
import Mathlib.Tactic

/-! # The two actual field entries of the exterior target -/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitWord
open VariableR203OrbitUnits VariableR203Kernel VariableSplitUnitAction
open VariableSplitUnitAnchor VariableSplitSymbolCoordinate VariableSplitUnitReal
open VariableSplitUnitProject VariableSplitUnitTarget VariableSplitGlobalUnit
open VariableSplitInvisible (weight)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

abbrev T := algebraMap O E (t:O)

def param (a : Fin 28) : Rˣ :=
  Units.mk0 ((a.val+1:ℕ):R)
    ((show ∀ i : Fin 28, ((i.val+1:ℕ):R) ≠ 0 by decide) a)

theorem bij : Function.Bijective param := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro a b e
    have q : ((a.val+1:ℕ):R) = ((b.val+1:ℕ):R) := congrArg Units.val e
    apply Fin.ext
    have eq := congrArg ZMod.val q
    rw [ZMod.val_natCast_of_lt (by omega : a.val+1 < 29),
      ZMod.val_natCast_of_lt (by omega : b.val+1 < 29)] at eq
    omega
  · rw [Fintype.card_fin,ZMod.card_units_eq_totient]
    decide

variable {φ : E → R} (h : Functional φ)

include h in
theorem prod {I : Type*} [Fintype I] (f : I → E) (nf : ∀ i, f i ≠ 0) :
    φ (∏ i, f i) = ∑ i, φ (f i) := by
  classical
  suffices aux : ∀ s : Finset I, φ (∏ i ∈ s, f i) = ∑ i ∈ s, φ (f i) from aux _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [one h]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,h.2 _ _ (nf i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => nf j),ih]

include h in
theorem original : φ T = φ (word z ξ) := by
  let c := VariableSplitCentered.correction_unit hz hξ
  let v := VariableSplitCentered.correction hz.toInteger hξ.toInteger
  have nv : algebraMap O E v ≠ 0 :=
    (c.map (algebraMap O E)).ne_zero
  have nt : T ≠ 0 :=
    (t.isUnit.map (algebraMap O E)).ne_zero
  have e : word z ξ = T * (algebraMap O E v)^29 := by
    have a := congrArg (algebraMap O E) (VariableSplitCentered.word_eq hz hξ)
    rw [map_word,map_mul,map_pow] at a
    exact a
  rw [e,h.2 _ _ nt (pow_ne_zero _ nv),pw h nv]
  simp only [ZMod.natCast_self,zero_mul,add_zero]

def total (F : Plane) : R :=
  ∑ a : Rˣ, (a:R)^9 * (odd F 1 a + odd F 2 a - odd F 3 a)

def side (F : Plane) : R := -6*even F 1 0 + 2*even F 2 0 + 4*even F 3 0

def χ (i : ℕ) : R := if i=1 ∨ i=2 ∨ i=4 then 1 else -1

theorem weights (i : Fin 6) (a : Fin 28) :
    (weight (i.val+1) (a.val+1) : R) = χ (i.val+1) * (param a:R)^9 := by
  simp only [VariableSplitInvisible.weight,χ,param,Units.val_mk0,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow]
  split_ifs <;> simp only [Nat.cast_one,show ((28:ℕ):R) = -1 by decide]

theorem six (f : S → R) (v : R) :
    ∑ i : Fin 6, χ (i.val+1) * (f ((i.val+1:ℕ):S) + v) =
      2*((f 1-f (-1))/2 + (f 2-f (-2))/2 - (f 3-f (-3))/2) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change 1*(f 1+v)+(1*(f 2+v)+(-1*(f 3+v)+(1*(f 4+v)+(-1*(f 5+v)+(-1*(f 6+v)+0))))) = _
  rw [show (4:S) = -3 by decide,show (5:S) = -2 by decide,show (6:S) = -1 by decide]
  have : (2:R) ≠ 0 := by decide
  field_simp
  ring

include h in
theorem left : φ T = 2 * total (real φ) := by
  have nd (i : Fin 6) (a : Fin 28) :
      1-z^(i.val+1)*ξ^(a.val+1) ≠ 0 :=
    minus_ne _ _ ((show ∀ i : Fin 6, ¬7 ∣ i.val+1 by decide) i)
  rw [original h,word,prod h _ (fun i =>
    Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (nd i a))]
  simp only [prod h _ (fun a => pow_ne_zero _ (nd _ a))]
  rw [Finset.sum_comm,total,Finset.mul_sum]
  refine Fintype.sum_bijective param bij _ _ fun a => ?_
  calc
    _ = (param a:R)^9 * ∑ i : Fin 6, χ (i.val+1) *
        (real φ ((i.val+1:ℕ):S) (param a) + (param a:R)*φ ξ/2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pw h (nd i a),weights,real,sub_add_cancel]
      change _ = _ * (_ * φ (1-W ((i.val+1:ℕ):S) ((a.val+1:ℕ):R)))
      rw [W_nat]
      ring
    _ = _ := by
      rw [six (fun i => real φ i (param a:R))]
      unfold odd
      ring

include h in
theorem at_zero (i : ℕ) : even (real φ) i 0 = φ (1-z^i) := by
  have a := symmetric h (i:S) 0
  rw [neg_zero] at a
  rw [even,a,←two_mul,mul_div_cancel_left₀ _ (by decide : (2:R) ≠ 0)]
  have e : W i 0 = z^i := by simpa using W_nat i 0
  rw [real,e,zero_mul,zero_div,sub_zero]

include h in
theorem right : φ (D4:E) = side (real φ) := by
  have n (i : ℕ) (hi : ¬7 ∣ i) : 1-z^i ≠ 0 := sub_ne_zero.mpr (z_ne hi).symm
  have n1 := n 1 (by decide)
  rw [pow_one] at n1
  have n2 := n 2 (by decide)
  have n4 := n 4 (by decide)
  have last : even (real φ) 3 0 = even (real φ) ((4:ℕ):S) 0 := by
    rw [show ((4:ℕ):S) = -3 by decide,even,even,neg_neg,add_comm]
  rw [D4_value,VariableSplitUnitReal.div h
    (mul_ne_zero (pow_ne_zero 4 n4) (pow_ne_zero 2 n2)) (pow_ne_zero 6 n1),
    h.2 _ _ (pow_ne_zero 4 n4) (pow_ne_zero 2 n2),pw h n4,pw h n2,pw h n1,side,last,
    at_zero h 4,← Nat.cast_one (R:=S),at_zero h 1,
    show (2:S)=((2:ℕ):S) by rfl,at_zero h 2]
  rw [pow_one]
  push_cast
  ring

#print axioms original
#print axioms left
#print axioms right
end
end Proofs.Beal.VariableSplitUnitWord
