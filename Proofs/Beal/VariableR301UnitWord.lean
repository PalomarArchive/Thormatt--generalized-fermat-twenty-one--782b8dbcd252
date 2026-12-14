module

public import Proofs.Beal.VariableR301UnitProject
import Mathlib.Tactic

/-! # The two actual field entries of the exterior target -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitWord
open VariableOrbitUnits (O)
open VariableR301Admissible (z ξ hz hξ)
open VariableR301BranchUnit (D D_eq)
open VariableR301UnitAnchor VariableSplitSymbolCoordinate VariableR301UnitReal
open VariableR301UnitProject VariableR301UnitTarget
open VariableR301Centered (weight coeff t word map_word product carry product_unit)
local notation "E" => VariableOrbitUnits.E 301
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

abbrev T (m : ℕ) := VariableR301LiftAction.value m
variable (m : ℕ)

def param (a : Fin 42) : Rˣ :=
  Units.mk0 ((a.val+1:ℕ):R)
    ((show ∀ i : Fin 42, ((i.val+1:ℕ):R) ≠ 0 by decide) a)

theorem bij : Function.Bijective param := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro a b e
    have q : ((a.val+1:ℕ):R) = ((b.val+1:ℕ):R) := congrArg Units.val e
    apply Fin.ext
    have eq := congrArg ZMod.val q
    rw [ZMod.val_natCast_of_lt (by omega : a.val+1 < 43),
      ZMod.val_natCast_of_lt (by omega : b.val+1 < 43)] at eq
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
theorem original : φ (T m) = φ (word m z ξ) := by
  let c := product_unit (carry m)
  let v := product (carry m) VariableR301Centered.z VariableR301Centered.w
  have nv : algebraMap (O 301) E v ≠ 0 :=
    (c.map (algebraMap (O 301) E)).ne_zero
  have nt : T m ≠ 0 :=
    ((t m).isUnit.map (algebraMap (O 301) E)).ne_zero
  have e : word m z ξ = T m * (algebraMap (O 301) E v)^43 := by
    have a := congrArg (algebraMap (O 301) E) (VariableR301Centered.word_eq m)
    rw [map_word,map_mul,map_pow] at a
    exact a
  rw [e,h.2 _ _ nt (pow_ne_zero _ nv),pw h nv]
  simp only [ZMod.natCast_self,zero_mul,add_zero]

def total (F : Plane) : R :=
  ∑ a : Rˣ, (a:R)^(42-m) * (odd F 1 a + 36*odd F 2 a - 6*odd F 3 a)

def side (F : Plane) : R := even F 1 0 + 36*even F 2 0 + 6*even F 3 0

def χ (i : ℕ) : R := coeff i

theorem weights (i : Fin 6) (a : Fin 42) :
    (weight m (i.val+1) (a.val+1) : R) = χ (i.val+1) * (param a:R)^(42-m) := by
  simp only [weight,χ,param,Units.val_mk0,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow]

theorem six (f : S → R) (v : R) :
    ∑ i : Fin 6, χ (i.val+1) * (f ((i.val+1:ℕ):S) + v) =
      2*((f 1-f (-1))/2 + 36*((f 2-f (-2))/2) - 6*((f 3-f (-3))/2)) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change 1*(f 1+v)+(36*(f 2+v)+(37*(f 3+v)+(6*(f 4+v)+(7*(f 5+v)+(42*(f 6+v)+0))))) = _
  rw [show (4:S) = -3 by decide,show (5:S) = -2 by decide,show (6:S) = -1 by decide]
  have : (2:R) ≠ 0 := by decide
  rw [show (37:R) = -6 by decide,show (7:R) = -36 by decide,show (42:R) = -1 by decide]
  field_simp
  ring

include h in
theorem left : φ (T m) = 2 * total m (real φ) := by
  have nd (i : Fin 6) (a : Fin 42) :
      1-z^(i.val+1)*ξ^(a.val+1) ≠ 0 :=
    minus_ne _ _ ((show ∀ i : Fin 6, ¬7 ∣ i.val+1 by decide) i)
  rw [original m h,word,product,prod h _ (fun i =>
    Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (nd i a))]
  simp only [prod h _ (fun a => pow_ne_zero _ (nd _ a))]
  rw [Finset.sum_comm,total,Finset.mul_sum]
  refine Fintype.sum_bijective param bij _ _ fun a => ?_
  calc
    _ = (param a:R)^(42-m) * ∑ i : Fin 6, χ (i.val+1) *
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
theorem right : φ (D:E) = side (real φ) := by
  have n (i : ℕ) (hi : ¬7 ∣ i) : 1-z^i ≠ 0 := sub_ne_zero.mpr (z_ne hi).symm
  have n1 := n 1 (by decide)
  rw [pow_one] at n1
  have n2 := n 2 (by decide)
  have n4 := n 4 (by decide)
  have last : even (real φ) 3 0 = even (real φ) ((4:ℕ):S) 0 := by
    rw [show ((4:ℕ):S) = -3 by decide,even,even,neg_neg,add_comm]
  rw [D_eq,h.2 _ _ (mul_ne_zero n1 (pow_ne_zero 36 n2)) (pow_ne_zero 6 n4),
    h.2 _ _ n1 (pow_ne_zero 36 n2),pw h n4,pw h n2,side,last,
    at_zero h 4,← Nat.cast_one (R:=S),at_zero h 1,
    show (2:S)=((2:ℕ):S) by rfl,at_zero h 2]
  rw [pow_one]
  push_cast
  ring

#print axioms original
#print axioms left
#print axioms right
end
end Proofs.Beal.VariableR301UnitWord
