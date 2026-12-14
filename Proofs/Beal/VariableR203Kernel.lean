module

public import Proofs.Beal.VariableR203Weights
public import Proofs.Beal.VariableR203LocalKernel
public import Proofs.Beal.VariableR203Reduction
public import Proofs.Beal.VariableSplitEigen
import Mathlib.Tactic

/-! # The only possible simultaneous obstruction for the first step at 29

The 41-dimensional local test and the Jacobi generator leave at
most one line. The centered unit identifies it and its character.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Kernel
open NumberField VariableR203OrbitUnits VariableSplitCentered
open VariableCover VariableLocalization VariableDetection
open VariableExclusion (powerClass Admissible)
open VariableR203Invisible (Invisible)
open VariableR203Reduction (LocallyTrivial)
open VariableKernel (classes_exponent)
noncomputable section

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
set_option maxHeartbeats 1500000

theorem hz : IsPrimitiveRoot (generator^29) 7 := generator_primitive.pow (by decide) (by decide)
theorem hξ : IsPrimitiveRoot (generator^7) 29 := generator_primitive.pow (by decide) (by decide)

def t : U := centered hz hξ
def line : PowerClasses 29 E := powerClass 29 (asUnit E t)

theorem nontrivial : line ≠ 1 := by
  intro e
  exact nonpower hz hξ ((trivial_iff 29 (asUnit E t)).mp e)

theorem action (σ : E ≃+* E) (r : Fin 6) (b : Fin 28)
    (hr : σ (generator^29) = (generator^29)^(r.val+1))
    (hb : σ (generator^7) = (generator^7)^(b.val+1)) :
    powerMap 29 σ.toRingHom line = line ^ (VariableSplitEigen.eigen r b) := by
  change powerClass 29 (Units.map σ.toMonoidHom (asUnit E t)) = powerClass 29 (asUnit E t) ^ _
  rw [←map_pow,VariableR203Principal.eq_class,Units.val_pow_eq_pow_val]
  exact VariableSplitEigen.action hz hξ σ.toRatAlgEquiv r b hr hb

theorem weight {σ : E ≃+* E} (hs : σ generator = generator^176) :
    powerMap 29 σ.toRingHom line = line ^ 26 := by
  apply action σ 0 1
  · rw [map_pow,hs,←pow_mul,←pow_mul]
    exact pow_eq_pow_of_modEq (by decide) generator_primitive.pow_eq_one
  · rw [map_pow,hs,←pow_mul,←pow_mul]
    exact pow_eq_pow_of_modEq (by decide) generator_primitive.pow_eq_one

variable {j : E ≃+* E} (hj : j generator = generator^146)

include hj in
theorem inverted : powerMap 29 j.toRingHom line = line⁻¹ := by
  have h : powerMap 29 j.toRingHom line = line ^ 28 := by
    apply action j 5 0
    · rw [map_pow,hj,←pow_mul,←pow_mul]
      exact pow_eq_pow_of_modEq (by decide) generator_primitive.pow_eq_one
    · rw [map_pow,hj,←pow_mul,←pow_mul]
      exact pow_eq_pow_of_modEq (by decide) generator_primitive.pow_eq_one
  rw [h,eq_inv_iff_mul_eq_one,←pow_succ]
  exact classes_exponent line

include hj in
theorem relative_line : relativeClass 29 j t = line^2 := by
  change powerClass 29 (asUnit E t / Units.map j.toMonoidHom (asUnit E t)) = _
  rw [_root_.map_div (powerClass 29) (asUnit E t) (Units.map j.toMonoidHom (asUnit E t))]
  change line / powerMap 29 j.toRingHom line = _
  rw [inverted hj,div_inv_eq_mul,sq]

theorem flat (j : E ≃+* E) : VariableR203LocalMap.Flat (VariableR203LocalKernel.rel j t : O) := by
  have ht : (29:O) ∣ (t:O)-1 := by
    have h : Associated ((hξ.toInteger-1)^28) (29:O) := by
      simpa only [Nat.cast_ofNat] using
        IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 29 hξ
    exact h.symm.dvd.trans ((pow_dvd_pow _ (by decide : 28 ≤ 30)).trans (congruent_one hz hξ))
  let v := VariableR203LocalKernel.act j t
  have hv : (29:O) ∣ (v:O)-1 := by
    have m := map_dvd (RingOfIntegers.mapRingEquiv j) ht
    rw [map_sub,map_one,map_ofNat] at m
    exact m
  apply VariableR203Invisible.flat_of_congruence (t:=1)
  rw [one_pow]
  apply v.isUnit.dvd_mul_left.mp
  rw [mul_sub,mul_one]
  change (29:O) ∣ (v:O)*↑(t/v)-(v:O)
  rw [←Units.val_mul,mul_div_cancel]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub ht hv

private theorem transfer {g a : PowerClasses 29 E} {m n : ℕ}
    (hm : m < 29) (h : line^2 = g^m) (ha : a = g^n) :
    ∃ k : ℕ, k < 29 ∧ a = line^k := by
  have ne : m ≠ 0 := by
    intro z
    rw [z,pow_zero] at h
    apply nontrivial
    have hh := classes_exponent line
    change line^(2*14+1) = 1 at hh
    rw [pow_succ,pow_mul,h,one_pow,one_mul] at hh
    exact hh
  obtain ⟨r,hr⟩ := VariableR203Invisible.invert hm ne
  refine ⟨(2*r*n)%29,Nat.mod_lt _ (by decide),?_⟩
  rw [←pow_eq_pow_mod (2*r*n) (classes_exponent line),pow_mul,pow_mul,h,←pow_mul g m r,
    pow_eq_pow_of_modEq hr (classes_exponent g),pow_one,ha]

include hj in
theorem kernel {x : Eˣ} (good : Admissible 29 j x) (h : Invisible (powerClass 29 x)) :
    ∃ k : ℕ, k < 29 ∧ powerClass 29 x = line^k := by
  obtain ⟨g,hg⟩ := VariableR203LocalKernel.line j hj
  obtain ⟨m,hm,he⟩ := hg t (flat j)
  rw [relative_line hj] at he
  obtain ⟨v,hv,hf⟩ := VariableR203Weights.unit good h
  obtain ⟨n,_,hn⟩ := hg v hf
  exact transfer hm he (hv.trans hn)

include hj in
theorem obstruction {x : Eˣ} (good : Admissible 29 j x)
    (h : LocallyTrivial (powerClass 29 x)) :
    ∃ k : ℕ, k < 29 ∧ powerClass 29 x = line^k :=
  kernel hj good (VariableR203Reduction.invisible h)

#print axioms nontrivial
#print axioms action
#print axioms weight
#print axioms inverted
#print axioms relative_line
#print axioms flat
#print axioms kernel
#print axioms obstruction
end
end Proofs.Beal.VariableR203Kernel
