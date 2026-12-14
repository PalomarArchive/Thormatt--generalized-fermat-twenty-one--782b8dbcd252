module

public import Proofs.Beal.VariableR203Kernel
public import Proofs.Beal.VariableSplitComplement
import Mathlib.Tactic

/-! # Root inversion on the degree-29 Kummer extension

The fourteenth power of the exponent-176 automorphism fixes the seventh
roots and inverts the 29th roots of unity. Its lift centralizes the
relative Galois group because the conjugation multiplier is one.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitLiftWeights
open NumberField Polynomial IsCyclotomicExtension.Rat
open VariableR203OrbitUnits VariableR203Kernel VariableSplitComplement
open VariableSplitKummer VariableSplitCentered
noncomputable section
set_option maxRecDepth 8000

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

def jGal : Gal(E/ℚ) := (galEquivZMod 203 E).symm ⟨146,146,by decide,by decide⟩

abbrev j : E ≃+* E := jGal.toRingEquiv
abbrev σ : E ≃+* E := (δ E).toRingEquiv
abbrev h : E ≃+* E := ((δ E)^14).toRingEquiv

theorem hj : j generator = generator^146 := by
  change jGal generator = _
  rw [galEquivZMod_apply_of_pow_eq 203 E _ generator_primitive.pow_eq_one,
    jGal,MulEquiv.apply_symm_apply]
  rfl

theorem hσ : σ generator = generator^176 := delta_pow E generator_primitive.pow_eq_one

theorem h_generator : h generator = generator^57 := by
  change (δ E^14) generator = _
  rw [galEquivZMod_apply_of_pow_eq 203 E _ generator_primitive.pow_eq_one,
    map_pow,δ,MulEquiv.apply_symm_apply]
  exact congrArg (generator^·) (by decide : (step^14).val.val = 57)

theorem involutive : Function.Involutive h := by
  intro x
  change (δ E^14) ((δ E^14) x) = x
  rw [←AlgEquiv.mul_apply,←sq,←pow_mul,show 14*2 = 28 by decide,
    ←delta_order E,pow_orderOf_eq_one,AlgEquiv.one_apply]

theorem commute_σ (x : E) : h (σ x) = σ (h x) := by
  change (δ E^14) (δ E x) = δ E ((δ E^14) x)
  rw [←AlgEquiv.mul_apply,←AlgEquiv.mul_apply,(Commute.self_pow (δ E) 14).eq]

theorem commute_j (x : E) : h (j x) = j (h x) := by
  have := IsCyclotomicExtension.isMulCommutative {203} ℚ E
  change (δ E^14) (jGal x) = jGal ((δ E^14) x)
  rw [←AlgEquiv.mul_apply,←AlgEquiv.mul_apply,mul_comm' (δ E^14) jGal]

theorem fix_seven : h (generator^29) = generator^29 := by
  rw [map_pow,h_generator,←pow_mul]
  exact pow_eq_pow_of_modEq (by decide : 57*29 ≡ 29 [MOD 203]) generator_primitive.pow_eq_one

theorem invert_root : h (generator^7) = (generator^7)^28 := by
  rw [map_pow,h_generator,←pow_mul,←pow_mul]
  exact pow_eq_pow_of_modEq (by decide : 57*7 ≡ 7*28 [MOD 203]) generator_primitive.pow_eq_one

theorem prim (L : Type*) [Field L] [Algebra E L] :
    IsPrimitiveRoot (algebraMap E L (generator^7)) 29 :=
  hξ.map_of_injective (algebraMap E L).injective

variable {L : Type*} [Field L] [NumberField L] [Algebra E L]
variable {S : Gal(L/ℚ)} (hS : Lifts E S)

include hS in
theorem ex (x : E) : (S^14) (algebraMap E L x) = algebraMap E L (h x) := by
  suffices ∀ n : ℕ, (S^n) (algebraMap E L x) = algebraMap E L ((δ E^n) x) from this 14
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,ih,hS _]

include hS in
theorem hi : (S^14) (algebraMap E L (generator^7)) = (algebraMap E L (generator^7))⁻¹ := by
  rw [ex hS,invert_root,map_pow,←mul_eq_one_iff_eq_inv₀ ((prim L).ne_zero (by decide)),←pow_succ]
  exact (prim L).pow_eq_one

variable [IsSplittingField E L (radical 29 (centered hz hξ : O))]

include hS in
theorem hc (g : Gal(L/E)) (x : L) : (S^14) (g x) = g ((S^14) x) :=
  VariableSplitConjugation.invert_twentynine hz hξ L (S^14)
    (by rw [ex hS,fix_seven]) (by rw [ex hS,invert_root,map_pow]) g x

include hS in
theorem involutive_lift : Function.Involutive (S^14 : Gal(L/ℚ)) := by
  intro x
  rw [←AlgEquiv.mul_apply,←sq,←pow_mul,show 14*2 = 28 by decide,
    ←VariableSplitComplement.order hz hξ L hS,pow_orderOf_eq_one,AlgEquiv.one_apply]

#print axioms hj
#print axioms hσ
#print axioms involutive
#print axioms commute_σ
#print axioms commute_j
#print axioms ex
#print axioms prim
#print axioms hi
#print axioms hc
#print axioms involutive_lift
end
end Proofs.Beal.VariableSplitLiftWeights
