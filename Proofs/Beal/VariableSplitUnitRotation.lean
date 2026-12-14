module

public import Proofs.Beal.VariableSplitUnitAction
public import Proofs.Beal.VariableSplitEquivariant
import Mathlib.Tactic

/-! # Fourth-power rotation on the cyclic extension of conductor 203

Use the abelian section above a chosen lift of δ. The fourth-power
rotation belongs to that section and has relative multiplier one.
It therefore commutes with every relative automorphism. The distinguished
primes above 29 are transported by the same rotation.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitRotation
open NumberField Polynomial VariableR203OrbitUnits VariableR203Kernel
open VariableSplitUnitAction VariableSplitComplement VariableSplitSection
open VariableSplitEquivariant VariableSplitKummer VariableSplitCentered
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

variable {L : Type} [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))]

theorem relative {R : Gal(L/ℚ)} (lift : Extends four R) (τ : Gal(L/E)) :
    Function.Commute τ.toRingEquiv R.toRingEquiv := by
  intro x
  have eq := VariableSplitConjugation.commute hz hξ L four 3 0 four_z
    (show four ξ = ξ^((0:Fin 28).val+1) by simpa using four_ξ) R lift τ x
  rw [show VariableSplitEigen.multiplier 3 0 = 1 by decide,pow_one] at eq
  exact eq.symm

theorem system {S : Gal(L/ℚ)} (hS : Lifts E S) :
    ∃ (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)) (W : Prime29 E → Ideal (𝓞 L)),
      u s = S ∧ (∀ d, Extends (b d) (u d)) ∧ Extends four R ∧
      (∀ d, Function.Commute (u d).toRingEquiv R.toRingEquiv) ∧
      (∀ τ : Gal(L/E), Function.Commute τ.toRingEquiv R.toRingEquiv) ∧
      (∀ q, (W q).IsPrime ∧ (W q).LiesOver q.val ∧ S • W q = W q) ∧
      (∀ d q, W (move (b d) q) = u d • W q) ∧
      ∀ q, W (move four q) = R • W q := by
  obtain ⟨ρ,W,_,he,hρ,hw,hm⟩ := VariableSplitEquivariant.system hz hξ L hS
  refine ⟨ρ.comp b,ρ four,W,?_,fun d => (hρ (b d)).1,(hρ four).1,?_,
    relative (hρ four).1,hw,fun d q => hm (b d) q,hm four⟩
  · rw [MonoidHom.comp_apply,b_s,he]
  · intro d x
    have := IsCyclotomicExtension.isMulCommutative {203} ℚ E
    have eq : ρ (b d)*ρ four = ρ four*ρ (b d) := by
      rw [←map_mul,←map_mul,mul_comm' (b d) four]
    exact congrArg (fun g : Gal(L/ℚ) => g x) eq

theorem exists_lifts (L : Type) [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))] :
    ∃ (u : Δ →* Gal(L/ℚ)) (R : Gal(L/ℚ)),
      (∀ d, Extends (b d) (u d)) ∧ Extends four R ∧
      (∀ d, Function.Commute (u d).toRingEquiv R.toRingEquiv) ∧
      ∀ τ : Gal(L/E), Function.Commute τ.toRingEquiv R.toRingEquiv := by
  obtain ⟨_,hS⟩ := lift_exists hz hξ L
  obtain ⟨u,R,_,_,hu,hR,hr,ht,_⟩ := system hS
  exact ⟨u,R,hu,hR,hr,ht⟩

theorem rotate (L : Type) [Field L] [NumberField L] [Algebra E L]
    [IsSplittingField E L (radical 29 (centered hz hξ : O))] :
    ∃ (τ : Gal(L/E)) (a : L), τ ≠ 1 ∧ a ≠ 0 ∧
      a^29 = algebraMap E L (algebraMap O E (VariableR203Kernel.t:O)) ∧
      τ a = algebraMap E L ξ * a := by
  obtain ⟨τ,a,ha,eq⟩ := (exceptional hz hξ).rotation L
  have nz : a ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 29 ≠ 0)] at ha
    exact ((exceptional hz hξ).unit.map ((algebraMap E L).comp
      (algebraMap O E))).ne_zero ha.symm
  refine ⟨τ,a,?_,nz,ha,eq⟩
  intro h
  rw [h,AlgEquiv.one_apply] at eq
  exact (hξ.map_of_injective (algebraMap E L).injective).ne_one (by decide)
    (mul_right_cancel₀ nz (eq.symm.trans (one_mul _).symm))

#print axioms relative
#print axioms system
#print axioms exists_lifts
#print axioms rotate

end
end Proofs.Beal.VariableSplitUnitRotation
