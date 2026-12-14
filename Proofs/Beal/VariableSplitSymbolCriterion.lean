module

public import Proofs.Beal.VariableSplitSymbolDetect
public import Proofs.Beal.VariableSplitSymbolVector
public import Proofs.Beal.VariableSplitSymbolAway
import Mathlib.Tactic

/-! # A cochain test for the second class at conductor 203

A projected character that is unramified away from 2, 7 and 29
suffices. The arithmetic at 2 and 29 uses only the cyclic difference.
The class is unique even if its orders over 7 are unrestricted.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolCriterion
open NumberField IsDedekindDomain Polynomial VariableR203OrbitUnits VariableR203Kernel
open VariableSplitKummer VariableSplitCentered VariableSplitComplement
open VariableSplitInflation VariableSplitVirtualBase VariableSplitLiftWeights
open VariableSplitSymbolKummer VariableSplitSymbolAction VariableSplitSymbolDetect
open VariableCover VariableExclusion VariableLocalization
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

variable {L M : Type} [Field L] [Field M] [NumberField L] [NumberField M]
  [Algebra E L] [IsSplittingField E L (radical 29 (centered hz hξ : O))]
  [Algebra L M] [IsGalois L M]

def Supported (d : Gal(M/L) → ZMod 29) : Prop :=
  ∀ P : HeightOneSpectrum (𝓞 M), (2:𝓞 M) ∉ P.asIdeal →
    (7:𝓞 M) ∉ P.asIdeal → (29:𝓞 M) ∉ P.asIdeal →
    ∀ g ∈ P.asIdeal.inertia Gal(M/L), d g = 0

variable {τ : Gal(L/E)} (ne : τ ≠ 1) {S J : Gal(L/ℚ)} (hS : Lifts E S)
    (hJ : ∀ x, J (algebraMap E L x) = algebraMap E L (j x))
    {d : Gal(M/L) → ZMod 29} {ξ : M} {x y : Lˣ}

include ne hS in
theorem away (h : Represents ξ d x) (support : Supported d)
    (wt : act S.toRingEquiv (powerClass 29 x) = powerClass 29 x ^ 13)
    (hy : Away y)
    (diff : act τ.toRingEquiv (powerClass 29 x) / powerClass 29 x = powerClass 29 y) :
    Away x := by
  have a : Away (Units.map τ.toRingHom.toMonoidHom x / x) := by
    apply hy.of_powerClass
    rw [_root_.map_div (powerClass 29) _ x]
    exact diff
  have hd (p : ℕ) (hp : p=2 ∨ p=29) (v : HeightOneSpectrum (𝓞 L))
      (hv : (p:𝓞 L) ∈ v.asIdeal) :
      (29:ℤ) ∣ WithZero.log (v.valuation L (τ (x:L)/(x:L))) := by
    have h7 : (7:𝓞 L) ∉ v.asIdeal := by
      let : v.asIdeal.IsPrime := v.isPrime
      have co : IsCoprime (7:𝓞 L) (p:𝓞 L) := by
        rcases hp with rfl | rfl
        · exact ⟨1,-3,by norm_num⟩
        · exact ⟨-4,1,by norm_num⟩
      exact Ideal.IsPrime.notMem_of_isCoprime_of_mem co.symm hv
    have z := a v h7
    rw [Units.val_div_eq_div_val] at z
    exact z
  intro v h7
  by_cases h2 : (2:𝓞 L) ∈ v.asIdeal
  · exact VariableSplitSymbolVector.value ne hS wt (p:=2) (.inl rfl) (hd 2 (.inl rfl)) v h2
  by_cases h29 : (29:𝓞 L) ∈ v.asIdeal
  · exact VariableSplitSymbolVector.value ne hS wt (p:=29) (.inr rfl) (hd 29 (.inr rfl)) v h29
  let : v.asIdeal.IsPrime := v.isPrime
  obtain ⟨⟨P,hP,hOver⟩⟩ := v.asIdeal.nonempty_primesOver (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  rw [Ideal.mem_of_liesOver P v.asIdeal,map_ofNat] at h2 h7 h29
  exact VariableSplitSymbolAway.downstairs h v P (support u h2 h7 h29)

include ne hS hJ in
theorem test (hξ' : IsPrimitiveRoot ξ 29) (h : Represents ξ d x) (support : Supported d)
    {s j' : M ≃+* M}
    (es : ∀ x, s (algebraMap L M x) = algebraMap L M (S.toRingEquiv x))
    (ej : ∀ x, j' (algebraMap L M x) = algebraMap L M (J.toRingEquiv x))
    (sξ : s ξ = ξ^2) (jξ : j' ξ = ξ)
    (wt : ∀ g, 2^2*d (conjugate es g) = 2^19*d g)
    (sg : ∀ g, d (conjugate ej g) = -d g)
    (hy : Away y)
    (eq : act τ.toRingEquiv (powerClass 29 x) / powerClass 29 x = powerClass 29 y)
    {K Ω : Type*} [Field K] [Field Ω]
    (f : L →+* K) (i : K →+* Ω) (r : M →+* Ω)
    (ex : ∀ z, r (algebraMap L M z) = i (f z))
    (g : Gal(M/L)) (fix : g ξ = ξ)
    (lifts : ∀ a b, r a = i b → g a = a) (nz : d g ≠ 0)
    {w : Lˣ} (hw : Away w)
    (nw : act J.toRingEquiv (powerClass 29 w) = (powerClass 29 w)⁻¹)
    (tw : act S.toRingEquiv (powerClass 29 w) = powerClass 29 w ^ 13)
    (same : act τ.toRingEquiv (powerClass 29 w) / powerClass 29 w = powerClass 29 y) :
    powerMap 29 f (powerClass 29 w) ≠ 1 := by
  have tx := twist es hξ' sξ h wt
  have nx := sign ej hξ' jξ h sg
  have hx := away ne hS h support tx hy eq
  rw [VariableSplitNextClass.unique ne hS hJ hw hx nw nx tw tx (same.trans eq.symm)]
  exact local_ne hξ' h f i r ex g fix lifts nz

#print axioms away
#print axioms test
end
end Proofs.Beal.VariableSplitSymbolCriterion
