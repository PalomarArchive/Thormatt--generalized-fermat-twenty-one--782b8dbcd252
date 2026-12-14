module

public import Proofs.Beal.VariableOrbitSymbolDetect
public import Proofs.Beal.VariableR301SymbolVector
public import Proofs.Beal.VariableOrbitSymbolAway
public import Proofs.Beal.VariableOrbitSevenVirtual
import Mathlib.Tactic

/-! # A cochain test for the second class at conductor 301

A projected character that is unramified away from 2, 7 and 43
suffices. The arithmetic at 2 and 43 uses only the cyclic difference.
The class is unique even if its orders over 7 are unrestricted.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301SymbolCriterion
open NumberField IsDedekindDomain Polynomial VariableOrbitUnits
open VariableR301LiftWeights (weight)
open VariableR301LiftAction (poly)
open VariableR301GlobalField (tameGal signGal j tame_ξ)
open VariableR301Admissible (hξ)
open VariableSplitSection (Extends)
open VariableSplitInflation (extUnit)
open VariableOrbitSevenVirtual (Away)
open VariableOrbitSymbolAction
open VariableOrbitSymbolKummer VariableOrbitSymbolAction VariableOrbitSymbolDetect
open VariableCover VariableExclusion VariableLocalization
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "E" => VariableOrbitUnits.E 301
variable {m : ℕ} (hm : VariableR301Centered.Good m)

variable {L M : Type} [Field L] [Field M] [NumberField L] [NumberField M]
  [Algebra E L] [IsSplittingField E L (poly m)]
  [Algebra L M] [IsGalois L M]

def Supported (d : Gal(M/L) → ZMod 43) : Prop :=
  ∀ P : HeightOneSpectrum (𝓞 M), (2:𝓞 M) ∉ P.asIdeal →
    (7:𝓞 M) ∉ P.asIdeal → (43:𝓞 M) ∉ P.asIdeal →
    ∀ g ∈ P.asIdeal.inertia Gal(M/L), d g = 0

variable {τ : Gal(L/E)} (ne : τ ≠ 1) {S J : Gal(L/ℚ)} (hS : Extends tameGal S)
    {d : Gal(M/L) → ZMod 43} {ξ : M} {x y : Lˣ}

include hm ne hS in
theorem away (h : Represents ξ d x) (support : Supported d)
    (wt : act 43 S.toRingEquiv (powerClass 43 x) = powerClass 43 x ^ weight m)
    (hy : Away 7 43 y)
    (diff : act 43 τ.toRingEquiv (powerClass 43 x) / powerClass 43 x = powerClass 43 y) :
    Away 7 43 x := by
  have a : Away 7 43 (Units.map τ.toRingHom.toMonoidHom x / x) := by
    intro v hv
    apply VariableOrbitSevenVirtual.transfer _ v (hy v hv)
    rw [_root_.map_div (powerClass 43) _ x]
    exact diff
  have hd (p : ℕ) (hp : p=2 ∨ p=43) (v : HeightOneSpectrum (𝓞 L))
      (hv : (p:𝓞 L) ∈ v.asIdeal) :
      (43:ℤ) ∣ WithZero.log (v.valuation L (τ (x:L)/(x:L))) := by
    have h7 : (7:𝓞 L) ∉ v.asIdeal := by
      let : v.asIdeal.IsPrime := v.isPrime
      have co : IsCoprime (7:𝓞 L) (p:𝓞 L) := by
        rcases hp with rfl | rfl
        · exact ⟨1,-3,by norm_num⟩
        · exact ⟨-6,1,by norm_num⟩
      exact Ideal.IsPrime.notMem_of_isCoprime_of_mem co.symm hv
    have z := a v h7
    rw [Units.val_div_eq_div_val] at z
    exact z
  intro v h7
  by_cases h2 : (2:𝓞 L) ∈ v.asIdeal
  · exact VariableR301SymbolVector.value hm ne hS wt (p:=2) (.inl rfl) (hd 2 (.inl rfl)) v h2
  by_cases h43 : (43:𝓞 L) ∈ v.asIdeal
  · exact VariableR301SymbolVector.value hm ne hS wt (p:=43) (.inr rfl) (hd 43 (.inr rfl)) v h43
  let : v.asIdeal.IsPrime := v.isPrime
  obtain ⟨⟨P,hP,hOver⟩⟩ := v.asIdeal.nonempty_primesOver (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  rw [Nat.cast_ofNat] at h7
  rw [Ideal.mem_of_liesOver P v.asIdeal,map_ofNat] at h2 h7 h43
  exact VariableOrbitSymbolAway.downstairs h v P (support u h2 h7 h43)

def Unique (S J : Gal(L/ℚ)) (τ : Gal(L/E)) (m : ℕ) : Prop :=
  ∀ {w v : Lˣ}, Away 7 43 w → Away 7 43 v →
    act 43 J.toRingEquiv (powerClass 43 w)=(powerClass 43 w)⁻¹ →
    act 43 J.toRingEquiv (powerClass 43 v)=(powerClass 43 v)⁻¹ →
    act 43 S.toRingEquiv (powerClass 43 w)=powerClass 43 w ^ weight m →
    act 43 S.toRingEquiv (powerClass 43 v)=powerClass 43 v ^ weight m →
    act 43 τ.toRingEquiv (powerClass 43 w)/powerClass 43 w =
      act 43 τ.toRingEquiv (powerClass 43 v)/powerClass 43 v →
    powerClass 43 w=powerClass 43 v

include hm ne hS in
theorem test (uniq : Unique S J τ m) (hξ' : IsPrimitiveRoot ξ 43) (h : Represents ξ d x) (support : Supported d)
    {s j' : M ≃+* M}
    (es : ∀ x, s (algebraMap L M x) = algebraMap L M (S.toRingEquiv x))
    (ej : ∀ x, j' (algebraMap L M x) = algebraMap L M (J.toRingEquiv x))
    (sξ : s ξ = ξ^3) (jξ : j' ξ = ξ)
    (wt : ∀ g, 3^2*d (conjugate es g) = 3^m*d g)
    (sg : ∀ g, d (conjugate ej g) = -d g)
    (hy : Away 7 43 y)
    (eq : act 43 τ.toRingEquiv (powerClass 43 x) / powerClass 43 x = powerClass 43 y)
    {K Ω : Type*} [Field K] [Field Ω]
    (f : L →+* K) (i : K →+* Ω) (r : M →+* Ω)
    (ex : ∀ z, r (algebraMap L M z) = i (f z))
    (g : Gal(M/L)) (fix : g ξ = ξ)
    (lifts : ∀ a b, r a = i b → g a = a) (nz : d g ≠ 0)
    {w : Lˣ} (hw : Away 7 43 w)
    (nw : act 43 J.toRingEquiv (powerClass 43 w) = (powerClass 43 w)⁻¹)
    (tw : act 43 S.toRingEquiv (powerClass 43 w) = powerClass 43 w ^ weight m)
    (same : act 43 τ.toRingEquiv (powerClass 43 w) / powerClass 43 w = powerClass 43 y) :
    powerMap 43 f (powerClass 43 w) ≠ 1 := by
  have he : (3:ZMod 43) * (weight m:ZMod 43) = 3^m := by rcases hm with rfl|rfl <;> decide
  have tx := twist es hξ' sξ h (by decide) (by simpa only [Nat.cast_ofNat] using he :
    ((3:ℕ):ZMod 43) * (weight m:ZMod 43) = 3^m) (by simpa only [Nat.cast_ofNat] using wt)
  have nx := sign ej hξ' jξ h sg
  have hx := away hm ne hS h support tx hy eq
  rw [uniq hw hx nw nx tw tx (same.trans eq.symm)]
  exact local_ne hξ' h f i r ex g fix lifts nz

#print axioms away
#print axioms test
end
end Proofs.Beal.VariableR301SymbolCriterion
