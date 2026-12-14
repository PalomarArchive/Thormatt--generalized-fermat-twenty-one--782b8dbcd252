module

public import Proofs.Beal.VariableSplitSymbolInertia
public import Proofs.Beal.VariableSplitSymbolBase
import Mathlib.Tactic

/-! # Removing the orders at the primes over 2 and 29

A first cyclic difference with orders divisible by 29 makes the
valuation vector of the original class constant along each relative
Galois orbit modulo 29. The cube of the lift permutes each such orbit.
Its action on the class is raising to 13³, forcing vanishing.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolVector

open IsDedekindDomain NumberField Polynomial VariableR203OrbitUnits VariableR203Kernel
open VariableSplitKummer VariableSplitCentered VariableSplitComplement VariableSplitInflation
open VariableSplitSymbolBase VariableSplitSymbolInertia VariableSplitNextClass
open VariableExclusion (powerClass)
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

variable {L : Type} [Field L] [NumberField L] [Algebra E L]
variable {τ : Gal(L/E)} (ne : τ ≠ 1)
variable {S : Gal(L/ℚ)} (hS : Lifts E S)

include hS in
theorem extend_cube (x : O) :
    RingOfIntegers.mapRingEquiv (S^3).toRingEquiv (algebraMap O (𝓞 L) x) =
      algebraMap O (𝓞 L) ((δ E ^ 3) • x) := by
  apply RingOfIntegers.ext
  change (S^3) (algebraMap E L (x:E)) = algebraMap E L ((δ E^3) (x:E))
  rw [cube,pow_succ',sq,AlgEquiv.mul_apply,AlgEquiv.mul_apply,hS _,hS _,hS _]

include hS in
theorem compare_under {p : ℕ} (hp : p=2 ∨ p=29)
    (v : HeightOneSpectrum (𝓞 L)) (hv : (p:𝓞 L) ∈ v.asIdeal) :
    ∃ u : HeightOneSpectrum (𝓞 L), u.asIdeal.under O = v.asIdeal.under O ∧
      ∀ x : L, v.valuation L ((S^3) x) = u.valuation L x := by
  obtain ⟨u,hm,he⟩ := pullback (S^3).toRingEquiv v
  refine ⟨u,?_,he⟩
  let Q := v.asIdeal.under O
  have hQ : (p:O) ∈ Q := by rw [Ideal.mem_under,map_natCast]; exact hv
  ext x
  rw [Ideal.mem_under,hm,extend_cube hS,← Ideal.mem_under]
  rcases hp with rfl|rfl
  · exact frobenius_two Q hQ x
  · exact inertia Q hQ x

variable [IsSplittingField E L (radical 29 (centered hz hξ : O))]
variable {w : Lˣ} (wt : act S.toRingEquiv (powerClass 29 w) = powerClass 29 w ^ 13)

include ne hS in
theorem vector {p : ℕ} (hp : p=2 ∨ p=29)
    (hd : ∀ v : HeightOneSpectrum (𝓞 L), (p:𝓞 L) ∈ v.asIdeal →
      (29:ℤ) ∣ WithZero.log (v.valuation L (τ (w:L)/(w:L))))
    (v : HeightOneSpectrum (𝓞 L)) (hv : (p:𝓞 L) ∈ v.asIdeal) :
    (29:ℤ) ∣ WithZero.log (v.valuation L ((S^3) (w:L))) -
      WithZero.log (v.valuation L (w:L)) := by
  have := (exceptional hz hξ).extension L |>.1
  have : IsGaloisGroup Gal(L/E) O (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ E L
  obtain ⟨u,hu,he⟩ := compare_under hS hp v hv
  obtain ⟨ρ,hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq O (𝓞 L) Gal(L/E)
    u.asIdeal v.asIdeal hu
  obtain ⟨n,rfl : τ^n=ρ⟩ := mem_powers_iff_mem_zpowers.mpr (generates ne ρ)
  rw [he,← motion (τ^n) v u hρ.symm]
  exact iterate τ hd v hv n

include ne hS wt in
theorem value {p : ℕ} (hp : p=2 ∨ p=29)
    (hd : ∀ v : HeightOneSpectrum (𝓞 L), (p:𝓞 L) ∈ v.asIdeal →
      (29:ℤ) ∣ WithZero.log (v.valuation L (τ (w:L)/(w:L))))
    (v : HeightOneSpectrum (𝓞 L)) (hv : (p:𝓞 L) ∈ v.asIdeal) :
    (29:ℤ) ∣ WithZero.log (v.valuation L (w:L)) := by
  have ha := vector ne hS hp hd v hv
  have hb := eigen_order (S^3) (raised S wt 3) v
  have h : (29:ℤ) ∣ 2196 * WithZero.log (v.valuation L (w:L)) := by
    convert dvd_sub ha hb using 1
    norm_num
    ring
  have prime : Prime (29:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 29)
  exact (prime.dvd_mul.mp h).resolve_left (by decide)

#print axioms compare_under
#print axioms vector
#print axioms value
end
end Proofs.Beal.VariableSplitSymbolVector
