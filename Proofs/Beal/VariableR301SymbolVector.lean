module

public import Proofs.Beal.VariableR301SymbolInertia
public import Proofs.Beal.VariableR301SymbolBase
import Mathlib.Tactic

/-! # Removing the orders at the primes over 2 and 43

A first cyclic difference with orders divisible by 43 makes the
valuation vector of the original class constant along each relative
Galois orbit modulo 43. The cube of the lift permutes each such orbit.
Its action on the class is raising to the cube of either second weight, forcing vanishing.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301SymbolVector

open IsDedekindDomain NumberField Polynomial VariableOrbitUnits
open VariableR301GlobalField
open VariableR301LiftAction (poly)
open VariableR301LiftWeights (weight)
open VariableSplitSection (Extends)
open VariableR301SymbolBase
open VariableSplitSymbolInertia (pullback motion)
open VariableR301SymbolInertia VariableOrbitSymbolAction
open VariableExclusion (powerClass)
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
variable {m : ℕ} (hm : VariableR301Centered.Good m)

variable {L : Type} [Field L] [NumberField L] [Algebra E L]
variable {τ : Gal(L/E)} (ne : τ ≠ 1)
variable {S : Gal(L/ℚ)} (hS : Extends tameGal S)

include hS in
theorem extend_cube (x : O) :
    RingOfIntegers.mapRingEquiv (S^3).toRingEquiv (algebraMap O (𝓞 L) x) =
      algebraMap O (𝓞 L) ((tameGal ^ 3) • x) := by
  apply RingOfIntegers.ext
  change (S^3) (algebraMap E L (x:E)) = algebraMap E L ((tameGal^3) (x:E))
  rw [cube,pow_succ',sq,AlgEquiv.mul_apply,AlgEquiv.mul_apply,hS _,hS _,hS _]

include hS in
theorem compare_under {p : ℕ} (hp : p=2 ∨ p=43)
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

variable [IsSplittingField E L (poly m)]
include hm

omit [NumberField L] in
theorem generates {τ : Gal(L/E)} (ne : τ ≠ 1) : ∀ g, g ∈ Subgroup.zpowers τ := by
  have : Fact (Nat.card Gal(L/E)).Prime := ⟨by
    rw [←show 43 = Nat.card Gal(L/E) from (VariableR301LiftAction.card hm L).symm]
    decide⟩
  have ht := (Subgroup.zpowers τ).eq_bot_or_eq_top_of_prime_card
  have top : Subgroup.zpowers τ = ⊤ := ht.resolve_left fun e =>
    ne (Subgroup.mem_bot.mp (e ▸ Subgroup.mem_zpowers τ))
  exact fun g => top.symm ▸ Subgroup.mem_top g


variable {w : Lˣ} (wt : act 43 S.toRingEquiv (powerClass 43 w) = powerClass 43 w ^ weight m)

include ne hS in
theorem vector {p : ℕ} (hp : p=2 ∨ p=43)
    (hd : ∀ v : HeightOneSpectrum (𝓞 L), (p:𝓞 L) ∈ v.asIdeal →
      (43:ℤ) ∣ WithZero.log (v.valuation L (τ (w:L)/(w:L))))
    (v : HeightOneSpectrum (𝓞 L)) (hv : (p:𝓞 L) ∈ v.asIdeal) :
    (43:ℤ) ∣ WithZero.log (v.valuation L ((S^3) (w:L))) -
      WithZero.log (v.valuation L (w:L)) := by
  have := VariableR301LiftAction.extension hm L |>.1
  have : IsGaloisGroup Gal(L/E) O (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ E L
  obtain ⟨u,hu,he⟩ := compare_under hS hp v hv
  obtain ⟨ρ,hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq O (𝓞 L) Gal(L/E)
    u.asIdeal v.asIdeal hu
  obtain ⟨n,rfl : τ^n=ρ⟩ := mem_powers_iff_mem_zpowers.mpr (generates hm ne ρ)
  rw [he,← motion (τ^n) v u hρ.symm]
  exact iterate τ hd v hv n

include ne hS wt in
theorem value {p : ℕ} (hp : p=2 ∨ p=43)
    (hd : ∀ v : HeightOneSpectrum (𝓞 L), (p:𝓞 L) ∈ v.asIdeal →
      (43:ℤ) ∣ WithZero.log (v.valuation L (τ (w:L)/(w:L))))
    (v : HeightOneSpectrum (𝓞 L)) (hv : (p:𝓞 L) ∈ v.asIdeal) :
    (43:ℤ) ∣ WithZero.log (v.valuation L (w:L)) := by
  have ha := vector hm ne hS hp hd v hv
  have hb := eigen_order (S^3) (raised S wt 3) v
  have h : (43:ℤ) ∣ ((weight m:ℤ)^3-1) * WithZero.log (v.valuation L (w:L)) := by
    convert dvd_sub ha hb using 1
    push_cast
    ring
  have prime : Prime (43:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 43)
  exact (prime.dvd_mul.mp h).resolve_left (by rcases hm with rfl|rfl <;> decide)

#print axioms generates
#print axioms compare_under
#print axioms vector
#print axioms value
end
end Proofs.Beal.VariableR301SymbolVector
