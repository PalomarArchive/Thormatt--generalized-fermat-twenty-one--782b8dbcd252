module

public import Proofs.Beal.VariableSplitUnramified
public import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic

/-! # Complete splitting at the residue characteristic

At every prime above p the integral generator β reduces to one of the
base-field elements (ζ^i−1)/(ζ−1). A stabilizer must therefore fix its
residue, whereas τβ−β is a unit. The group has prime order, so the
stabilizer is trivial and there are p primes above each base prime.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDecomposition
open NumberField Polynomial VariableSplitKummer VariableSplitUnramified
open scoped Pointwise VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [NumberField E]
variable {ζ : E} {u : 𝓞 E} (h : Data p ζ u)
variable (L : Type*) [Field L] [NumberField L] [Algebra E L]
  [IsSplittingField E L (radical p u)]

include h in
omit [NumberField E] in
theorem decomposition (P : Ideal (𝓞 L)) [hp : P.IsPrime] (hm : (p:𝓞 L) ∈ P) :
    MulAction.stabilizer Gal(L/E) P = ⊥ := by
  have : Fact (Nat.card Gal(L/E)).Prime := ⟨by rw [h.card L]; exact Fact.out⟩
  refine (MulAction.stabilizer Gal(L/E) P).eq_bot_or_eq_top_of_prime_card.resolve_right
    fun top => ?_
  let f := algebraMap (𝓞 E) (𝓞 L)
  have ram : f (h.root.toInteger - 1) ∈ P := by
    have asc := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p h.root
    have dvd := map_dvd f asc.symm.dvd
    rw [map_pow, map_natCast] at dvd
    exact hp.mem_of_pow_mem _ (P.mem_of_dvd dvd hm)
  obtain ⟨τ,β,hu,dvd⟩ := witness h L
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp (P.mem_of_dvd dvd ram)
  have ht : τ ∈ MulAction.stabilizer Gal(L/E) P := top.symm ▸ Subgroup.mem_top _
  have hτ : τ • P = P := ht
  have fix (x : 𝓞 E) : τ • f x = f x :=
    RingOfIntegers.ext (τ.commutes (x:E))
  have hs := Ideal.smul_mem_pointwise_smul τ _ _ hi
  change τ • (β - f _) ∈ τ • P at hs
  rw [hτ,smul_sub,fix] at hs
  have sub := P.sub_mem hs hi
  rw [sub_sub_sub_cancel_right] at sub
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ sub hu)

include h in
theorem split (q : Ideal (𝓞 E)) [q.IsPrime] (hm : (p:𝓞 E) ∈ q) :
    (q.primesOver (𝓞 L)).ncard = p ∧ q.ramificationIdxIn (𝓞 L) = 1 ∧
      q.inertiaDegIn (𝓞 L) = 1 := by
  have := (h.extension L).1
  have : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  obtain ⟨⟨P,hP,hq⟩⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 L)))
  have mem : (p:𝓞 L) ∈ P := by
    rw [hq.over, Ideal.under_def, Ideal.mem_comap, map_natCast] at hm
    exact hm
  have both := Ideal.card_stabilizer_eq (G := Gal(L/E)) q P
  rw [decomposition h L P mem, Subgroup.card_bot] at both
  have card := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q (𝓞 L) Gal(L/E)
  rw [← both, mul_one, h.card L] at card
  exact ⟨card,Nat.eq_one_of_dvd_one ⟨_,both⟩,
    Nat.eq_one_of_dvd_one ⟨_,both.trans (mul_comm _ _)⟩⟩

open VariableSplitCentered
variable {Z ξ : E} (hZ : IsPrimitiveRoot Z 7) (hξ : IsPrimitiveRoot ξ 29)
variable [IsCyclotomicExtension {203} ℚ E]

theorem exceptional_split (F : Type*) [Field F] [NumberField F] [Algebra E F]
    [IsSplittingField E F (radical 29 (centered hZ hξ : 𝓞 E))]
    (q : Ideal (𝓞 E)) [q.IsPrime] (hm : (29:𝓞 E) ∈ q) :
    (q.primesOver (𝓞 F)).ncard = 29 ∧ q.ramificationIdxIn (𝓞 F) = 1 ∧
      q.inertiaDegIn (𝓞 F) = 1 :=
  split (exceptional hZ hξ) F q hm

theorem exceptional_extension (F : Type*) [Field F] [NumberField F] [Algebra E F]
    [IsSplittingField E F (radical 29 (centered hZ hξ : 𝓞 E))] :
    IsGalois E F ∧ IsCyclic Gal(F/E) ∧ Module.finrank E F = 29 ∧
    (∀ P : Ideal (𝓞 F), P.IsPrime → P.ramificationIdx (𝓞 E) = 1) ∧
    ∀ q : Ideal (𝓞 E), q.IsPrime → (29:𝓞 E) ∈ q → (q.primesOver (𝓞 F)).ncard = 29 := by
  obtain ⟨hg,hc,hr⟩ := extension hZ hξ F
  exact ⟨hg,hc,hr,fun P _ => exceptional_unramified hZ hξ F P,
    fun q _ hm => (exceptional_split hZ hξ F q hm).1⟩

theorem canonical :
    let F := (radical 29 (centered hZ hξ : 𝓞 E)).SplittingField
    let _ : NumberField F := NumberField.of_module_finite E F
    IsGalois E F ∧ IsCyclic Gal(F/E) ∧ Module.finrank E F = 29 ∧
    (∀ P : Ideal (𝓞 F), P.IsPrime → P.ramificationIdx (𝓞 E) = 1) ∧
    ∀ q : Ideal (𝓞 E), q.IsPrime → (29:𝓞 E) ∈ q → (q.primesOver (𝓞 F)).ncard = 29 := by
  let F := (radical 29 (centered hZ hξ : 𝓞 E)).SplittingField
  let _ : NumberField F := NumberField.of_module_finite E F
  exact exceptional_extension hZ hξ F

theorem exists_extension (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {203} ℚ K] :
    ∃ u : (𝓞 K)ˣ, (¬∃ w : K, algebraMap (𝓞 K) K (u:𝓞 K) = w^29) ∧
      let F := (radical 29 (u : 𝓞 K)).SplittingField
      let _ : NumberField F := NumberField.of_module_finite K F
      IsGalois K F ∧ IsCyclic Gal(F/K) ∧ Module.finrank K F = 29 ∧
      (∀ P : Ideal (𝓞 F), P.IsPrime → P.ramificationIdx (𝓞 K) = 1) ∧
      ∀ q : Ideal (𝓞 K), q.IsPrime → (29:𝓞 K) ∈ q → (q.primesOver (𝓞 F)).ncard = 29 := by
  have h := IsCyclotomicExtension.zeta_spec 203 ℚ K
  have h₇ : IsPrimitiveRoot ((IsCyclotomicExtension.zeta 203 ℚ K)^29) 7 :=
    h.pow (by decide) rfl
  have h₂₉ : IsPrimitiveRoot ((IsCyclotomicExtension.zeta 203 ℚ K)^7) 29 :=
    h.pow (by decide) rfl
  exact ⟨centered h₇ h₂₉,nonpower h₇ h₂₉,canonical h₇ h₂₉⟩

#print axioms exists_extension
#print axioms canonical
#print axioms decomposition
#print axioms split
#print axioms exceptional_split
#print axioms exceptional_extension
end
end Proofs.Beal.VariableSplitDecomposition
