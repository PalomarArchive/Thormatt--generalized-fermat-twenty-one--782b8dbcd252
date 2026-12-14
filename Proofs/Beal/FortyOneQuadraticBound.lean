module

public import Proofs.Beal.FortyOneRealFactor
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic

/-! # The quadratic subfield of the conductor-41 cyclotomic field

The relative different bounds the absolute discriminant by 41. Minkowski
then represents every class by the unit ideal or a prime ideal above 2 or 3.
Each rational prime has at most two primes above it. This suffices to
exclude seven-torsion without computing a fundamental unit or an ideal basis.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneQuadraticBound

open NumberField NumberField.InfinitePlace FortyOneRealFactor
open scoped nonZeroDivisors
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

private instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private theorem relative_degree (L : IntermediateField ℚ C41)
    (hL : Module.finrank ℚ L = 2) : Module.finrank L C41 = 20 := by
  have h := Module.finrank_mul_finrank ℚ L C41
  rw [hL, IsCyclotomicExtension.Rat.finrank 41 C41, Nat.totient_prime (by decide)] at h
  omega

private theorem involution (s : C41 ≃ₐ[ℚ] C41) (hs : s ^ 2 = 1) (hne : s ≠ 1) :
    ((IsCyclotomicExtension.Rat.galEquivZMod 41 C41 s : (ZMod 41)ˣ) : ZMod 41) = -1 := by
  let f := IsCyclotomicExtension.Rat.galEquivZMod 41 C41
  have sq : (f s : ZMod 41) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hs, map_one, Units.val_one]
  apply (sq_eq_one_iff.mp sq).resolve_left
  intro h
  apply hne
  exact f.injective ((Units.ext h).trans f.map_one.symm)

/-- The unique involution fixes the quadratic subfield since the relative
degree is even. It is complex conjugation. -/
theorem totally_real (L : IntermediateField ℚ C41) (hL : Module.finrank ℚ L = 2) :
    IsTotallyReal L := by
  have : IsGalois ℚ C41 := IsCyclotomicExtension.isGalois {41} ℚ C41
  have d : 2 ∣ Nat.card (C41 ≃ₐ[L] C41) := by
    rw [IsGalois.card_aut_eq_finrank, relative_degree L hL]
    decide
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' 2 d
  have s2 : s ^ 2 = 1 := hs ▸ pow_orderOf_eq_one s
  have s1 : s ≠ 1 := fun h => by rw [h, orderOf_one] at hs; contradiction
  let j := IsCMField.complexConj C41
  have same : s.restrictScalars ℚ = j.restrictScalars ℚ := by
    apply (IsCyclotomicExtension.Rat.galEquivZMod 41 C41).injective
    apply Units.ext
    refine (involution _ ?_ ?_).trans (involution _ ?_ ?_).symm
    · rw [pow_two]
      rw [pow_two] at s2
      exact AlgEquiv.ext (fun x => DFunLike.congr_fun s2 x)
    · exact fun h => s1 (AlgEquiv.ext (fun x => DFunLike.congr_fun h x))
    · rw [pow_two]
      exact AlgEquiv.ext (IsCMField.complexConj_apply_apply C41)
    · exact fun h => IsCMField.complexConj_ne_one C41
        (AlgEquiv.ext (fun x => DFunLike.congr_fun h x))
  apply (isTotallyReal_iff_le_maximalRealSubfield (E := L.toSubfield)).mpr
  intro x hx
  apply (IsCMField.complexConj_eq_self_iff C41 x).mp
  exact (DFunLike.congr_fun same.symm x).trans (s.commutes (⟨x,hx⟩ : L))

theorem discr_le (L : IntermediateField ℚ C41) (hL : Module.finrank ℚ L = 2) :
    (discr L).natAbs ≤ 41 := by
  have hfull : (discr C41).natAbs = 41^39 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 41 C41]
    norm_num
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L) C41 (𝓞 C41)
  rw [relative_degree L hL, hfull] at h
  have hd : (discr L).natAbs^20 ∣ 41^39 := h ▸ dvd_mul_left _ _
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (p := 41) (by decide)).mp
    ((dvd_pow_self (discr L).natAbs (by decide : 20 ≠ 0)).trans hd)
  rw [hk, ← pow_mul] at hd
  have hk' := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 41)).mp hd
  rw [hk]
  exact (Nat.pow_le_pow_right (by decide : 0 < 41) (show k ≤ 1 by omega)).trans_eq (pow_one _)

section Counting
variable {F : Type*} [Field F] [NumberField F]

private theorem over_bound (hF : Module.finrank ℚ F = 2) (p : Ideal ℤ) [p.IsMaximal] :
    (p.primesOver (𝓞 F)).ncard ≤ 2 := by
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 F)
  rw [RingOfIntegers.rank, hF] at hsum
  rw [← hsum]
  change Nat.card (p.primesOver (𝓞 F)) ≤ _
  rw [Nat.card_eq_fintype_card]
  convert Finset.sum_le_sum (s := (Finset.univ : Finset (p.primesOver (𝓞 F))))
    (f := fun _ => 1) (g := fun q => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
    (fun q _ => Nat.mul_pos (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ)) using 1
  simp

private theorem above_of_prime_norm (I : Ideal (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hn : Ideal.absNorm I = p) : I ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) := by
  subst p
  exact ⟨Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp),
    ⟨Ideal.span_singleton_absNorm hp⟩⟩

/-- The same five possible representatives suffice for every real quadratic
field with absolute discriminant at most 41. -/
theorem class_number_le_five [IsTotallyReal F] (hF : Module.finrank ℚ F = 2)
    (disc : (discr F).natAbs ≤ 41) : classNumber F ≤ 5 := by
  let p := Ideal.span {(2 : ℤ)}
  let q := Ideal.span {(3 : ℤ)}
  have : p.IsMaximal := (by norm_num : Prime (2 : ℤ)).isMaximal_span_singleton
  have : q.IsMaximal := (by norm_num : Prime (3 : ℤ)).isMaximal_span_singleton
  let S : Set (Ideal (𝓞 F)) := {⊤} ∪ p.primesOver (𝓞 F) ∪ q.primesOver (𝓞 F)
  have fin : S.Finite := ((Set.finite_singleton _).union
    (IsDedekindDomain.primesOver_finite p _)).union (IsDedekindDomain.primesOver_finite q _)
  have small : S.ncard ≤ 5 := by
    apply (Set.ncard_union_le _ _).trans
    exact Nat.add_le_add ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (Set.ncard_singleton _).le (over_bound hF p))) (over_bound hF q)
  choose I hI hM using
    (fun C : ClassGroup (𝓞 F) => exists_ideal_in_class_of_norm_le C)
  have into : ∀ C ∈ (Set.univ : Set (ClassGroup (𝓞 F))), (I C).val ∈ S := by
    intro C _
    have hb := hM C
    rw [nrComplexPlaces_eq_zero_iff.mpr inferInstance, hF] at hb
    have habs : |(discr F : ℝ)| ≤ (7 : ℝ)^2 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast disc.trans (by decide : 41 ≤ (7 : ℕ)^2)
    have hs := Real.sqrt_le_sqrt habs
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)] at hs
    norm_num at hb
    have ht : Ideal.absNorm (I C).val < 4 := by
      have ht' : (Ideal.absNorm (I C).val : ℝ) < 4 := by linarith
      exact_mod_cast ht'
    have hn : Ideal.absNorm (I C).val ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (I C)
    rcases (show Ideal.absNorm (I C).val = 1 ∨ Ideal.absNorm (I C).val = 2 ∨
        Ideal.absNorm (I C).val = 3 by omega) with h|h|h
    · exact .inl (.inl (Ideal.absNorm_eq_one_iff.mp h))
    · exact .inl (.inr (above_of_prime_norm _ Nat.prime_two h))
    · exact .inr (above_of_prime_norm _ Nat.prime_three h)
  have count := Set.ncard_le_ncard_of_injOn (fun C => (I C).val) into (by
    intro A _ B _ h
    exact (hI A).symm.trans ((congrArg ClassGroup.mk0 (Subtype.ext h)).trans (hI B))) fin
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, classNumber] using count.trans small

end Counting

/-- No quadratic intermediate field contributes a class of order seven. -/
theorem class_bound (L : IntermediateField ℚ C41) (hL : Module.finrank ℚ L = 2) :
    ¬ 7 ∣ classNumber L := by
  have : IsTotallyReal L := totally_real L hL
  have hc := class_number_le_five hL (discr_le L hL)
  exact fun h => (by omega : ¬ 7 ≤ classNumber L) (Nat.le_of_dvd (classNumber_pos L) h)

#print axioms totally_real
#print axioms discr_le
#print axioms class_number_le_five
#print axioms class_bound

end
end Proofs.Beal.FortyOneQuadraticBound
