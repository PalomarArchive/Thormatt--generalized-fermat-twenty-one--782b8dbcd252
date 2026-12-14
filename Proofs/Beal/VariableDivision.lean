module

public import Proofs.Beal.VariablePadding
public import Proofs.Beal.VariableWeighted
public import Proofs.Beal.VariableCuspPrincipal
import Mathlib.Tactic

/-! # Corrected division of point classes on the translated disk

The weighted moment identities give a class with zero mark. Adding
opposite pairs and moving one side yields the exact principal divisor.
Consequently the desired quotient is a q^m-th power. Its root differs
from the weighted product by explicit ratios of points with equal residues.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open VariableCover (Cover)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {R K k : Type*} [CommRing R] [IsDomain R] [CharZero R]
variable [Field K] [Field k] [CharZero k] {π : R →+* K} {ι : R →+* k}
variable {q g m : ℕ} [Fact q.Prime] [CharP K q] [IsAdicComplete (Ideal.span {(q:R)}) R]
variable {x d t t₀ r : R} {S : R → R} [IsDedekindDomain (Cover q (ι d))]

/-- A vanishing mark at precision m yields division by q^m with an
explicit root supported on pairs of congruent parameters. -/
theorem corrected (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hι : Function.Injective ι) (hs : ∀ t, (S t)^2 = (radicand q x d).eval t)
    (hr : ∀ t, (q:R) ∣ S t - 1) (hm : 1 ≤ m)
    {s : Multiset R} (p : Marked π q (radicand q x d) (factors s) s.card m 0) :
    ∃ a : Fin g → R, (∀ i, π (a i) = π (centers g i)) ∧
      (s.map (pointClass hι hs)).prod =
        (∏ i, (pointClass hι hs (centers g i) / pointClass hι hs (a i)))^(q^m:ℕ) := by
  have : Fact (Odd q) := ⟨g,hg.symm⟩
  obtain ⟨a,P,Q,ha,sh,e⟩ := center_limit hg hgpos surj ker (radicand_unit ker hd)
    (radicand_fits q x d) hm p
  have h := principal_of_exact hι hs hr sh e
  rw [padded_prod _ (pointClass_neg hι hs hr)] at h
  exact ⟨a,ha,by rw [Finset.prod_div_distrib]; exact div_eq_one.mp h⟩

variable {I : Type*} [Fintype I]

/-- Division with the correction parameters left visible. Each parameter
aᵢ reduces to the ordinary integer i+1. -/
theorem corrected_division (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hι : Function.Injective ι) (hs : ∀ t, (S t)^2 = (radicand q x d).eval t)
    (hr : ∀ t, (q:R) ∣ S t - 1) (v : I → R) (w : I → ℤ)
    (hm : 1 ≤ m) (diff : t-t₀ = (q:R)^m*r)
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (v i)) j = π r * π t₀^(2*j)) :
    ∃ a : Fin g → R, (∀ i, π (a i) = π (centers g i)) ∧
      pointClass hι hs t / pointClass hι hs t₀ =
        ((∏ i, pointClass hι hs (v i)^w i) *
          ∏ i, (pointClass hι hs (centers g i) / pointClass hι hs (a i)))^(q^m:ℕ) := by
  have : Fact (Odd q) := ⟨g,hg.symm⟩
  obtain ⟨s,p,h⟩ := vanishing_multiset hg hgpos surj ker hd (pointClass_zero hι hs)
    (pointClass_neg hι hs hr) v w hm diff mom
  obtain ⟨a,ha,e⟩ := corrected hg hgpos surj ker hd hι hs hr hm p
  refine ⟨a,ha,?_⟩
  rw [mul_pow,mul_comm]
  exact div_eq_iff_eq_mul.mp (h.symm.trans e)

/-- Every multiplicative character that identifies point classes with equal
parameter residues evaluates on the same root by the given signed weights. -/
theorem local_division (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hι : Function.Injective ι) (hs : ∀ t, (S t)^2 = (radicand q x d).eval t)
    (hr : ∀ t, (q:R) ∣ S t - 1) (v : I → R) (w : I → ℤ)
    (hm : 1 ≤ m) (diff : t-t₀ = (q:R)^m*r)
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (v i)) j = π r * π t₀^(2*j)) :
    ∃ U : ClassGroup (Cover q (ι d)), pointClass hι hs t / pointClass hι hs t₀ = U^(q^m:ℕ) ∧
      ∀ {G : Type*} [CommGroup G] (χ : ClassGroup (Cover q (ι d)) →* G),
        (∀ a b, π a = π b → χ (pointClass hι hs a) = χ (pointClass hι hs b)) →
          χ U = ∏ i, χ (pointClass hι hs (v i))^w i := by
  obtain ⟨a,ha,e⟩ := corrected_division hg hgpos surj ker hd hι hs hr v w hm diff mom
  refine ⟨_,e,?_⟩
  intro G _ χ hχ
  have h (i : Fin g) : χ (pointClass hι hs (a i)) = χ (pointClass hι hs (centers g i)) :=
    hχ _ _ (ha i)
  simp only [map_mul, map_prod, map_zpow, map_div, h, div_self', Finset.prod_const_one, mul_one]

#print axioms corrected
#print axioms corrected_division
#print axioms local_division
end
end Proofs.Beal.VariableCusp
