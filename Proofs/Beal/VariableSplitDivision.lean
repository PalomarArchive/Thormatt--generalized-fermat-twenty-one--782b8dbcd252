module

public import Proofs.Beal.VariablePadding
public import Proofs.Beal.VariableWeighted
public import Proofs.Beal.VariableCuspPrincipal
public import Proofs.Beal.VariableProbe
import Mathlib.Tactic

/-! # Division with freely chosen correction centers

In the split setting the integers 1,…,g may hit a forbidden residue.
Use any centers with distinct squared residues. The character formula
is needed only on the sampled residues and the centers.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDivision
open VariableCusp VariableCover Finset
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R L k : Type*} [CommRing R] [IsDomain R] [CharZero R]
variable [Field L] [Field k] [CharZero k] {π : R →+* L} {ι : R →+* k}
variable {q g m : ℕ} [Fact q.Prime] [CharP L q] [IsAdicComplete (Ideal.span {(q:R)}) R]
variable {x d t t₀ r : R} {S : R → R} [IsDedekindDomain (Cover q (ι d))]
variable {I : Type*} [Fintype I]

/-- The correction contributes only ratios at parameters with equal
residues, with a separate choice of centers b. -/
theorem corrected_division (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ y, π y = 0 ↔ (q:R) ∣ y) (hd : (q:R) ∣ x^q+d)
    (hι : Function.Injective ι) (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1) (v : I → R) (w : I → ℤ)
    (b : Fin g → R) (hb : Function.Injective (fun i => π (b i)^2))
    (hm : 1 ≤ m) (diff : t-t₀ = (q:R)^m*r)
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (v i)) j = π r * π t₀^(2*j)) :
    ∃ a : Fin g → R, (∀ i, π (a i) = π (b i)) ∧
      pointClass hι hs t / pointClass hι hs t₀ =
        ((∏ i, pointClass hι hs (v i)^w i) *
          ∏ i, (pointClass hι hs (b i) / pointClass hι hs (a i)))^(q^m:ℕ) := by
  have : Fact (Odd q) := ⟨g,hg.symm⟩
  obtain ⟨s,p,h⟩ := vanishing_multiset hg hgpos surj ker hd (pointClass_zero hι hs)
    (pointClass_neg hι hs hr) v w hm diff mom
  obtain ⟨a,P,Q,ha,sh,e⟩ := padded_limit hg hgpos surj ker (CharP.cast_eq_zero L q) b hb
    (radicand_unit ker hd) (radicand_fits q x d) hm p
  have principal := principal_of_exact hι hs hr sh e
  rw [padded_prod _ (pointClass_neg hι hs hr)] at principal
  refine ⟨a,ha,?_⟩
  rw [mul_pow,mul_comm,prod_div_distrib]
  exact div_eq_iff_eq_mul.mp (h.symm.trans (div_eq_one.mp principal))

/-- A digit formula restricted to a safe set of residues suffices.
The endpoints t and t₀ need no safety assumption. -/
theorem division (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ y, π y = 0 ↔ (q:R) ∣ y) (hd : (q:R) ∣ x^q+d)
    (hι : Function.Injective ι) (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1) (v : I → R) (w : I → ℤ)
    (b : Fin g → R) (hb : Function.Injective (fun i => π (b i)^2))
    (hm : 1 ≤ m) (diff : t-t₀ = (q:R)^m*r)
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (v i)) j = π r * π t₀^(2*j))
    (χ : ClassGroup (Cover q (ι d)) →* PowerClasses q k)
    (safe : L → Prop) (value : L → L)
    (sv : ∀ i, safe (π (v i))) (sb : ∀ i, safe (π (b i)))
    (eval : ∀ y : R, safe (π y) → Reads q π ι (χ (pointClass hι hs y)) (value (π y))) :
    ∃ U : ClassGroup (Cover q (ι d)), pointClass hι hs t / pointClass hι hs t₀ = U^(q^m:ℕ) ∧
      Reads q π ι (χ U) (∑ i, w i • value (π (v i))) := by
  obtain ⟨a,ha,e⟩ := corrected_division hg hgpos surj ker hd hι hs hr v w b hb hm diff mom
  refine ⟨_,e,?_⟩
  let f := pointClass hι hs
  have first : Reads q π ι (∏ y, χ (f (v y))^w y) (∑ y, w y • value (π (v y))) :=
    Reads.prod _ (fun y _ => (eval _ (sv y)).zpow _)
  have second : Reads q π ι (∏ y, χ (f (b y)) / χ (f (a y))) 0 := by
    have zero (y : Fin g) : Reads q π ι (χ (f (b y)) / χ (f (a y))) 0 := by
      have h := (eval _ (sb y)).div (eval (a y) (by rw [ha y]; exact sb y))
      rwa [ha y,sub_self] at h
    simpa only [sum_const_zero] using Reads.prod univ (fun y _ => zero y)
  simp only [map_mul,map_prod,map_zpow,_root_.map_div]
  simpa only [add_zero] using first.mul second

#print axioms corrected_division
#print axioms division
end
end Proofs.Beal.VariableSplitDivision
