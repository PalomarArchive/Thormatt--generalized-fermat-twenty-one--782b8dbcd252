module

public import Proofs.Beal.VariableDisk
public import Proofs.Beal.VariableDivision
public import Proofs.Beal.VariableUnramified
import Mathlib.Tactic

/-! # Local obstruction for a divided difference

The class of a divided difference has an additive digit computed from
weighted sample points. The auxiliary points introduced in the lift
cancel from this digit. A single residue-field test certifies that the
character is nontrivial for every nonzero prime-field rescaling.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ}
open VariableCover VariableCharacter
variable {W L : Type*} [CommRing W] [Field L] {ρ : W →+* L} {x d : R}
open VariableSamples Finset

namespace Disk
variable (D : Disk q π ρ x d)

/-- Transport the real tangent coordinates to the anti-invariant line. -/
def transport (v : ℕ → K) (j : ℕ) : L := (ρ D.γ)^(2*j+1) * D.incl (v j)

def Test (v : ℕ → K) : Prop := VariableCharacter.resultant q (shift q (ρ D.E))
  (D.transport v 0) (∑ j ∈ Finset.range (q/2), D.transport v j) ≠ 0

theorem transport_neg (v : ℕ → K) (j : ℕ) :
    D.j (D.transport v j) = - D.transport v j := by
  have o : Odd (2*j+1) := ⟨j,rfl⟩
  rw [transport,map_mul,map_pow,D.neg,D.fixed,o.neg_pow,neg_mul]

theorem sample_parameter (a : Negative D.j) : ∃ t, D.normalized t=a.val := by
  have e : D.j (a.val / ρ D.γ) = a.val / ρ D.γ := by
    rw [map_div₀,a.property,D.neg,neg_div_neg_eq]
  obtain ⟨y,hy⟩ := D.range _ e
  obtain ⟨t,ht⟩ := D.onto y
  exact ⟨t,by rw [normalized,ht,hy,mul_div_cancel₀ _ D.nonzero]⟩

theorem coordinate_scale (hg : 2*g+1=q) (t : R) (j : ℕ) (hj : j < g) :
    moment q j (D.normalized t) =
      (ρ D.γ)^(2*j+1) * D.incl (coordinate q g (π x) (π t) j) := by
  have hx : D.incl (-π x)=(ρ D.γ)^2 := by
    rw [map_neg,←D.compat,D.origin,map_neg,neg_neg,map_pow]
  rw [moment,coordinate,normalized,map_div₀,map_natCast,map_sub,map_pow,map_mul,map_pow,
    hx,map_pow,mul_pow,mul_pow,mul_div_assoc',mul_sub,←mul_assoc,←pow_mul,←pow_add,
    show 2*j+1+2*(g-j)=q by omega]

theorem transport_sum {I : Type*} [Fintype I] (hg : 2*g+1=q) (v : I → R) (w : I → ℤ)
    (j : ℕ) (hj : j < g) :
    combine univ w (fun i => D.normalized (v i)) (moment q j) =
      (ρ D.γ)^(2*j+1) * D.incl (∑ i, w i • coordinate q g (π x) (π (v i)) j) := by
  rw [combine,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [D.coordinate_scale hg _ j hj,zsmul_eq_mul,map_mul,map_intCast]
  ring

variable [Fact q.Prime] [CharP L q] [Finite L]

theorem samples [Fintype (Negative D.j)] (hg : 2*g+1=q) (v : ℕ → K) :
    ∃ (s : Negative D.j → R) (w : Negative D.j → ℤ),
      ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (s i)) j = v j := by
  choose s hs using D.sample_parameter
  obtain ⟨w,hw⟩ := coordinates Fact.out (show Odd q from ⟨g,hg.symm⟩) D.j
    (v:=D.transport v) (fun j _ => D.transport_neg v j)
  refine ⟨s,w,?_⟩
  intro j hj
  apply D.incl.injective
  apply mul_left_cancel₀ (pow_ne_zero (2*j+1) D.nonzero)
  rw [← D.transport_sum hg s w j hj,show (fun i => D.normalized (s i)) = Subtype.val from funext hs]
  exact hw j (by omega)

omit [Finite L] in
theorem nonzero_digit {I : Type*} [Fintype I] (hg : 2*g+1=q) {v : ℕ → K}
    {a : K} (ha : a^(q-1)=1) (test : D.Test v) (s : I → R) (w : I → ℤ)
    (h : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (s i)) j = a * v j) :
    ∑ i, w i • D.value (s i) ≠ 0 := by
  have hw (j : ℕ) (hj : j < q/2) :
      combine univ w (fun i => D.normalized (s i)) (moment q j) =
        D.incl a * D.transport v j := by
    rw [D.transport_sum hg s w j (by omega),h j (by omega),map_mul,transport]
    ring
  have e : (D.incl a)^(q-1)=1 := by rw [←map_pow,ha,map_one]
  simpa only [combine,value,zsmul_eq_mul] using nonzero_combination univ w
    (fun i => D.normalized (s i)) Fact.out ⟨g,hg.symm⟩ e hw test

variable {k T : Type*} [Field k] [CharZero k] [Field T] [Algebra k T]
    {ι : R →+* k} {i : W →+* T} {S : R → R}
    [IsDomain R] [CharZero R] [IsAdicComplete (Ideal.span {(q:R)}) R] [CharP K q]
    [IsDomain W] [CharZero W] [IsAdicComplete (Ideal.span {(q:W)}) W]
    [Fact (Odd q)] [IsDedekindDomain (Cover q (ι d))]
    [Fact (Irreducible (branchPoly (ι d)))]
    {t t₀ u : R} {v : ℕ → K} {a : K}

/-- Exact division with the signed digit of the resulting class.
The same root works for any test of this normalized tangent. -/
theorem division (hg : 2*g+1=q) (hgpos : 0<g) (hι : Function.Injective ι)
    (square : ∀ b, algebraMap k T (ι b) = i (D.lift b))
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1)
    (hm : 1 ≤ m) (diff : t-t₀=(q:R)^m*u)
    (ha : a^(q-1)=1) (mom : ∀ j < g, π u * π t₀^(2*j) = a * v j) :
    ∃ (U : ClassGroup (Cover q (ι d))) (b : L),
      pointClass hι hs t / pointClass hι hs t₀ = U^(q^m:ℕ) ∧
      Reads q ρ i (signedCharacter q (i D.β) (D.beta_square square) U) b ∧
      (D.Test v → b≠0) := by
  classical
  let : Fintype (Negative D.j) := Fintype.ofFinite _
  obtain ⟨s,w,h⟩ := D.samples hg (fun j => a*v j)
  obtain ⟨z,hz,e⟩ := corrected_division hg hgpos D.onto D.kernel (D.origin_dvd Fact.out)
    hι hs hr s w hm diff (fun j hj => (h j hj).trans (mom j hj).symm)
  refine ⟨_,∑ y, w y • D.value (s y),e,?_,fun test => D.nonzero_digit hg ha test s w h⟩
  let χ := signedCharacter q (i D.β) (D.beta_square square)
  let f := pointClass hι hs
  have first : Reads q ρ i (∏ y, χ (f (s y))^w y) (∑ y, w y • D.value (s y)) :=
    Reads.prod _ (fun y _ => (D.signed_digit hg hι square hs hr (s y)).zpow _)
  have second : Reads q ρ i (∏ y, χ (f (centers g y)) / χ (f (z y))) 0 := by
    have zero (y : Fin g) : Reads q ρ i (χ (f (centers g y)) / χ (f (z y))) 0 := by
      have h' := (D.signed_digit hg hι square hs hr (centers g y)).div
        (D.signed_digit hg hι square hs hr (z y))
      rwa [D.value_congr (hz y),sub_self] at h'
    simpa only [sum_const_zero] using Reads.prod univ (fun y _ => zero y)
  simp only [map_mul,map_prod,map_zpow,_root_.map_div]
  simpa only [add_zero] using first.mul second

#print axioms division
#print axioms samples
#print axioms nonzero_digit
end Disk
end
end Proofs.Beal.VariableCusp
