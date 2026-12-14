module

public import Proofs.Beal.VariableSamples
public import Proofs.Beal.VariableSampleMark
public import Proofs.Beal.VariableGaps
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-! # Residue sampling for a disk with rational branch points

Pass to a finite extension of the residue field to solve the first
moment equation. Every sample, even one with zero weight, avoids the
two excluded normalized parameters. A separate set of safe centers
has distinct squared residues as required for the divisor correction.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSamples
open Polynomial Finset VariableCharacter VariableCusp
noncomputable section
set_option maxHeartbeats 900000

universe u
variable {q g : ℕ} {K : Type u} [Field K] {L : Type*} [Field L]

/-- The enlarged residue field solves all first-coordinate equations
for the original residue field. -/
def Solves (q : ℕ) (ι : K →+* L) : Prop :=
  ∀ b : K, ∃ y : L, y-y^q = ι b

/-- One finite extension serves all tangents in K, including 1 for
the choice of correction centers. -/
theorem finite_extension (q : ℕ) [hq : Fact q.Prime] (K : Type u) [Field K]
    [Finite K] [CharP K q] :
    ∃ (L : Type u) (_ : Field L) (_ : Finite L) (_ : CharP L q) (ι : K →+* L),
      Solves q ι := by
  let M := AlgebraicClosure K
  have root (b : K) : ∃ t : M, t-t^q = algebraMap K M b := by
    let P := (X : M[X])^q-X+C (algebraMap K M b)
    have deg : P.natDegree = q := by
      have hd : ((X : M[X])^q-X).natDegree = q := by
        rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
        rw [natDegree_X_pow,natDegree_X]
        exact hq.out.one_lt
      unfold P
      rw [natDegree_add_eq_left_of_natDegree_lt,hd]
      rw [natDegree_C,hd]
      exact hq.out.pos
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P (by
      intro hz
      exact hq.out.ne_zero (deg.symm.trans (natDegree_eq_of_degree_eq_some hz)))
    refine ⟨t,?_⟩
    change P.eval t = 0 at ht
    simp only [P,eval_add,eval_sub,eval_pow,eval_X,eval_C] at ht
    linear_combination -ht
  choose t ht using root
  let A := IntermediateField.adjoin K (Set.range t)
  have finite : Finite A := Module.finite_of_finite K
  let ι := algebraMap K A
  refine ⟨A,inferInstance,finite,charP_of_injective_ringHom ι.injective q,ι,?_⟩
  intro b
  refine ⟨⟨t b,IntermediateField.subset_adjoin K _ (Set.mem_range_self b)⟩,?_⟩
  exact Subtype.ext (ht b)

theorem Solves.one {ι : K →+* L} (h : Solves q ι) : ∃ y : L, y-y^q = 1 := by
  simpa only [map_one] using h 1

/-- Excluded residues in the split character ratio. -/
def Safe (x : L) : Prop := x ≠ 1 ∧ x ≠ -1

/-- Normalized odd moments of an ordinary coordinate target. -/
def transport (γ : L) (v : ℕ → L) (j : ℕ) := γ^(2*j+1)*v j

variable {R : Type*} [CommRing R] {π : R →+* L} {γ : L} {x : R}

theorem coordinate_scale (hg : 2*g+1=q) (origin : π x = -γ^2) (t : R)
    (j : ℕ) (hj : j < g) :
    moment q j (γ * π t) = γ^(2*j+1) * coordinate q g (π x) (π t) j := by
  rw [moment,coordinate,origin,neg_neg,mul_pow,mul_pow,mul_div_assoc',mul_sub,
    ←mul_assoc,←pow_mul,←pow_add,show 2*j+1+2*(g-j)=q by omega]

theorem transport_sum {I : Type*} [Fintype I] (hg : 2*g+1=q) (origin : π x = -γ^2)
    (s : I → R) (w : I → ℤ) (j : ℕ) (hj : j < g) :
    combine univ w (fun i => γ * π (s i)) (moment q j) =
      γ^(2*j+1) * ∑ i, w i • coordinate q g (π x) (π (s i)) j := by
  rw [combine,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coordinate_scale hg origin (s i) j hj,zsmul_eq_mul,mul_left_comm]

variable [hq : Fact q.Prime] [CharP L q]

/-- Every chosen parameter is safe. At ±1 we use a lift of 0 and zero
weight so no point evaluation has to be defined at an excluded sample. -/
theorem samples [Fintype L] (hg : 2*g+1=q) (surj : Function.Surjective π)
    (nz : γ ≠ 0) (origin : π x = -γ^2) (v : ℕ → L)
    (first : ∃ y : L, y-y^q = γ*v 0) :
    ∃ (s : L → R) (w : L → ℤ), (∀ i, Safe (γ*π (s i))) ∧
      ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (s i)) j = v j := by
  classical
  obtain ⟨w,hw,hneg,mom⟩ :=
    (VariableSamples.split_iff hq.out (show Odd q from ⟨g,hg.symm⟩)
      (v := transport γ v)).mpr (by simpa [transport] using first)
  let val : L → L := fun i => if i = 1 ∨ i = -1 then 0 else i
  choose s hs using fun i => surj (val i / γ)
  have norm (i : L) : γ*π (s i) = val i := by rw [hs,mul_div_cancel₀ _ nz]
  refine ⟨s,w,?_,?_⟩
  · intro i
    rw [norm]
    by_cases e : i = 1 ∨ i = -1
    · simp [val,e,Safe]
    · exact (show val i = i by simp [val,e]).symm ▸ not_or.mp e
  · intro j hj
    apply mul_left_cancel₀ (pow_ne_zero (2*j+1) nz)
    rw [←transport_sum hg origin s w j hj]
    change _ = transport γ v j
    rw [←mom j (by omega)]
    apply sum_congr rfl
    intro i _
    simp only [norm,id_eq]
    by_cases e : i = 1 ∨ i = -1
    · rcases e with rfl|rfl <;> simp [hw,hneg]
    · simp [val,e]

/-- The resultant excludes the entire branch-torsion line, not only
the zero digit. -/
theorem outside_line {I : Type*} [Fintype I] (hg : 2*g+1=q) (origin : π x = -γ^2)
    {a E : L} {v : ℕ → L} (ha : a^(q-1)=1)
    (test : resultant q (shift q E) (transport γ v 0)
      (∑ j ∈ range (q/2), transport γ v j) ≠ 0)
    (s : I → R) (w : I → ℤ)
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (s i)) j = a*v j)
    (c : L) (hc : c^q = c) :
    ∑ i, w i • signedDigit q E (γ*π (s i)) ≠ 2 * shift q E * c := by
  have hw (j : ℕ) (hj : j < q/2) :
      combine univ w (fun i => γ*π (s i)) (moment q j) = a*transport γ v j := by
    rw [transport_sum hg origin s w j (by omega),mom j (by omega),transport,mul_left_comm]
  simpa only [combine,zsmul_eq_mul] using VariableCharacter.outside_line univ w
    (fun i => γ*π (s i)) hq.out ⟨g,hg.symm⟩ ha hw test c hc

/-- Choose distinct squared residues as required by padded_limit.
Multiplying a non-prime-field element by i+1 avoids both excluded
parameters after normalization. -/
theorem centers (hg : 2*g+1=q) (surj : Function.Surjective π) (nz : γ ≠ 0)
    (one : ∃ y : L, y-y^q = 1) :
    ∃ b : Fin g → R, Function.Injective (fun i => π (b i)^2) ∧
      ∀ i, Safe (γ*π (b i)) := by
  obtain ⟨y,hy⟩ := one
  have ny : y ≠ 0 := by rintro rfl; simp [zero_pow hq.out.ne_zero] at hy
  choose b hb using fun i : Fin g => surj ((↑(i.val+1) : L)*y/γ)
  refine ⟨b,?_,?_⟩
  · intro i j h
    change π (b i)^2 = π (b j)^2 at h
    rw [hb,hb,div_pow,div_pow,mul_pow,mul_pow] at h
    have h' := mul_right_cancel₀ (pow_ne_zero 2 ny)
      ((div_left_inj₀ (pow_ne_zero 2 nz)).mp h)
    exact VariableGaps.centers_injective L q (by omega) h'
  · intro i
    rw [hb,mul_div_cancel₀ _ nz]
    let m : L := ↑(i.val+1)
    have nm : m ≠ 0 := VariableGaps.centers_nonzero L q (by omega) i
    have fixed : m^q = m := by
      exact (Subfield.mem_bot_iff_pow_eq_self L q).mp (natCast_mem _ _)
    have ne : (m*y)^q ≠ m*y := by
      intro eq
      rw [mul_pow,fixed] at eq
      rw [mul_left_cancel₀ nm eq,sub_self] at hy
      exact zero_ne_one hy
    change Safe (m*y)
    refine ⟨fun h => ne (by rw [h,one_pow]),fun h => ne ?_⟩
    rw [h,(show Odd q from ⟨g,hg.symm⟩).neg_one_pow]

/-- The nonzero resultant can be checked in the original residue field. -/
def Test (q : ℕ) (γ E : K) (v : ℕ → K) : Prop :=
  resultant q (shift q E) (transport γ v 0) (∑ j ∈ range (q/2), transport γ v j) ≠ 0

omit hq [CharP L q] in
theorem Test.map {γ E : K} {v : ℕ → K} (h : Test q γ E v) (ι : K →+* L) :
    Test q (ι γ) (ι E) (ι ∘ v) := by
  have e := (map_ne_zero ι).mpr h
  simpa only [Test,transport,resultant,shift,map_add,map_sub,map_mul,map_pow,map_sum,
    map_inv₀,map_natCast,Function.comp_apply] using e

/-- Supply the two parameter families needed by exact disk division.
The input tangent, its multiplier and the test all live in the starting
field K. The outputs are lifted to any ring above the enlarged field L. -/
theorem Solves.prepare [Fintype L] {ι : K →+* L} (solves : Solves q ι)
    (hg : 2*g+1=q) (surj : Function.Surjective π) {γ : K} (nz : γ ≠ 0)
    (origin : π x = -(ι γ)^2) (v : ℕ → K) {a : K} (ha : a^(q-1)=1) :
    ∃ (s : L → R) (w : L → ℤ) (b : Fin g → R),
      (∀ i, Safe (ι γ*π (s i))) ∧
      (∀ j < g, ∑ i, w i • coordinate q g (π x) (π (s i)) j = ι (a*v j)) ∧
      Function.Injective (fun i => π (b i)^2) ∧ (∀ i, Safe (ι γ*π (b i))) ∧
      ∀ E : K, Test q γ E v → ∀ c : L, c^q=c →
        ∑ i, w i • signedDigit q (ι E) (ι γ*π (s i)) ≠ 2 * shift q (ι E) * c := by
  have nz' := (map_ne_zero ι).mpr nz
  obtain ⟨s,w,safe,mom⟩ := samples hg surj nz' origin (fun j => ι (a*v j))
    (by simpa only [map_mul] using solves (γ*(a*v 0)))
  obtain ⟨b,inj,safe'⟩ := centers hg surj nz' solves.one
  refine ⟨s,w,b,safe,mom,inj,safe',?_⟩
  intro E test
  apply outside_line hg origin (a := ι a) (by rw [← map_pow,ha,map_one]) (test.map ι) s w
  exact fun j hj => by rw [mom j hj,map_mul,Function.comp_apply]

#print axioms finite_extension
#print axioms samples
#print axioms centers
#print axioms outside_line
#print axioms Solves.prepare
end
end Proofs.Beal.VariableSplitSamples
