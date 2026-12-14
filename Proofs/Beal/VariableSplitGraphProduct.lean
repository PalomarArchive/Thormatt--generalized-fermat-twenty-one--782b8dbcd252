module

public import Proofs.Beal.VariableGraph
import Mathlib.Tactic

/-! # Conjugate graphs and principal products on a double cover -/

@[expose] public section
namespace Proofs.Beal.VariableSplitGraphProduct
open Polynomial VariableCover VariableMumford
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000
variable {k : Type*} [Field k] {N : ℕ} {d : k}
local notation "ev" => atX N d
local notation "G" => graph N d
local notation "Y" => y N d
local notation "D" => branchPolynomial N (-d)

variable {u v b a : k[X]}

theorem eval_nonzero (h : u ≠ 0) : ev u ≠ 0 := by
  intro e
  have w := congrArg (toCurve N d) e
  rw [toCurve_atX,map_zero] at w
  exact VariableMumford.algebraMap_ne_zero h w

theorem mem_left (u v : k[X]) : ev u ∈ G u v := by
  rw [graph_span]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem mem_right (u v : k[X]) : Y - ev v ∈ G u v := by
  rw [graph_span]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

theorem contains (h : u ∣ a+b*v) : ev a+ev b*Y ∈ G u v := by
  obtain ⟨t,ht⟩ := h
  have e : ev a+ev b*Y = ev u*ev t+ev b*(Y-ev v) := by
    rw [←map_mul,←ht,map_add,map_mul]
    ring
  rw [e]
  exact (G u v).add_mem ((G u v).mul_mem_right _ (mem_left u v))
    ((G u v).mul_mem_left _ (mem_right u v))

theorem bounded (h : u ∣ D-v^2) :
    G u v * G u (-v) ≤ Ideal.span {ev u} := by
  rw [graph_span,graph_span,Ideal.span_pair_mul_span_pair,map_neg,sub_neg_eq_add]
  apply Ideal.span_le.mpr
  rintro w (rfl|rfl|rfl|rfl)
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
  · rw [mul_comm,←sq_sub_sq,←atX_branch,←map_pow,←map_sub]
    exact Ideal.mem_span_singleton.mpr (map_dvd ev h)

theorem coprime {s t : k[X]} (h : IsCoprime u s) : IsCoprime (G u v) (G s t) := by
  obtain ⟨r,w,e⟩ := h
  exact Ideal.isCoprime_iff_exists.mpr ⟨_,(G u v).mul_mem_left (ev r) (mem_left u v),
    _,(G s t).mul_mem_left (ev w) (mem_left s t),by rw [←map_mul,←map_mul,←map_add,e,map_one]⟩

theorem equal_of_product {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J P Q : Ideal R} (a : P ≤ I) (b : Q ≤ J) (n : Q ≠ 0) (h : I*J ≤ P*Q) : I=P := by
  refine le_antisymm ?_ a
  have e : I*Q ≤ P*Q := le_trans (Ideal.mul_mono le_rfl b) h
  obtain ⟨W,hw⟩ := Ideal.dvd_iff_le.mpr e
  apply Ideal.dvd_iff_le.mp
  refine ⟨W,mul_right_cancel₀ n ?_⟩
  rw [hw,mul_right_comm]

#print axioms contains
#print axioms bounded
#print axioms equal_of_product

end
end Proofs.Beal.VariableSplitGraphProduct
