module

public import Proofs.Beal.VariableR203OrbitUnits
public import Proofs.Beal.VariableSplitCompletion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Tactic

/-! # The centered unit has a 29th root in every valued completion over 29

The successive approximations differ by multiples of growing powers of
ξ−1. Their images form a Cauchy sequence in the completed field and their
29th powers tend to the specified global element.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203LocalLine
open VariableR203OrbitUnits VariableSplitCentered NumberField IsDedekindDomain
open Filter WithZero
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

theorem compatible (v : HeightOneSpectrum O) (x : E) :
    Valued.v (algebraMap E (v.adicCompletion E) x) = v.valuation E x :=
  v.valuedAdicCompletion_eq_valuation' x

private theorem limit {R K : Type*} [CommRing R] [Field K] [Valued K ℤᵐ⁰]
    [CompleteSpace K] [T2Space K] (φ : R →+* K)
    (bounded : ∀ x, Valued.v (φ x) ≤ 1) {π c : R} (small : Valued.v (φ π) < 1)
    (seq : ∃ u : ℕ → R, ∀ n, π^(n+30) ∣ c-(u n)^29 ∧ π^(n+2) ∣ u (n+1)-u n) :
    ∃ t : K, φ c = t^29 := by
  obtain ⟨u,hu⟩ := seq
  have chain (m k : ℕ) (hk : m ≤ k) : π^m ∣ u k-u m := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [← sub_add_sub_cancel _ (u k) _]
      exact dvd_add ((pow_dvd_pow _ (by omega : m≤k+2)).trans (hu k).2) ih
  have low (n : ℕ) {r : R} (h : π^n ∣ r) :
      Valued.v.restrict (φ r) ≤ Valued.v.restrict (φ π ^ n) := by
    obtain ⟨y,rfl⟩ := h
    rw [Valuation.restrict_le_iff,map_mul φ,map_pow φ,map_mul]
    exact mul_le_of_le_one_right zero_le (bounded y)
  have smallPow := (Valued.hasBasis_nhds_zero K ℤᵐ⁰).tendsto_right_iff.mp
    (Valued.tendsto_zero_pow_of_v_lt_one small)
  have cauchy : CauchySeq (fun n => φ (u n)) := by
    apply (Valued.hasBasis_uniformity K ℤᵐ⁰).cauchySeq_iff.mpr
    intro i _
    obtain ⟨N,hN⟩ := eventually_atTop.mp (smallPow i trivial)
    refine ⟨N,?_⟩
    intro m hm n hn
    change Valued.v.restrict (φ (u n)-φ (u m)) < i.val
    rw [←map_sub]
    apply lt_of_le_of_lt (low N _) (hN N le_rfl)
    rw [← sub_sub_sub_cancel_right _ _ (u N)]
    exact dvd_sub (chain _ n hn) (chain _ m hm)
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete cauchy
  have err : Tendsto (fun n => φ c - (φ (u n))^29) atTop (𝓝 0) := by
    apply (Valued.hasBasis_nhds_zero K ℤᵐ⁰).tendsto_right_iff.mpr
    intro i _
    filter_upwards [smallPow i trivial] with n hn
    change Valued.v.restrict (φ c-(φ (u n))^29) < i.val
    rw [←map_pow,←map_sub]
    exact lt_of_le_of_lt (low n ((pow_dvd_pow _ (Nat.le_add_right n 30)).trans (hu n).1)) hn
  exact ⟨t,sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.sub (ht.pow 29)) err)⟩

theorem root (v : HeightOneSpectrum O) (h : (29:O) ∈ v.asIdeal) {z ξ : E}
    (hz : IsPrimitiveRoot z 7) (hξ : IsPrimitiveRoot ξ 29) :
    ∃ t : v.adicCompletion E, algebraMap E (v.adicCompletion E)
      (algebraMap O E (centered hz hξ : O)) = t^29 := by
  let φ := (algebraMap E (v.adicCompletion E)).comp (algebraMap O E)
  have value (x : O) : Valued.v (φ x) = v.intValuation x := by
    rw [RingHom.comp_apply,compatible,v.valuation_of_algebraMap]
  have bound (x : O) : Valued.v (φ x) ≤ 1 := (value x).trans_le (v.intValuation_le_one x)
  have ram := VariableSplitCompletion.ramified hξ v.asIdeal h
  have small : Valued.v (φ (hξ.toInteger-1)) < 1 := by
    rw [value,v.intValuation_lt_one_iff_mem]
    exact v.isPrime.mem_of_pow_mem 28 ram
  exact limit φ bound small (VariableSplitPrecision.centered_sequence hz hξ)

#print axioms compatible
#print axioms root
end
end Proofs.Beal.VariableR203LocalLine
