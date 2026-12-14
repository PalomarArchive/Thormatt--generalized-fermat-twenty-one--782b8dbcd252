module

public import Proofs.Beal.VariableR301FlatLift
public import Proofs.Beal.VariableR301PlacePrime
import Mathlib.Tactic

/-! # Both centered units are 43rd powers at all six places above 43

The compatible sequence from the global divisibility theorem converges
under any bounded homomorphism into a complete discretely valued field
in which the image of ξ−1 is topologically nilpotent.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301FlatRoot
open VariableOrbitUnits VariableR301Centered VariableR301FlatLift
open VariableR301PlacePrime (ι K place above)
open IsDedekindDomain Filter WithZero
open scoped Topology VariableR301Local
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

theorem limit {R L : Type*} [CommRing R] [Field L] [Valued L ℤᵐ⁰]
    [CompleteSpace L] [T2Space L] {q : ℕ} [Fact q.Prime]
    (φ : R →+* L) (bounded : ∀ x, Valued.v (φ x) ≤ 1)
    {p c : R} (small : Valued.v (φ p) < 1)
    (hq : 2<q) (h : Associated (p^(q-1)) (q:R)) (start : p^(q+1) ∣ c-1) :
    ∃ t : L, φ c = t^q := by
  obtain ⟨u,hu⟩ := VariableOrbitFlatLayers.sequence hq h start
  have chain (m k : ℕ) (hk : m ≤ k) : p^m ∣ u k-u m := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [←sub_add_sub_cancel _ (u k) _]
      exact dvd_add ((pow_dvd_pow _ (by omega : m≤k+2)).trans (hu k).2) ih
  have low (n : ℕ) {r : R} (h : p^n ∣ r) :
      Valued.v.restrict (φ r) ≤ Valued.v.restrict (φ p ^ n) := by
    obtain ⟨y,rfl⟩ := h
    rw [Valuation.restrict_le_iff,map_mul φ,map_pow φ,map_mul]
    exact mul_le_of_le_one_right zero_le (bounded y)
  have smallPow := (Valued.hasBasis_nhds_zero L ℤᵐ⁰).tendsto_right_iff.mp
    (Valued.tendsto_zero_pow_of_v_lt_one small)
  have cauchy : CauchySeq (fun n => φ (u n)) := by
    apply (Valued.hasBasis_uniformity L ℤᵐ⁰).cauchySeq_iff.mpr
    intro i _
    obtain ⟨N,hN⟩ := eventually_atTop.mp (smallPow i trivial)
    refine ⟨N,?_⟩
    intro m hm n hn
    change Valued.v.restrict (φ (u n)-φ (u m)) < i.val
    rw [←map_sub]
    apply lt_of_le_of_lt (low N _) (hN N le_rfl)
    rw [←sub_sub_sub_cancel_right _ _ (u N)]
    exact dvd_sub (chain _ n hn) (chain _ m hm)
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete cauchy
  have err : Tendsto (fun n => φ c - (φ (u n))^q) atTop (𝓝 0) := by
    apply (Valued.hasBasis_nhds_zero L ℤᵐ⁰).tendsto_right_iff.mpr
    intro i _
    filter_upwards [smallPow i trivial] with n hn
    change Valued.v.restrict (φ c-(φ (u n))^q) < i.val
    rw [←map_pow,←map_sub]
    exact lt_of_le_of_lt (low n ((pow_dvd_pow _ (Nat.le_add_right n (q+1))).trans (hu n).1)) hn
  exact ⟨t,sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.sub (ht.pow q)) err)⟩

variable {m : ℕ}

theorem root_at (hm : Good m) (v : HeightOneSpectrum (O 301)) (h : (43:O 301) ∈ v.asIdeal) :
    ∃ y : v.adicCompletion (E 301), algebraMap (E 301) (v.adicCompletion (E 301))
      (algebraMap (O 301) (E 301) (t m : O 301)) = y^43 := by
  let φ := (algebraMap (E 301) (v.adicCompletion (E 301))).comp
    (algebraMap (O 301) (E 301))
  have value (x : O 301) : Valued.v (φ x) = v.intValuation x := by
    have e : Valued.v (φ x) = v.valuation (E 301) (algebraMap (O 301) (E 301) x) :=
      v.valuedAdicCompletion_eq_valuation' _
    rw [e,v.valuation_of_algebraMap]
  have bound (x : O 301) : Valued.v (φ x) ≤ 1 := (value x).trans_le (v.intValuation_le_one x)
  have small : Valued.v (φ π) < 1 := by
    rw [value,v.intValuation_lt_one_iff_mem]
    apply v.isPrime.mem_of_pow_mem (43-1)
    exact v.asIdeal.mem_of_dvd ram.symm.dvd (by simpa using h)
  exact limit φ bound small (by decide : 2<43) ram (congruent_one hm)

theorem root (hm : Good m) :
    ∃ y : K, ι (algebraMap (O 301) (E 301) (t m : O 301)) = y^43 :=
  root_at hm place above

#print axioms limit
#print axioms root_at
#print axioms root
end
end Proofs.Beal.VariableR301FlatRoot
