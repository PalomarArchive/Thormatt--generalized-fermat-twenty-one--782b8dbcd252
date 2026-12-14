module

public import Proofs.Beal.VariableSplitCentered
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

/-! # The exceptional unit survives arbitrary finite local precision

Write π=ξ−1. The valuation of 29 in this normalization is 28.
For each n starting at zero, changing the approximate 29th root by
a multiple of π^(n+2) can correct the discrepancy at order n+30.
The construction supplies one compatible sequence of roots.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPrecision
open NumberField VariableSplitCentered
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

section Lift
variable {R : Type*} [CommRing R] {π c x d : R}

private def jac (d x : R) : R :=
  x * ∑ k ∈ Finset.Ioo 0 29, d^(k-1) * x^(29-k-1) * ↑(Nat.choose 29 k / 29)

private theorem jac_residue (hd : π ∣ d) (hx : π ∣ x-1) :
    π ∣ 1 - jac d x := by
  let f := Ideal.Quotient.mk (Ideal.span {π})
  have test (a : R) : f a = 0 ↔ π ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hd' := (test _).mpr hd
  have hx' := (test _).mpr hx
  rw [map_sub,map_one,sub_eq_zero] at hx'
  rw [←test,map_sub,map_one,sub_eq_zero]
  simp only [jac,map_mul,map_sum,map_pow,map_natCast,hd',hx',one_mul,one_pow,mul_one]
  rw [Finset.sum_eq_single 1]
  · norm_num
  · intro k hk hn
    have h := (Finset.mem_Ioo.mp hk).1
    rw [zero_pow (show k-1 ≠ 0 by omega),zero_mul]
  · intro hn
    exact (hn (by decide)).elim

private theorem expansion (d x : R) :
    (d+x)^29 = d^29+x^29+29*d*jac d x := by
  rw [add_pow_prime_eq (by decide : Nat.Prime 29),jac]
  norm_num
  ring

theorem step (h : Associated (π^28) (29:R)) (n : ℕ)
    (hx : π ∣ x-1) (err : π^(n+30) ∣ c-x^29) :
    ∃ z : R, π^(n+2) ∣ z-x ∧ π ∣ z-1 ∧ π^(n+1+30) ∣ c-z^29 := by
  have exp : n+30=28+(n+2) := by omega
  have h₀ : (29:R)*π^(n+2) ∣ c-x^29 := by
    apply Dvd.dvd.trans _ err
    rw [exp,pow_add _ 28]
    exact mul_dvd_mul_right h.symm.dvd _
  obtain ⟨t,ht⟩ := h₀
  let d := π^(n+2)*t
  have hd : π^(n+2) ∣ d := dvd_mul_right _ _
  have hd' : π ∣ d := (dvd_pow_self _ (by omega : n+2 ≠ 0)).trans hd
  have h₁ : π^(n+1+30) ∣ d^29 := by
    apply Dvd.dvd.trans _ (pow_dvd_pow_of_dvd hd 29)
    rw [←pow_mul]
    exact pow_dvd_pow _ (by omega)
  have h₂ : π^(n+1+30) ∣ 29*d*(1-jac d x) := by
    rw [show n+1+30=28+(n+2)+1 by omega,pow_succ,pow_add]
    exact mul_dvd_mul (mul_dvd_mul h.dvd hd) (jac_residue hd' hx)
  refine ⟨d+x,by rwa [add_sub_cancel_right],?_,?_⟩
  · rw [add_sub_assoc]
    exact dvd_add hd' hx
  · rw [expansion,show c-(d^29+x^29+29*d*jac d x) = 29*d*(1-jac d x)-d^29 by
      have e : c - x^29 = 29*d := by rw [ht,mul_assoc]
      linear_combination e]
    exact dvd_sub h₂ h₁

theorem sequence (h : Associated (π^28) (29:R)) (start : π^30 ∣ c-1) :
    ∃ u : ℕ → R, ∀ n, π^(n+30) ∣ c-(u n)^29 ∧ π^(n+2) ∣ u (n+1)-u n := by
  let Stage (n : ℕ) := {x : R // π ∣ x-1 ∧ π^(n+30) ∣ c-x^29}
  let base : Stage 0 := ⟨1,by simp,by simpa using start⟩
  have next (n : ℕ) (x : Stage n) : ∃ z : Stage (n+1), π^(n+2) ∣ z.val-x.val := by
    obtain ⟨z,hz,hz',e⟩ := step h n x.property.1 x.property.2
    exact ⟨⟨z,hz',e⟩,hz⟩
  let u (n : ℕ) : Stage n := Nat.rec (motive:=Stage) base (fun i x => (next i x).choose) n
  exact ⟨fun n => (u n).val,fun n => ⟨(u n).property.2,(next n (u n)).choose_spec⟩⟩

end Lift

variable {E : Type*} [Field E] [NumberField E] {Z X : E}
variable (hZ : IsPrimitiveRoot Z 7) (hX : IsPrimitiveRoot X 29)

theorem centered_sequence :
    ∃ u : ℕ → 𝓞 E, ∀ n,
      (hX.toInteger-1)^(n+30) ∣ (centered hZ hX:𝓞 E)-(u n)^29 ∧
      (hX.toInteger-1)^(n+2) ∣ u (n+1)-u n := by
  refine sequence ?_ (congruent_one hZ hX)
  simpa only [Nat.cast_ofNat] using
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 29 hX

theorem word_sequence :
    ∃ u : ℕ → 𝓞 E, ∀ n,
      (hX.toInteger-1)^(n+30) ∣ VariableSplitGlobalUnit.word hZ.toInteger hX.toInteger-(u n)^29 ∧
      (hX.toInteger-1)^(n+2) ∣ u (n+1)-u n := by
  obtain ⟨u,hu⟩ := centered_sequence hZ hX
  let t := correction hZ.toInteger hX.toInteger
  refine ⟨fun n => u n*t,fun n => ⟨?_,?_⟩⟩
  · rw [word_eq,mul_pow,←sub_mul]
    exact dvd_mul_of_dvd_left (hu n).1 _
  · rw [←sub_mul]
    exact dvd_mul_of_dvd_left (hu n).2 _

theorem obstruction [IsCyclotomicExtension {203} ℚ E] :
    IsUnit (VariableSplitGlobalUnit.word hZ.toInteger hX.toInteger) ∧
    (¬∃ w : E, VariableSplitGlobalUnit.word Z X = w^29) ∧
    ∀ m : ℕ, ∃ t : 𝓞 E, (hX.toInteger-1)^m ∣
      VariableSplitGlobalUnit.word hZ.toInteger hX.toInteger-t^29 := by
  refine ⟨VariableSplitGlobalUnit.unit hZ hX,VariableSplitGlobalUnit.nonpower hZ hX,?_⟩
  obtain ⟨u,hu⟩ := word_sequence hZ hX
  exact fun m => ⟨u m,(pow_dvd_pow _ (Nat.le_add_right m 30)).trans (hu m).1⟩

#print axioms step
#print axioms sequence
#print axioms centered_sequence
#print axioms word_sequence
#print axioms obstruction
end
end Proofs.Beal.VariableSplitPrecision
