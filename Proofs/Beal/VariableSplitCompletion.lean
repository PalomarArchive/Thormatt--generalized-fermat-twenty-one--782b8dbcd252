module

public import Proofs.Beal.VariableSplitPrecision
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Tactic

/-! # A 29th root in every completion above 29

Let π = ξ − 1. Every ideal J containing 29 also contains π^28.
Taking terms 28n of the sequence gives a Cauchy sequence for J,
and its image in the completion is a 29th root by evaluation at
each quotient R / J^n. The input is a unit, so the root is a unit.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitCompletion
open NumberField AdicCompletion VariableSplitCentered VariableSplitGlobalUnit
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

section General
variable {R : Type*} [CommRing R] {π a : R} (J : Ideal R)

theorem complete_of_sequence (hm : π^28 ∈ J) (ha : IsUnit a)
    (seq : ∃ u : ℕ → R, ∀ n, π^(n+30) ∣ a-(u n)^29 ∧ π^(n+2) ∣ u (n+1)-u n) :
    ∃ r : (AdicCompletion J R)ˣ,
      algebraMap R (AdicCompletion J R) a = (r : AdicCompletion J R)^29 := by
  obtain ⟨u,hu⟩ := seq
  have mem (n : ℕ) : π^(28*n) ∈ J^n := by
    rw [pow_mul]
    exact Ideal.pow_mem_pow hm n
  have chain (m k : ℕ) (hk : m ≤ k) : π^m ∣ u k-u m := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [← sub_add_sub_cancel _ (u k) _]
      exact dvd_add ((pow_dvd_pow _ (by omega : m≤k+2)).trans (hu k).2) ih
  let v : AdicCauchySequence J R :=
    AdicCauchySequence.mk J R (fun n => u (28*n)) (by
      intro n
      rw [SModEq.sub_mem, show (J^n • ⊤ : Ideal R) = J^n by ext x; simp, ← neg_sub]
      exact (J^n).neg_mem ((J^n).mem_of_dvd (chain (28*n) (28*(n+1)) (by omega)) (mem n)))
  have root : algebraMap R (AdicCompletion J R) a = (AdicCompletion.mk J R v)^29 := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, map_pow,
      AdicCompletion.evalₐ_mk, ← map_pow]
    change Ideal.Quotient.mk (J^n) a = Ideal.Quotient.mk (J^n) ((u (28*n))^29)
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact (J^n).mem_of_dvd ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans (hu (28*n)).1) (mem n)
  have h := ha.map (algebraMap R (AdicCompletion J R))
  rw [root, isUnit_pow_iff (by decide : 29 ≠ 0)] at h
  exact ⟨h.unit,root⟩

theorem powers_of_complete
    (root : ∃ r : (AdicCompletion J R)ˣ,
      algebraMap R (AdicCompletion J R) a = (r : AdicCompletion J R)^29) (n : ℕ) :
    ∃ t : (R ⧸ J^n)ˣ, Ideal.Quotient.mk (J^n) a = (t : R ⧸ J^n)^29 := by
  obtain ⟨r,e⟩ := root
  refine ⟨Units.map (AdicCompletion.evalₐ J n).toMonoidHom r, ?_⟩
  have h := congrArg (AdicCompletion.evalₐ J n) e
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, map_pow] at h
  exact h

end General

variable {E : Type*} [Field E] [NumberField E] {Z X : E}
variable (hZ : IsPrimitiveRoot Z 7) (hX : IsPrimitiveRoot X 29)
variable (J : Ideal (𝓞 E)) (hJ : (29 : 𝓞 E) ∈ J)

include hJ in
omit [NumberField E] in
theorem ramified : (hX.toInteger-1)^28 ∈ J := by
  have h : Associated ((hX.toInteger-1)^28) (29:𝓞 E) := by
    simpa only [Nat.cast_ofNat] using
      IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 29 hX
  exact J.mem_of_dvd h.symm.dvd hJ

include hJ in
theorem word_completion :
    ∃ r : (AdicCompletion J (𝓞 E))ˣ, algebraMap (𝓞 E) (AdicCompletion J (𝓞 E))
      (word hZ.toInteger hX.toInteger) = (r : AdicCompletion J (𝓞 E))^29 :=
  complete_of_sequence J (ramified hX J hJ) (VariableSplitGlobalUnit.unit hZ hX)
    (VariableSplitPrecision.word_sequence hZ hX)

include hJ in
theorem centered_completion :
    ∃ r : (AdicCompletion J (𝓞 E))ˣ, algebraMap (𝓞 E) (AdicCompletion J (𝓞 E))
      (centered hZ hX:𝓞 E) = (r : AdicCompletion J (𝓞 E))^29 :=
  complete_of_sequence J (ramified hX J hJ) (centered hZ hX).isUnit
    (VariableSplitPrecision.centered_sequence hZ hX)

theorem obstruction [IsCyclotomicExtension {203} ℚ E] :
    IsUnit (word hZ.toInteger hX.toInteger) ∧ (¬∃ w : E, word Z X = w^29) ∧
    ∀ I : Ideal (𝓞 E), (29:𝓞 E) ∈ I →
      (∃ r : (AdicCompletion I (𝓞 E))ˣ, algebraMap (𝓞 E) (AdicCompletion I (𝓞 E))
        (word hZ.toInteger hX.toInteger) = (r : AdicCompletion I (𝓞 E))^29) ∧
      ∀ n : ℕ, ∃ t : ((𝓞 E) ⧸ I^n)ˣ,
        Ideal.Quotient.mk (I^n) (word hZ.toInteger hX.toInteger) = (t : (𝓞 E) ⧸ I^n)^29 := by
  refine ⟨VariableSplitGlobalUnit.unit hZ hX,VariableSplitGlobalUnit.nonpower hZ hX,?_⟩
  intro I hI
  have root := word_completion hZ hX I hI
  exact ⟨root,powers_of_complete I root⟩

#print axioms complete_of_sequence
#print axioms powers_of_complete
#print axioms word_completion
#print axioms centered_completion
#print axioms obstruction
end
end Proofs.Beal.VariableSplitCompletion
