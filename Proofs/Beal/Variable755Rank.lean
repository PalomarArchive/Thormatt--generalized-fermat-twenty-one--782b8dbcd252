module

public import Proofs.Beal.VariableLocalRank
import Mathlib.Tactic

/-! # The two odd layers at conductor 755

Use signed functions on the nonzero classes modulo 151. Multiplicative
translation recovers every row of an inverse from its first row. The
certificates therefore contain two short vectors for each layer.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Rank
open VariableLocalRank
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private abbrev H := Half 151
private abbrev R := Fin 151
private abbrev F := ZMod 5
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem half_sum (f : R → F) (h0 : f 0 = 0) (he : ∀ x, f (-x) = f x) :
    (∑ x, f x) = 2 * ∑ k : H, f (index k) := by
  change (∑ x : Fin (150+1), f x) = _
  rw [Fin.sum_univ_succ,h0,zero_add,two_mul]
  change (∑ x : Fin (75+75), f x.succ) = _
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rfl
  · apply Fintype.sum_equiv Fin.revPerm
    intro i
    have test : ∀ j : Fin 75, (Fin.natAdd 75 j).succ = -index (Fin.revPerm j : H) :=
      by decide +kernel
    rw [test,he]

private def target (a : R) : F :=
  if a = 1 then 2 else if a = -1 then -2 else 0

private def inv : H → R := inverses 26267218322375005454350014735555510973861062895882402205408134859447082033965249948484314571150886252782137339376314841357694561760194525989586059172120911155080576

private theorem inv_eq : ∀ i : H, index i * inv i = 1 := by decide +kernel

private theorem target_eq : ∀ i j : H,
    target (index i * inv j) = 2 * if i = j then 1 else 0 := by decide +kernel

private theorem layer (m : ℕ) (d v : R → F)
    (diff : ∀ r : R, d r - d (r - Fin.ofNat 151 5) = numerator 5 m r)
    (zero : d 0 = 0) (neg : ∀ r, d (-r) = -d r ∧ v (-r) = -v r)
    (check : ∀ a : R, ∑ x, v x * d (x*a) = target a) :
    Nonempty (Layer 151 5 m) := by
  refine ⟨⟨d, inv, fun i k => v (index k * inv i), diff, inv_eq, ?_⟩⟩
  intro i j
  simp only [entry,zero,sub_zero]
  apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
  let f : R → F := fun x => v (x * inv i) * d (x * inv j)
  have h0 : f 0 = 0 := by simp [f,zero]
  have he (x : R) : f (-x) = f x := by
    simp only [f, neg_mul, (neg _).1, (neg _).2, mul_neg, neg_neg]
  rw [←half_sum f h0 he, ←target_eq, ←check]
  let perm : R ≃ R := ⟨fun x => x * inv i, fun x => x * index i,
    fun x => by dsimp only; rw [mul_assoc, mul_comm (inv i), inv_eq, mul_one],
    fun x => by dsimp only; rw [mul_assoc, inv_eq, mul_one]⟩
  apply Fintype.sum_equiv perm
  intro x
  change v (x * inv i) * d (x * inv j) = v (x * inv i) * d (x * inv i * (index i * inv j))
  rw [← mul_assoc, mul_assoc x, mul_comm (inv i), inv_eq, mul_one]

theorem layers151 (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 5) :
    Nonempty (Layer 151 5 m) := by
  have : m = 1 ∨ m = 3 := by obtain ⟨i,hi⟩ := hm; omega
  rcases this with rfl|rfl
  · apply layer 1 (digits 5 3101785813318217043994106936123485930794817966733708886587748778200353820989989135492990740244580902607580)
      (digits 5 1778214004073817655855229043917788612627570225886665978325588411600051361098796285297536922061252721952215) <;> decide +kernel
  · apply layer 3 (digits 5 431738083198667231358543445555872047489517323641532147988533362113932111743002826162256484090442388830050)
      (digits 5 653835518087103591339225033075910722049476998380640640187149580838694454456736559088653434644188408587150) <;> decide +kernel

#print axioms layers151
end
end Proofs.Beal.Variable755Rank
