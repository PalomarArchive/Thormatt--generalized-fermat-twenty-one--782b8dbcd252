module

public import Proofs.Beal.VariableSplitFiltration
import Mathlib.Tactic

/-! # Cyclic projection of a function satisfying the raw five-term relation

Take the unnormalized sum over q−1 powers of the tame generator.
The valuation is preserved, so the cutoff at any depth survives
this projection. No eigenvalue hypothesis on the original function
is required.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolAverage
open VariableSplitFiltrationTop VariableSplitFiltrationResidue
open VariableSplitFiltrationStep VariableSplitFiltration
noncomputable section
set_option maxHeartbeats 950000

variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] {P : Place K q}
  (A : Action P) {f : K → ZMod q}

def rotate (f : K → ZMod q) (n : ℕ) (x : K) :=
  (A.z⁻¹)^n * f ((A.σ^n) x)

def project (f : K → ZMod q) (x : K) :=
  ∑ n ∈ Finset.range (q-1), rotate A f n x

theorem z_ne : A.z ≠ 0 := by simpa using (A.odd 0).symm

theorem start (f : K → ZMod q) (x : K) : rotate A f 0 x = f x := by
  simp [rotate]

theorem next (f : K → ZMod q) (n : ℕ) (x : K) :
    rotate A f (n+1) x = A.z⁻¹ * rotate A f n (A.σ x) := by
  rw [rotate,rotate,pow_succ',pow_succ,mul_assoc]
  rfl

theorem eigen (period : A.σ^(q-1) = 1) (f : K → ZMod q) : Eigen A (project A f) := by
  intro x
  have last : rotate A f (q-1) x = f x := by
    simp [rotate,period,ZMod.pow_card_sub_one_eq_one (inv_ne_zero (z_ne A))]
  have sum := Finset.sum_range_succ (fun n => rotate A f n x) (q-1)
  rw [Finset.sum_range_succ',start,last] at sum
  have eq := add_right_cancel sum
  rw [project,project,←eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [next,mul_inv_cancel_left₀ (z_ne A)]

theorem relation (hf : Relation f) : Relation (project A f) := by
  intro x y hx hc hy hd ne
  unfold project
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro n _
  let σ := A.σ^n
  have nz {a : K} (h : a ≠ 0) : σ a ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr h
  have h := hf (nz hx) (show 1-σ x ≠ 0 by simpa using nz hc) (nz hy)
    (show 1-σ y ≠ 0 by simpa using nz hd) (σ.injective.ne ne)
  simp only [rotate,map_sub,map_one,map_mul,map_div₀,←mul_sub,←mul_add]
  exact mul_eq_zero_of_right _ h

theorem zero (hf : f 0 = 0) : project A f 0 = 0 := by simp [project,rotate,hf]
theorem one (hf : f 1 = 0) : project A f 1 = 0 := by simp [project,rotate,hf]

theorem valuation (x : K) : P.v (A.σ x) = P.v x := by
  by_cases e : x = 0
  · simp [e]
  obtain ⟨k,u,hu,rfl⟩ := factor P e
  have hv : P.v (P.s A.b ^ k) = 0 := by
    cases k with
    | ofNat n => simp [P.sec A.bn]
    | negSucc n =>
      rw [zpow_negSucc]
      exact (unit_pow (show UnitAt P (P.s A.b) from P.sec A.bn) _).inv
  rw [map_mul,map_zpow₀,A.pi,mul_zpow,P.v.map_mul,P.v.map_mul,
    show P.v (A.σ u) = 0 from A.units hu,hv,P.v.map_mul,show P.v u = 0 from hu,
    add_zero]

theorem cut {m : ℕ} (hf : Cut P f m) : Cut P (project A f) m := by
  have rot (n : ℕ) : Cut P (rotate A f n) m := by
    induction n with
    | zero =>
      rw [show rotate A f 0 = f from funext (start A f)]
      exact hf
    | succ n ih =>
      intro x hx
      rw [next]
      exact mul_eq_zero_of_right _ (ih (by rwa [Near,valuation]))
  exact fun {_} hx => Finset.sum_eq_zero fun n _ => rot n hx

#print axioms eigen
#print axioms relation
#print axioms valuation
#print axioms cut
end
end Proofs.Beal.VariableSplitSymbolAverage
