module

public import Proofs.Beal.VariableLocalRank
import all Proofs.Beal.VariableLocalRank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! # Joint derivative rank at all primitive roots

A single evaluation may lose nonconstant vectors when the cyclotomic
polynomial is reducible. Evaluation at all nontrivial powers of one
primitive root has exactly the constant vectors as its kernel. This
lets the original derivative certificates work for any residue degree.
-/

@[expose] public section
namespace Proofs.Beal.VariableJointRank
open VariableLocalRank VariableLocalMatrix VariableOrbit
noncomputable section

variable {p q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [Algebra (ZMod q) L] {z : L}

private theorem constant_coefficients {n : ℕ} (hp : (n+1).Prime) (hz : IsPrimitiveRoot z (n+1))
    (v : Fin (n+1) → ZMod q) (h : ∀ w : L, IsPrimitiveRoot w (n+1) → value w v = 0)
    (i : Fin (n+1)) : v i = v (Fin.last n) := by
  let f := fun j : Fin n => z ^ (j.val+1)
  have prim (j : Fin n) : IsPrimitiveRoot (f j) (n+1) :=
    hz.pow_of_coprime _ (Nat.coprime_of_lt_prime (Nat.succ_ne_zero _) (by omega) hp).symm
  have inj : Function.Injective f := by
    intro j k hjk
    exact Fin.ext (Nat.succ.inj (hz.pow_inj (Nat.succ_lt_succ j.isLt)
      (Nat.succ_lt_succ k.isLt) hjk))
  let u := fun r : Fin n => algebraMap (ZMod q) L (v r.castSucc - v (Fin.last n))
  have zero : u = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro j
    have van : ∑ r : Fin (n+1), f j ^ r.val = 0 := by
      simpa [Fin.sum_univ_eq_sum_range] using (prim j).geom_sum_eq_zero hp.one_lt
    have eq : value (f j) (fun r => v r - v (Fin.last n)) = 0 := by
      simp only [value, map_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, van, mul_zero,
        sub_zero]
      exact h _ (prim j)
    rw [value, Fin.sum_univ_castSucc] at eq
    simpa only [u, sub_self, map_zero, zero_mul, add_zero, Fin.val_castSucc] using eq
  refine Fin.lastCases rfl (fun r => ?_) i
  apply sub_eq_zero.mp
  apply (algebraMap (ZMod q) L).injective
  rw [map_zero]
  exact congrFun zero r

variable [hp : Fact p.Prime]

private theorem coordinates (hz : IsPrimitiveRoot z p) (v : Fin p → ZMod q)
    (h : ∀ w : L, IsPrimitiveRoot w p → value w v = 0) (i : Fin p) : v i = v 0 := by
  cases p with
  | zero => exact False.elim (hp.out.ne_zero rfl)
  | succ n =>
    have aux := constant_coefficients hp.out hz v h
    exact (aux i).trans (aux 0).symm

/-- The same left inverse as in `VariableLocalRank.layer_independent` suffices
when all evaluations of a layer vanish. -/
theorem layer_independent {m : ℕ} (l : Layer p q m) (hz : IsPrimitiveRoot z p)
    (cop : q.Coprime p) (e : Half p → ZMod q)
    (h : ∀ w : L, IsPrimitiveRoot w p → ∑ a, algebraMap (ZMod q) L (e a) *
      (D q m (w^(a.val+1)) - D q m ((w^(a.val+1))⁻¹)) = 0) : e = 0 := by
  let v : Fin p → ZMod q := fun r => ∑ j, column l j r * e j
  have hv (w : L) (hw : IsPrimitiveRoot w p) : value w v = 0 := by
    rw [← h w hw]
    simp_rw [← column_value l hw cop]
    simp only [value, v, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    ring
  let M : Matrix (Half p) (Half p) (ZMod q) := Matrix.of (entry l.d l.inv)
  let A : Matrix (Half p) (Half p) (ZMod q) := Matrix.of l.dual
  have left : A*M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact l.left i j
  apply matrix_kernel M A left e
  intro i
  simpa only [M, Matrix.of_apply, v, column, entry, zero_mul, sub_mul,
    Finset.sum_sub_distrib, sub_eq_zero] using coordinates hz v hv (index i)

/-- The odd derivative equations jointly detect the entire grid. -/
theorem full_rank (hz : IsPrimitiveRoot z p) (cop : q.Coprime p) (odd : Odd q)
    (layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (Layer p q m))
    (e : Grid p q → ZMod q)
    (h : ∀ w : L, IsPrimitiveRoot w p → ∀ m : ℕ, Odd m → m+2 ≤ q → row w e m = 0) :
    e = 0 := by
  funext i
  apply congrFun (separate odd (fun b => e (i.1,b)) ?_) i.2
  intro m hm bnd
  let v := fun a : Half p => ∑ b : Half q, e (a,b) * ((b.val+1 : ℕ) : ZMod q)^m
  obtain ⟨cert⟩ := layers m hm bnd
  have hv : v = 0 := by
    apply layer_independent cert hz cop
    intro w hw
    simpa only [v, map_sum, map_mul, map_pow, map_natCast, Finset.sum_mul, row,
      Fintype.sum_prod_type] using h w hw m hm bnd
  exact congrFun hv i.1

#print axioms layer_independent
#print axioms full_rank

end
end Proofs.Beal.VariableJointRank
