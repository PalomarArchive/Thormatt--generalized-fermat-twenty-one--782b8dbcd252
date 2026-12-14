module

public import Proofs.Beal.VariableSplitSymbolAverage
import Mathlib.Tactic

/-! # Local vanishing on weighted families with zero alternating boundary

For an orbit of arguments and contragredient coefficients, summing a
rotated function gives the same result for every rotation. The total
projector therefore multiplies this sum by q−1, a unit modulo q. Apply
the finite filtration only to the projected function.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolBoundaryZero
open VariableSplitFiltrationTop VariableSplitFiltrationResidue
open VariableSplitFiltrationStep VariableSplitFiltration VariableSplitSymbolAverage
noncomputable section
set_option maxHeartbeats 950000

variable {q : ℕ} [Fact q.Prime] {K I : Type*} [Field K] {P : Place K q}
  {A : Action P} {x : I → K} {a : I → ZMod q}

def Projected (A : Action P) (x : I → K) (a : I → ZMod q) : Prop :=
  ∃ π : Equiv.Perm I, ∀ i, x (π i) = A.σ (x i) ∧ A.z * a (π i) = a i

variable [Fintype I]

def Closed (x : I → K) (a : I → ZMod q) : Prop :=
  ∀ L M : K → ZMod q, Character L → Character M →
    ∑ i, a i * wedge L M (x i) = 0

theorem rotate_sum (orbit : Projected A x a) (f : K → ZMod q) (n : ℕ) :
    ∑ i, a i * rotate A f n (x i) = ∑ i, a i * f (x i) := by
  obtain ⟨π,h⟩ := orbit
  induction n with
  | zero => simp only [start]
  | succ n ih =>
    rw [←ih,←Equiv.sum_comp π (fun i => a i * rotate A f n (x i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [next,(h i).1,←(h i).2]
    field_simp [z_ne A]

theorem project_sum (orbit : Projected A x a) (f : K → ZMod q) :
    ∑ i, a i * project A f (x i) = -(∑ i, a i * f (x i)) := by
  simp only [project,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [rotate_sum orbit, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_sub (Fact.out : q.Prime).pos,Nat.cast_one,ZMod.natCast_self,zero_sub,
    neg_mul,one_mul]

/-- The two arithmetic inputs for applying the finite filtration to
the cyclic projection, together with the nonexceptional weight. -/
structure Tame (A : Action P) : Prop where
  period : A.σ^(q-1) = 1
  weight : A.z ≠ A.b
  digits : ∃ d, Digits A d

theorem vanish (tame : Tame A) (orbit : Projected A x a) (bound : Closed x a)
    {f : K → ZMod q} (r : Relation f) (z : f 0 = 0) (o : f 1 = 0)
    (small : Cut P f q) : ∑ i, a i * f (x i) = 0 := by
  have e := eigen A tame.period f
  have h := five (relation A r) (VariableSplitSymbolAverage.zero A z)
    (VariableSplitSymbolAverage.one A o) e
  obtain ⟨d,hd⟩ := tame.digits
  have v := boundary_zero h (cut A small) e tame.weight hd Finset.univ x a bound
  rwa [project_sum orbit,neg_eq_zero] at v

#print axioms project_sum
#print axioms vanish
end
end Proofs.Beal.VariableSplitSymbolBoundaryZero
