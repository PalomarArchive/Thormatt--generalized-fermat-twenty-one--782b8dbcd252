module

public import Proofs.Beal.VariableSplitUnitRealResidue
import Mathlib.Tactic

/-! # The residual on formal real atoms

Each first entry is a quotient of a difference by a sum, each
complement a monomial times a quotient of sums. An additive
coordinate killing ξ kills every monomial here. Expand a sum by the
ratio of the doubled difference and the original difference.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitFormalResidual
open VariableR203OrbitUnits VariableSplitUnitAction VariableSplitUnitObstruction
open VariableSplitUnitClosed VariableSplitUnitLocalData VariableSplitUnitRealLift
open VariableSplitUnitRealResidue VariableSplitSymbolTorsionLift VariableSplitFiltrationStep
open VariableSplitUnitAnchor VariableSplitSingleBoundary VariableSplitUnitReal
open VariableSplitUnitTorsion (bar)
open VariableSplitUnitTarget (plus_ne minus_ne complement)
open VariableSplitUnitAtoms (preserves)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500

abbrev Grid := S → R → B

def pull (F : Grid) (d : Δ) (x : Atom) : B :=
  F (sign7 d.1 * (x.1:S)) ((d.2:R) * (x.2:R))

def U (f : Atom → B) (r : Row) : B :=
  let (i,j,m,_) := r
  f (i,1) - (f (2*(i+j),2*(m+1)) - f (i+j,m+1))

def V (f : Atom → B) (r : Row) : B :=
  let (i,j,m,_) := r
  f (2*j,2*m) - f (j,m) - (f (2*(i+j),2*(m+1)) - f (i+j,m+1))

def first (F : Grid) (k : J) := U (pull F k.1) (rows.get k.2)
def second (F : Grid) (k : J) := V (pull F k.1) (rows.get k.2)

def read (φ : E → B) (i : S) (a : R) : B := φ (1-W i a)

section

variable {φ : E → B} (lin : Character φ) (kill : φ ξ = 0)

theorem minus (φ : E → B) (d : Δ) (i m : ℕ) :
    φ (b d (1-z^i * ξ^m)) = pull (read φ) d (i,m) := by
  rw [map_sub,map_one,W_action]
  rfl

include lin in
theorem plus (d : Δ) (i m : ℕ) (hi : ¬7 ∣ i) :
    φ (b d (1+z^i * ξ^m)) = pull (read φ) d (2*i,2*m) - pull (read φ) d (i,m) := by
  have db : 1-z^(2*i)*ξ^(2*m) = (1+z^i * ξ^m)*(1-z^i * ξ^m) := by
    rw [mul_comm 2 i,mul_comm 2 m,pow_mul z,pow_mul ξ]
    ring
  have p := minus φ d (2*i) (2*m)
  rw [db,map_mul,lin (preserves d (plus_ne _ _ hi))
    (preserves d (minus_ne _ _ hi)),minus φ d i m] at p
  exact eq_sub_iff_add_eq.mpr p

include lin in
theorem left (k : J) : φ (X k) = first (read φ) k := by
  obtain ⟨hi,hj,hij,_⟩ := valid_row k.2
  let i := (rows.get k.2).1
  have n := minus_ne i 1 hi
  rw [pow_one] at n
  have mm := minus φ k.1 i 1
  rw [pow_one] at mm
  rw [X,A,VariableSplitUnitTarget.A,map_div₀,lin.div (preserves _ n)
    (preserves _ (plus_ne _ _ hij)),mm,plus lin _ _ _ hij]
  rfl

include lin kill in
theorem right (k : J) : φ (1-X k) = second (read φ) k := by
  obtain ⟨hi,hj,hij,_⟩ := valid_row k.2
  let i := (rows.get k.2).1
  have n : z^i * ξ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (VariableR203Kernel.hz.ne_zero (by decide)))
      (VariableR203Kernel.hξ.ne_zero (by decide))
  have p : (b k.1 (z^i * ξ))^406 = 1 := by
    rw [←map_pow,mul_pow,pow_right_comm z]
    rw [show 406 = 7*58 by rfl,pow_mul z,VariableR203Kernel.hz.pow_eq_one,one_pow,one_pow,one_mul]
    rw [show 7*58=29*14 by rfl,pow_mul,VariableR203Kernel.hξ.pow_eq_one,one_pow,map_one]
  rw [X,←map_one (b k.1),←map_sub,A,complement _ _ _ hij,map_div₀,
    lin.div (preserves _ (mul_ne_zero n (plus_ne _ _ hj))) (preserves _ (plus_ne _ _ hij)),
    map_mul,lin (preserves _ n) (preserves _ (plus_ne _ _ hj)),kill_root lin kill p,
    zero_add,plus lin _ _ _ hj,plus lin _ _ _ hij]
  rfl

end

variable {K : Type*} [Field K] {ι : E →+* K} (h : Base ι)

def residual (F : Grid) : B :=
  ∑ k : J, coeff k * (h.D (arg ι k) -
    (h.L (arg ι k) * second F k - h.L (1-arg ι k) * first F k))

theorem even_kill {φ : E → B} (e : EvenLift h φ) : φ ξ = 0 := by
  have t := e.stable ξ
  rw [bar_inv,Character.inv e.lin (VariableR203Kernel.hξ.ne_zero (by decide))] at t
  have z : 2 * φ ξ = 0 := by rw [two_mul,←neg_eq_iff_add_eq_zero]; exact t
  calc
    φ ξ = (421*2:B)*φ ξ := by rw [show (421*2:B)=1 by decide,one_mul]
    _ = 0 := by rw [mul_assoc,z,mul_zero]

theorem actual {φ : E → B} (e : EvenLift h φ) :
    realResidue h φ = residual h (read φ) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [left e.lin k,right e.lin (even_kill h e) k]

#print axioms left
#print axioms right
#print axioms actual
end
end Proofs.Beal.VariableSplitUnitFormalResidual
