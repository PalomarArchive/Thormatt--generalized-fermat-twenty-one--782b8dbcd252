module

public import Proofs.Beal.VariableSplitSingleBoundary
public import Proofs.Beal.VariableSplitUnitExponential
import Mathlib.Tactic

/-! # The short Fermat quotient formula on the actual exterior certificate

Each row contributes the three oriented edges in the expansion of the
positive and negative symbols. Integer exponents are retained through
the Fermat quotient. Both the exterior check and this calculation use
the same list. Identifying this finite expression with the cochain
requires the local comparison theorem.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitResidue
open VariableSplitSingleBoundary VariableSplitUnitExponential
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

def fq (a : ℕ) := (a^28 - 1) / 29 % 29

def digit (z : ℕ) (x : Atom) (n : ℕ) :=
  base (z*x.1) (n-1) * x.2^n

def pair (z : ℕ) (x y : Atom) :=
  (fq y.2 + 28*fq x.2) *
  ((List.range 18).map fun k => digit z x (k+1) * digit z y (18-k)).sum

def row (z : ℕ) (r : Row) : ℕ :=
  let (i,j,b,c) := r
  let x := (i,1)
  let y := (j,b)
  let y' := (2*j,2*b)
  let a := (i+j,b+1)
  let a' := (2*(i+j),2*(b+1))
  c * (pair z x y' + 28 * pair z x y + pair z y' a' +
    28 * pair z y' a + 28 * pair z y a' + pair z y a +
    pair z a' x + 28 * pair z a x)

def numerator (z : ℕ) : ZMod 29 := ((rows.map (row z)).sum : ℕ)

theorem at_seven : numerator 1 = -(19*18)*8 := by decide +kernel

theorem at_twenty : numerator 2 = -(19*18)*9 := by decide +kernel

theorem at_twenty_three : numerator 4 = -(19*18)*12 := by decide +kernel

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def result (z : ℕ) : ZMod 29 := -numerator z / (19*18)

theorem all : result 1 = 8 ∧ result 2 = 9 ∧ result 4 = 12 := by
  unfold result
  rw [at_seven,at_twenty,at_twenty_three]
  decide +kernel

theorem nonzero : -(19:ZMod 29) * result 1 = 22 ∧ (19:ZMod 29) * result 1 = 7 ∧
    (19:ZMod 29) * result 1 ≠ 0 := by rw [all.1]; decide

#print axioms all
#print axioms nonzero
end Proofs.Beal.VariableSplitUnitResidue
