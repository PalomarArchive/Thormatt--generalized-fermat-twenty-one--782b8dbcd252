module

public import Proofs.Beal.VariableSplitBranchDefect
import Mathlib.Tactic

/-! # The leading coefficient of a regular function at a branch

The order is computed on the ordinate norm. The coefficient itself
uses the coordinate x as a uniformizer, before raising to the q-th
power. This retains the Kummer information about principal relations.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitLeading
open Polynomial VariableCover VariableSplitFactor VariableCyclic
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

variable {L : Type*} [Field L] [CharZero L] {q : ℕ} [NeZero q] [Fact (Odd q)]
  {d β : L} [IsDedekindDomain (Cover q d)] (hb : β^2=d) (ne : β ≠ 0)

local notation "R" => Cover q d
local notation "ev" => pointEvaluation 0 β (at_branch q hb)
local notation "N" => Algebra.norm L[X] (S:=R)

def order (β : L) (z : R) : ℕ := (N z).rootMultiplicity β

def Spec (z : R) (a : L) : Prop :=
  ∃ u v : R, z*v = x q d ^ order β z * u ∧ ev u ≠ 0 ∧ ev v ≠ 0 ∧ a = ev u / ev v

variable {z w : Cover q d} {a : L}

include ne in
theorem exists_spec (nz : z≠0) : ∃ t : L, Spec hb z t := by
  obtain ⟨u,v,e,r,s⟩ := factor_at_order hb ne z nz
  exact ⟨_,u,v,e,r,s,rfl⟩

open Classical in
def lead (hb : β^2=d) (ne : β ≠ 0) (z : R) : L :=
  if h : z ≠ 0 then (exists_spec hb ne h).choose else 0

theorem spec (nz : z ≠ 0) : Spec hb z (lead hb ne z) := by
  rw [lead,dite_eq_left nz]
  exact (exists_spec hb ne nz).choose_spec

theorem lead_ne (nz : z ≠ 0) : lead hb ne z ≠ 0 := by
  obtain ⟨_,_,_,r,s,t⟩ := spec hb ne nz
  exact t.symm ▸ div_ne_zero r s

theorem unique (nz : z ≠ 0) (p : Spec hb z a) : lead hb ne z = a := by
  obtain ⟨u,v,e,r,s,t⟩ := spec hb ne nz
  obtain ⟨b,c,f,_,m,rfl⟩ := p
  have eq : u*c = b*v := by
    apply mul_left_cancel₀ (pow_ne_zero (order β z) (x_ne_zero q d))
    rw [←mul_assoc,←e,←mul_assoc,←f,mul_right_comm]
  rw [t,div_eq_div_iff s m,←map_mul,←map_mul,eq]

theorem lead_mul (nz : z≠0) (nw : w≠0) :
    lead hb ne (z*w) = lead hb ne z * lead hb ne w := by
  obtain ⟨u,v,e,r,s,t⟩ := spec hb ne nz
  obtain ⟨b,c,f,l,m,k⟩ := spec hb ne nw
  have n : N z*N w ≠ 0 := by
    rw [←map_mul]
    exact Algebra.norm_ne_zero_iff.mpr (mul_ne_zero nz nw)
  have h : order β (z*w) = order β z + order β w := by
    rw [order,map_mul,rootMultiplicity_mul n];rfl
  apply unique hb ne (mul_ne_zero nz nw)
  refine ⟨u*b,v*c,?_,by rw [map_mul];exact mul_ne_zero r l,
    by rw [map_mul];exact mul_ne_zero s m,?_⟩
  · rw [mul_mul_mul_comm,e,f,h,pow_add,mul_mul_mul_comm]
  · rw [t,k,map_mul,map_mul,div_mul_div_comm]

theorem ordinary (h : ev z ≠ 0) : lead hb ne z = ev z := by
  have n : order β z=0 :=
    rootMultiplicity_eq_zero (by rw [IsRoot,eval_norm hb]; exact pow_ne_zero _ h)
  apply unique hb ne (fun e => h (by rw [e,map_zero]))
  exact ⟨z,1,by rw [n,pow_zero,one_mul,mul_one],h,by simp,by simp⟩

theorem power (nz : z ≠ 0) :
    (VariableSplitSymbol.side ne (normPolynomial z nz):L) = lead hb ne z ^ q := by
  obtain ⟨u,v,e,r,s,t⟩ := spec hb ne nz
  have nu : u ≠ 0 := fun h => r (by rw [h,map_zero])
  have nv : v ≠ 0 := fun h => s (by rw [h,map_zero])
  have nd : branchPoly d ≠ 0 := by
    intro h
    have hd : (branchPoly d).natDegree=2 := natDegree_X_pow_sub_C _
    rw [h,natDegree_zero] at hd
    contradiction
  let b : L[X]⁰ := ⟨branchPoly d,mem_nonZeroDivisors_of_ne_zero nd⟩
  have eq : normPolynomial z nz * normPolynomial v nv =
      b^(order β z) * normPolynomial u nu := by
    have he := congrArg N e
    rw [map_mul,map_mul,map_pow,norm_x] at he
    exact Subtype.ext he
  have good (a : R) (na : a ≠ 0) (ha : ev a ≠ 0) :
      (VariableSplitSymbol.side ne (normPolynomial a na):L) = ev a^q := by
    have val : ((normPolynomial a na):L[X]).eval β = ev a^q := eval_norm hb a
    exact (VariableSplitSymbol.side_eval ne _ (val.symm ▸ pow_ne_zero _ ha)).trans val
  have h := congrArg (VariableSplitSymbol.side ne) eq
  rw [map_mul,map_mul,map_pow,VariableSplitSymbol.side_branch ne hb b rfl,one_pow,one_mul] at h
  rw [t,div_pow,eq_div_iff (pow_ne_zero _ s),←good _ nv s,←good _ nu r,←Units.val_mul,h]

#print axioms lead_mul
#print axioms ordinary
#print axioms power
end
end Proofs.Beal.VariableSplitLeading
