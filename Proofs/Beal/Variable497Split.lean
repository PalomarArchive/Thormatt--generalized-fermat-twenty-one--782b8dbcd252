module

public import Proofs.Beal.VariableSplitResidue
public import Proofs.Beal.VariableFoldedMatrix
public import Proofs.Beal.VariableAwaySlope
public import Proofs.Beal.VariableSeventeen
import Mathlib.Tactic

/-! # Local split certificates for (7,7,71)

Evaluating the normalized cross polynomial at three seventh roots
modulo 71² restricts the slope to 0 or ±1. All 35 odd layers have
explicit inverse matrices. At each of the three disks the shift is
invertible and the resultant is nonzero at some primitive root.
-/

@[expose] public section
namespace Proofs.Beal.Variable497Split
open VariableCusp VariableLocalRank Polynomial
open VariableSeventeen (digits inverses matrix)

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 71) := ⟨by decide⟩
scoped instance : Fact (Odd 71) := ⟨by decide⟩

theorem order : orderOf (71 : ZMod 7) = 1 := by
  rw [orderOf_eq_one_iff]
  decide

private abbrev L := ZMod (71^2)

private def lhs (r t : L) : L := (((1+t*r).val^71 : ℕ) : L)*(t+r)
private def rhs (r t : L) : L := (((t+r).val^71 : ℕ) : L)*(1+t*r)

private theorem necessary {t : L} (hd : cyclotomic 7 L ∣ VariableSlope.crossDifference 71 1 t)
    (r : L) (hr : ∑ i ∈ Finset.range 7, r^i = 0) (hf : r^71 = r) : lhs r t = rhs r t := by
  have h : eval r (VariableSlope.crossDifference 71 1 t) = 0 := by
    obtain ⟨g,hg⟩ := hd
    rw [hg,eval_mul,cyclotomic_prime]
    simp only [eval_finsetSum,eval_pow,eval_X,hr,zero_mul]
  simp only [VariableSlope.crossDifference,eval_sub,eval_mul,eval_add,eval_pow,eval_C,eval_X,
    hf,one_mul,sub_eq_zero] at h
  simpa only [lhs,rhs,Nat.cast_pow,ZMod.natCast_zmod_val] using h

private abbrev Valid (t : L) : Prop :=
  lhs 3286 t = rhs 3286 t → lhs 3296 t = rhs 3296 t → lhs 676 t = rhs 676 t →
    t=0 ∨ t=1 ∨ 1+t=0

private theorem blocks : ∀ a b : Fin 71, Valid ((a.val*71+b.val : ℕ) : L) := by
  intro a
  fin_cases a <;> decide +kernel

theorem slope : VariableAwaySlope.Sound 7 71 := by
  refine VariableAwaySlope.sound (p:=7) (q:=71) ?_ (by decide)
  intro t hd _
  have h := blocks ⟨t.val/71,by have : t.val < 5041 := t.val_lt; omega⟩
    ⟨t.val%71,by omega⟩
  change Valid ((t.val/71*71+t.val%71 : ℕ) : L) at h
  rw [Nat.div_add_mod',ZMod.natCast_zmod_val] at h
  exact h (necessary hd 3286 (by decide +kernel) (by decide))
    (necessary hd 3296 (by decide +kernel) (by decide))
    (necessary hd 676 (by decide +kernel) (by decide))

theorem scalar : VariableSlope.ScalarTests 7 71 :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def real : VariableFoldedMatrix.Certificate 7 71 where
  d := digits 1526945975168002909 0 19353775587366883796756350718341806089495070305180225064228190957270012185056460647368500524685978287333891755994878291060814800
  inv := inverses 39
  dual := matrix 1108384
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 71) :
    Nonempty (Layer 7 71 m) := by
  obtain ⟨j,rfl⟩ := hm
  have hj : j ≤ 34 := by omega
  interval_cases j
  · apply packed 7 71 1 2765633212163 274 45525754747106203 <;> decide +kernel
  · apply packed 7 71 3 3768258662073 274 37901055940690558 <;> decide +kernel
  · apply packed 7 71 5 1249303830813 274 3285806713287882 <;> decide +kernel
  · apply packed 7 71 7 4038617432783 274 29905275885433366 <;> decide +kernel
  · apply packed 7 71 9 5621728167373 274 44667046204038948 <;> decide +kernel
  · apply packed 7 71 11 5466163658553 274 12929362458899143 <;> decide +kernel
  · apply packed 7 71 13 5078429734773 274 29103214729529002 <;> decide +kernel
  · apply packed 7 71 15 1809993466333 274 23681483635143810 <;> decide +kernel
  · apply packed 7 71 17 4606047233203 274 38077110829825482 <;> decide +kernel
  · apply packed 7 71 19 4046210136573 274 32666033759869675 <;> decide +kernel
  · apply packed 7 71 21 4440409344493 274 20868623227625194 <;> decide +kernel
  · apply packed 7 71 23 3854360711393 274 39054055980829962 <;> decide +kernel
  · apply packed 7 71 25 8296924312113 274 41648505412384324 <;> decide +kernel
  · apply packed 7 71 27 3310259847443 274 20043955078660954 <;> decide +kernel
  · apply packed 7 71 29 570988862363 274 18643955999780369 <;> decide +kernel
  · apply packed 7 71 31 6542085858353 274 9796484049050227 <;> decide +kernel
  · apply packed 7 71 33 8297375279973 274 6062806259637218 <;> decide +kernel
  · apply packed 7 71 35 3035916821563 274 23626393298257880 <;> decide +kernel
  · apply packed 7 71 37 8332107220433 274 19115343425974501 <;> decide +kernel
  · apply packed 7 71 39 5952579094283 274 43165310244744568 <;> decide +kernel
  · apply packed 7 71 41 9043248979243 274 17412217589708100 <;> decide +kernel
  · apply packed 7 71 43 5424491123033 274 6561738854274315 <;> decide +kernel
  · apply packed 7 71 45 5031720332873 274 20699713086716325 <;> decide +kernel
  · apply packed 7 71 47 593040414403 274 36886949129968789 <;> decide +kernel
  · apply packed 7 71 49 6995223178023 274 25369278934971042 <;> decide +kernel
  · apply packed 7 71 51 6551783784563 274 6222621280740566 <;> decide +kernel
  · apply packed 7 71 53 7577588206163 274 27564840285867587 <;> decide +kernel
  · apply packed 7 71 55 5583588919163 274 17666621185701738 <;> decide +kernel
  · apply packed 7 71 57 158446766103 274 18790257394213363 <;> decide +kernel
  · apply packed 7 71 59 8953463319993 274 14000378269691656 <;> decide +kernel
  · apply packed 7 71 61 5729631231033 274 6759493208758159 <;> decide +kernel
  · apply packed 7 71 63 1343975680953 274 10087787691853301 <;> decide +kernel
  · apply packed 7 71 65 4358893198663 274 33740427138470866 <;> decide +kernel
  · apply packed 7 71 67 1570481885283 274 35245150851103417 <;> decide +kernel
  · apply packed 7 71 69 5927370061483 274 1964414346410962 <;> decide +kernel

def data : Branch → VariableAwayResidue.Cert
  | .axis =>
    ⟨[1668,3336,3869,2591,745,4508],
     [1668,3336,3869,2591,745,4508],
     [64,0,27,17,17,27],
     [41,0,20,30,30,20],
     [60,0,45,13,13,45]⟩
  | .unramified =>
    ⟨[3876,2711,3177,3643,4109,4575],
     [3876,2711,3177,3643,4109,4575],
     [2,0,63,8,8,63],
     [41,0,20,30,30,20],
     [38,0,19,33,33,19]⟩
  | .ramified =>
    ⟨[1938,3876,4109,4342,4575,4808],
     [1938,3876,4109,4342,4575,4808],
     [4,0,63,8,8,63],
     [41,0,20,30,30,20],
     [62,0,24,15,15,24]⟩

theorem lift (br : Branch) : (data br).liftCheck 7 71 br := by
  cases br <;> decide +kernel

theorem residue (br : Branch) : VariableSomeResidue.check (data br) 7 71 br := by
  cases br <;> decide +kernel

theorem shift (br : Branch) : VariableSplitResidue.shiftCheck (data br) 7 71 := by
  cases br <;> decide +kernel

#print axioms order
#print axioms slope
#print axioms scalar
#print axioms real
#print axioms layers
#print axioms lift
#print axioms residue
#print axioms shift

end Proofs.Beal.Variable497Split
