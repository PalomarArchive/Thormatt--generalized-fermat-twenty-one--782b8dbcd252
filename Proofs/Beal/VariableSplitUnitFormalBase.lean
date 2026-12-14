module

public import Proofs.Beal.VariableSplitUnitFormalOrbit
import Mathlib.Tactic

/-! # A two-evaluation test per row at conductor 203

Twice the full lifted residual is the sum of 130 base coefficients
times differences of two lifted values. The coefficients here are the
original integers in the certificate. Each difference is already
divisible by 29 in Z/841.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitFormalBase
open VariableR203OrbitUnits (E)
open VariableSplitUnitAction VariableSplitUnitObstruction
open VariableSplitUnitClosed VariableSplitUnitLocalData VariableSplitUnitRealLift
open VariableSplitUnitRealResidue VariableSplitSymbolTorsionLift
open VariableSplitUnitAnchor VariableSplitSingleBoundary
open VariableSplitUnitFormalTeich VariableSplitUnitFormalScale VariableSplitUnitFormalOrbit
open VariableSplitUnitFormalResidual (Grid residual)
open VariableSplitUnitTorsion (bar)
open VariableSplitUnitTarget (D4)
open VariableSplitUnitWord (T)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

variable {K : Type*} [Field K] {ι : E →+* K} (h : Base ι) (F : Grid)

def base : B := ∑ i : Index, ((rows.get i).2.2.2 : B) * delta h F i

theorem doubled : 2 * residual h F = ∑ v : J, weighted h F v := by
  let p : Equiv.Perm J := ⟨VariableSplitUnitLocalData.flip,VariableSplitUnitLocalData.flip,
    VariableSplitUnitRealLift.flip_flip,VariableSplitUnitRealLift.flip_flip⟩
  change 2 * (∑ v : J, coeff v * term h F v) = _
  simp only [two_mul,weighted,pair,mul_add,Finset.sum_add_distrib]
  rw [add_right_inj]
  simpa only [show ∀ v, p v = flip v from fun _ => rfl,coeff_flip] using
    (Equiv.sum_comp p (fun v => coeff v * term h F v)).symm

theorem coefficient (i : Index) :
    red (56 * coeff (1,i)) = ((rows.get i).2.2.2:R) := by
  rw [map_mul,map_ofNat,coeff_red,a]
  simp only [show sign 1 = 1 from rfl,show ((1:Δ).2:R) = 1 from rfl,mul_one,one_pow]
  exact mul_div_cancel₀ _ (by decide : (56:R) ≠ 0)

variable {h F} (r : Lifted h F) (w : Scale h)
include r w

theorem delta_red (i : Index) : red (delta h F i) = 0 := by
  have e := (turn_pow r w 14 jIndex i).1
  rw [show s^14*jIndex = bar by decide,show (k^19)^14 = -1 by decide,neg_one_mul] at e
  have p := paired r w (1,i)
  rw [show flip (1,i) = (bar,i) by simp only [VariableSplitUnitLocalData.flip,mul_one],
    e,←sub_eq_add_neg] at p
  exact p

theorem row_sum (i : Index) :
    ∑ d : Δ, weighted h F (d,i) = ((rows.get i).2.2.2:B) * delta h F i := by
  have c : Fintype.card Δ = 56 := by rw [←Nat.card_eq_fintype_card,VariableSplitUnitAction.card]
  obtain ⟨x,e⟩ := up_of_red (delta_red r w i)
  simp only [constant r w,Finset.sum_const,Finset.card_univ,c,nsmul_eq_mul]
  rw [←e,Nat.cast_ofNat,←mul_assoc,mul_comm _ (up x),mul_comm _ (up x),
    up_mul,up_mul,coefficient,map_natCast]

theorem collapse : 2 * residual h F = base h F := by
  rw [doubled,Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun i _ => row_sum r w i

theorem nonzero (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {t : K} (ht : t^29 = ι T) (side : red (h.L (ι (D4:E))) = 0)
    (nz : base h F ≠ 0) : h.Nonzero Ω := by
  apply VariableSplitUnitFormalDigit.nonzero h Ω ht w.kill side r.symm r.digits
  intro eq
  exact nz (by rw [←collapse r w,eq,mul_zero])

#print axioms delta_red
#print axioms collapse
#print axioms nonzero
end
end Proofs.Beal.VariableSplitUnitFormalBase
