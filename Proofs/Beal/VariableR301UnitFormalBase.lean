module

public import Proofs.Beal.VariableR301UnitFormalOrbit
import Mathlib.Tactic

/-! # The sum over both signs of each certified row at conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitFormalBase
local notation "E" => VariableOrbitUnits.E 301
open VariableR301UnitAction VariableR301UnitObstruction
open VariableR301UnitClosed VariableR301UnitLocalData VariableR301UnitRealLift
open VariableR301UnitRealResidue VariableSplitSymbolTorsionLift
open VariableR301UnitAnchor VariableR301CubicData
open VariableR301UnitFormalTeich VariableR301UnitFormalScale
open VariableR301UnitFormalResidual (Grid residual)
open VariableR301UnitTorsion (bar)
open VariableR301LocalData (Base)
open VariableR301Centered (Good)
open scoped VariableR301GlobalField
open VariableR301UnitFormalOrbit
open VariableR301BranchUnit (D)
open VariableR301UnitWord (T)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {m : ℕ} (hm : Good m)
variable {K : Type*} [Field K] {ι : E →+* K} (h : Base m ι) (F : Grid)

def base : B := ∑ i : Index m, (((rows m).get i).2.2.2 : B) * delta h F i

include hm in
theorem doubled : 2 * residual h F = ∑ v : J m, weighted h F v := by
  let p : Equiv.Perm (J m) := ⟨VariableR301UnitLocalData.flip,VariableR301UnitLocalData.flip,
    VariableR301UnitRealLift.flip_flip,VariableR301UnitRealLift.flip_flip⟩
  change 2 * (∑ v : J m, coeff m v * term h F v) = _
  simp only [two_mul,weighted,pair,mul_add,Finset.sum_add_distrib]
  rw [add_right_inj]
  simpa only [show ∀ v, p v = flip v from fun _ => rfl,coeff_flip hm] using
    (Equiv.sum_comp p (fun v => coeff m v * term h F v)).symm

theorem coefficient (i : Index m) :
    red (84 * coeff m (1,i)) = (((rows m).get i).2.2.2:R) := by
  rw [map_mul,map_ofNat,coeff_red,a]
  simp only [show sign 1 = 1 from rfl,show ((1:Δ).2:R) = 1 from rfl,mul_one,one_pow]
  exact mul_div_cancel₀ _ (by decide : (84:R) ≠ 0)

variable {h F} (r : Lifted h F) (w : Scale h)
include hm r w

theorem delta_red (i : Index m) : red (delta h F i) = 0 := by
  have e := (turn_pow hm r w 21 jIndex i).1
  rw [show s^21*jIndex = bar by decide,show (k^m)^21 = -1 by rcases hm with rfl|rfl <;> decide,neg_one_mul] at e
  have p := paired hm r w (1,i)
  rw [show flip (1,i) = (bar,i) by simp only [VariableR301UnitLocalData.flip,mul_one],
    e,←sub_eq_add_neg] at p
  exact p

theorem row_sum (i : Index m) :
    ∑ d : Δ, weighted h F (d,i) = (((rows m).get i).2.2.2:B) * delta h F i := by
  have c : Fintype.card Δ = 84 := by rw [←Nat.card_eq_fintype_card,VariableR301UnitAction.card]
  obtain ⟨x,e⟩ := up_of_red (delta_red hm r w i)
  simp only [constant hm r w,Finset.sum_const,Finset.card_univ,c,nsmul_eq_mul]
  rw [←e,Nat.cast_ofNat,←mul_assoc,mul_comm _ (up x),mul_comm _ (up x),
    up_mul,up_mul,coefficient,map_natCast]

theorem collapse : 2 * residual h F = base h F := by
  rw [doubled hm,Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun i _ => row_sum hm r w i

theorem nonzero (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {t : K} (ht : t^43 = ι (T m)) (side : red (h.L (ι (D:E))) = 0)
    (nz : base h F ≠ 0) : h.Nonzero Ω := by
  apply VariableR301UnitFormalDigit.nonzero hm h Ω ht w.kill side r.symm r.digits
  intro eq
  exact nz (by rw [←collapse hm r w,eq,mul_zero])

#print axioms delta_red
#print axioms collapse
#print axioms nonzero
end
end Proofs.Beal.VariableR301UnitFormalBase
