module

public import Proofs.Beal.VariableR301PlaceAction
public import Proofs.Beal.VariableSplitFiltrationDigits
public import Proofs.Beal.VariableSplitSymbolBoundaryZero
import Mathlib.Tactic

/-! # Odd-weight actions at the chosen prime -/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceData
open VariableR301PlacePrime VariableR301PlaceTame VariableR301PlaceOrder
open VariableR301PlaceTeich VariableR301PlaceUniformizer VariableR301PlaceAction
open VariableSplitFiltrationTop VariableSplitFiltrationResidue
open VariableSplitSymbolBoundaryZero VariableSplitFiltrationDigits
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
open scoped VariableR301GlobalField VariableOrbitUnits
local notation "E" => VariableOrbitUnits.E 301
local notation "O" => VariableOrbitUnits.O 301
local notation "gen" => VariableOrbitUnits.gen 301

local instance : CharZero K := charZero_of_injective_ringHom ι.injective

theorem preserves {x : K} {a : F} (h : Rep x a) : Rep (σ x) a := by
  have u : Rep (a.val:K) a := by
    simpa only [map_natCast,ZMod.natCast_zmod_val] using Rep.of_O a.val
  apply u.near
  rw [←map_natCast σ,←map_sub σ,isometry]
  exact h.close u

theorem eig : σ π = π * teich 3 := by
  have hn : π ≠ 0 := ord.ne_top_iff.mp (by rw [uniform]; simp)
  have h : σ χ = χ^3 := by
    rw [χ,action]
    exact (congrArg ι VariableR301GlobalField.tame_ξ).trans (map_pow _ _ _)
  have e : σ π / π = (χ^2+χ+1)*σ t*t⁻¹ := by
    apply (div_eq_iff hn).mpr
    rw [π,map_mul,map_sub,map_one,h]
    have ht := t_rep.ne one_ne_zero
    field_simp
    ring
  have u : Rep (σ π / π) 3 := by
    rw [e]
    simpa only [one_mul,mul_one,inv_one,one_pow,show (1:F)+1+1=3 by decide] using
      ((((rep_χ.pow 2).add rep_χ).add Rep.one).mul (preserves t_rep)).mul (t_rep.inv one_ne_zero)
  have f : (σ π / π)^42 = 1 := by
    rw [div_pow,←map_pow,ram,map_neg,map_ofNat,div_self (by norm_num)]
  exact (div_eq_iff hn).mp ((VariableR301PlaceTeich.eq u (by decide) f).trans rfl)
    |>.trans (mul_comm _ _)

def data : Place K 43 where
  v := ord
  π := π
  uniform := uniform
  r := VariableR301PlaceResidue.r
  one := VariableR301PlaceResidue.one
  sub := fun hx hy => VariableR301PlaceResidue.sub ((integral _).mp hx) ((integral _).mp hy)
  mul := fun hx hy => VariableR301PlaceResidue.mul ((integral _).mp hx) ((integral _).mp hy)
  ker := fun hx => (VariableR301PlaceResidue.ker ((integral _).mp hx)).trans (small _).symm
  s := teich
  sec := fun hx => (unit _).mpr ((lifts hx).unit hx)
  lift := fun hx => (lifts hx).eq
  s_one := VariableR301PlaceTeich.one
  s_mul := fun hx hy => VariableR301PlaceTeich.mul hx hy

variable (n : ℕ) (ho : Odd n)

theorem nonsquare (ho : Odd n) (r : F) : r*r ≠ (3:F)^n := by
  intro e
  have rn : r ≠ 0 := by
    intro z
    rw [z,zero_mul] at e
    exact (pow_ne_zero _ (by decide : (3:F) ≠ 0)) e.symm
  have eq : (1:F) = -1 := by
    calc
      (1:F) = r^42 := (ZMod.pow_card_sub_one_eq_one rn).symm
      _ = (r*r)^21 := by rw [←sq,←pow_mul]
      _ = -1 := by
        rw [e,←pow_mul,Nat.mul_comm,pow_mul,show (3:F)^21 = -1 by decide,ho.neg_one_pow]
  exact (by decide : (1:F) ≠ -1) eq

def weight (ho : Odd n) : Action data where
  σ := σ
  b := 3
  bn := by decide
  z := 3^n
  odd := nonsquare n ho
  pi := eig
  units := fun {x} hx => by
    change ord (σ x) = 0
    rw [formula,isometry]
    exact hx
  res := fun {x} hx => (preserves (x:=x) ⟨(integral _).mp hx.int,rfl⟩).eq
  fixes := fun {r} hx => VariableR301PlaceTeich.eq (preserves (lifts hx)) hx
    (by change σ (teich r)^42 = 1; rw [←map_pow,VariableR301PlaceTeich.pow hx,map_one])

theorem per : Period (weight n ho) := by
  intro x
  have e (n : ℕ) : σ^[n] x = (σ^n) x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ']; rfl
  change σ^[42] x = x
  rw [e,period]
  rfl

theorem tame (hne : (3:F)^n ≠ 3) : Tame (weight n ho) :=
  ⟨period,hne, digits (by exact ram) (per n ho)⟩

theorem compatible (x : E) : ι (VariableR301GlobalField.σ x) =
    (weight n ho).σ (ι x) := (action x).symm

#print axioms eig
#print axioms tame
#print axioms compatible

end
end Proofs.Beal.VariableR301PlaceData
