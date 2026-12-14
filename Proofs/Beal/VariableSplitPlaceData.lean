module

public import Proofs.Beal.VariableSplitPlaceAction
public import Proofs.Beal.VariableSplitFiltrationDigits
public import Proofs.Beal.VariableSplitSymbolBoundaryZero
import Mathlib.Tactic

/-! # The weight-19 action at the chosen prime -/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceData
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceTame VariableSplitPlaceOrder
open VariableSplitPlaceTeich VariableSplitPlaceUniformizer VariableSplitPlaceAction
open VariableSplitFiltrationTop VariableSplitFiltrationResidue VariableSplitComplement
open VariableSplitSymbolBoundaryZero VariableSplitFiltrationDigits
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ

local instance : CharZero K := charZero_of_injective_ringHom ι.injective

theorem preserves {x : K} {a : F} (h : Rep x a) : Rep (σ x) a := by
  have u : Rep (a.val:K) a := by
    simpa only [map_natCast,ZMod.natCast_zmod_val] using Rep.of_O a.val
  apply u.near
  rw [←map_natCast σ,←map_sub σ,isometry]
  exact h.close u

theorem eig : σ π = π * teich 2 := by
  have hn : π ≠ 0 := ord.ne_top_iff.mp (by rw [uniform]; simp)
  have h : σ χ = χ^2 := by
    rw [χ,action,delta_twentynine E VariableR203Kernel.hξ.pow_eq_one,map_pow]
  have e : σ π / π = (χ+1)*σ t*t⁻¹ := by
    apply (div_eq_iff hn).mpr
    rw [π,map_mul,map_sub,map_one,h]
    have ht := t_rep.ne one_ne_zero
    field_simp
    ring
  have u : Rep (σ π / π) 2 := by
    rw [e]
    simpa only [one_mul,mul_one,inv_one,one_add_one_eq_two] using
      ((rep_χ.add Rep.one).mul (preserves t_rep)).mul (t_rep.inv one_ne_zero)
  have f : (σ π / π)^28 = 1 := by
    rw [div_pow,←map_pow,ram,map_neg,map_ofNat,div_self (by norm_num)]
  exact (div_eq_iff hn).mp ((VariableSplitPlaceTeich.eq u (by decide) f).trans rfl)
    |>.trans (mul_comm _ _)

def data : Place K 29 where
  v := ord
  π := π
  uniform := uniform
  r := VariableSplitPlaceResidue.r
  one := VariableSplitPlaceResidue.one
  sub := fun hx hy => VariableSplitPlaceResidue.sub ((integral _).mp hx) ((integral _).mp hy)
  mul := fun hx hy => VariableSplitPlaceResidue.mul ((integral _).mp hx) ((integral _).mp hy)
  ker := fun hx => (VariableSplitPlaceResidue.ker ((integral _).mp hx)).trans (small _).symm
  s := teich
  sec := fun hx => (unit _).mpr ((lifts hx).unit hx)
  lift := fun hx => (lifts hx).eq
  s_one := VariableSplitPlaceTeich.one
  s_mul := fun hx hy => VariableSplitPlaceTeich.mul hx hy

def weight : Action data where
  σ := σ
  b := 2
  bn := by decide
  z := 2^19
  odd := by decide
  pi := eig
  units := fun {x} hx => by
    change ord (σ x) = 0
    rw [formula,isometry]
    exact hx
  res := fun {x} hx => (preserves (x:=x) ⟨(integral _).mp hx.int,rfl⟩).eq
  fixes := fun {r} hx => VariableSplitPlaceTeich.eq (preserves (lifts hx)) hx
    (by change σ (teich r)^28 = 1; rw [←map_pow,VariableSplitPlaceTeich.pow hx,map_one])

theorem per : Period weight := by
  intro x
  have e (n : ℕ) : σ^[n] x = (σ^n) x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ']; rfl
  change σ^[28] x = x
  rw [e,period]
  rfl

theorem tame : Tame weight :=
  ⟨period,(by change (2:F)^19 ≠ 2; decide), digits (by exact ram) per⟩

theorem compatible (x : E) : ι (VariableSplitUnitAction.b VariableSplitUnitAction.s x) =
    weight.σ (ι x) := by
  rw [VariableSplitUnitAction.b_s]
  exact (action x).symm

#print axioms eig
#print axioms tame
#print axioms compatible

end
end Proofs.Beal.VariableSplitPlaceData
