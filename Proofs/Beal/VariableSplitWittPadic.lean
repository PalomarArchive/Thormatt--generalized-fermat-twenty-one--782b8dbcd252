module

public import Proofs.Beal.VariableSplitPlaceAction
public import Mathlib.NumberTheory.Padics.WithVal
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-! # The rational 29-adic field in the split completion -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittPadic
open VariableR203OrbitUnits VariableSplitPlacePrime VariableSplitPlaceTame
open VariableSplitPlaceAction WithZero UniformSpace Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : CharZero K := charZero_of_injective_ringHom ι.injective

abbrev D := WithVal (Rat.padicValuation 29)
def rat : D →+* K := (Rat.castHom K).comp (WithVal.equiv _).toRingHom

theorem bound (x : ℚ) (h : Rat.padicValuation 29 x ≤ 1) : V (x:K) ≤ 1 := by
  have d : Rep (x.den:K) (x.den:F) := by
    simpa only [map_natCast] using Rep.of_O (x.den:O)
  have hd : (x.den:F) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Rat.padicValuation_le_one_iff.mp h)
  rw [Rat.cast_def,V.map_div,d.unit hd,div_one]
  simpa only [map_intCast] using v_bound (x.num:O)

theorem small : V 29 < 1 := by rw [v_29,exp_lt_one_iff]; norm_num

theorem rat_cont : Continuous rat := by
  apply continuous_of_continuousAt_zero rat
  rw [ContinuousAt,map_zero]
  apply (Valued.hasBasis_nhds_zero K ℤᵐ⁰).tendsto_right_iff.mpr
  intro i _
  obtain ⟨n,hn⟩ := ((Valued.hasBasis_nhds_zero K ℤᵐ⁰).tendsto_right_iff.mp
    (Valued.tendsto_zero_pow_of_v_lt_one small) i trivial).exists
  have hnz : (29:D)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp : 0 < Valued.v ((29:D)^n) := Valued.v.pos_iff.mpr hnz
  let u := Units.mk0 (Valued.v.restrict ((29:D)^n))
    (Valued.v.restrict_eq_zero_iff.not.mpr hp.ne')
  filter_upwards [(Valued.hasBasis_nhds_zero D ℤᵐ⁰).mem_of_mem (i:=u) trivial] with y hy
  have hy' : Valued.v y < Valued.v ((29:D)^n) := Valued.v.restrict_lt_iff.mp hy
  have h : V (rat (y / 29^n)) ≤ 1 := by
    apply bound (WithVal.equiv _ _)
    rw [WithVal.val_apply_equiv,Valued.v.map_div,div_le_one₀ hp]
    exact hy'.le
  change V.restrict (rat y) < i.val
  apply lt_of_le_of_lt _ hn
  apply V.restrict_le_iff.mpr
  rw [←div_mul_cancel₀ y hnz,map_mul, map_pow,map_ofNat,V.map_mul]
  exact mul_le_of_le_one_left zero_le h

/-- Extend the rational inclusion along the 29-adic completion of ℚ. -/
def j : ℚ_[29] →+* K := (Completion.extensionHom rat rat_cont).comp
  (Padic.withValRingEquiv (p:=29)).symm.toRingHom

theorem cont_j : Continuous j := (Completion.continuous_extension (f:=rat)).comp
  (Padic.withValUniformEquiv (p:=29)).symm.continuous

theorem fixed (x : ℚ_[29]) : σ (j x) = j x := by
  apply congrFun ((Padic.denseRange_ratCast 29).equalizer (cont.comp cont_j) cont_j _) x
  funext y
  simp

theorem integral (x : ℤ_[29]) : V (j (x:ℚ_[29])) ≤ 1 := by
  apply V.restrict_le_one_iff.mp
  refine (PadicInt.denseRange_natCast (p:=29)).induction_on
    (p:=fun y => V.restrict (j (y:ℚ_[29])) ≤ 1) x ?_ ?_
  · exact (Valued.isClopen_closedBall K one_ne_zero).isClosed.preimage
      (cont_j.comp (show Continuous (fun y : ℤ_[29] => (y:ℚ_[29])) from continuous_subtype_val))
  intro n
  apply V.restrict_le_one_iff.mpr
  simpa only [PadicInt.coe_natCast,map_natCast] using v_bound (n:O)

#print axioms rat_cont
#print axioms cont_j
#print axioms fixed
#print axioms integral

end
end Proofs.Beal.VariableSplitWittPadic
