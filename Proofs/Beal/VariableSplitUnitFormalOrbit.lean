module

public import Proofs.Beal.VariableSplitUnitFormalScale
import Mathlib.Tactic

/-! # Collapse of the 56 translates to a difference of two terms

Pair first under simultaneous inversion. The paired value vanishes
modulo 29, so only the reduction of its coefficient matters. Translation
by the tame generator preserves the weighted pair. The two generators
are transitive on the orbit. At its identity representative, the
fourteenth power of the tame generator exchanges the second term
with the negative of evaluation at the inverse seventh root.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitFormalOrbit
open VariableR203OrbitUnits (E)
open VariableSplitUnitAction VariableSplitUnitObstruction
open VariableSplitUnitClosed VariableSplitUnitLocalData VariableSplitUnitRealLift
open VariableSplitUnitRealResidue VariableSplitSymbolTorsionLift
open VariableSplitUnitAnchor VariableSplitSingleBoundary
open VariableSplitUnitFormalTeich VariableSplitUnitFormalScale
open VariableSplitUnitFormalResidual (Grid)
open VariableSplitUnitTorsion (bar)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

theorem generator (x : Rˣ) : ∃ n : ℕ, s.2 ^ n = x := by
  have p : IsPrimitiveRoot (2 : R) 28 := by
    apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
    intro n hn lt
    exact (by decide : ∀ i : Fin 28, 0 < i.val → (2:R)^i.val ≠ 1) ⟨n,lt⟩ hn
  obtain ⟨n,_,e⟩ := p.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one x.ne_zero)
  refine ⟨n,Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  exact e

theorem generate (d : Δ) : ∃ n : ℕ, d = s^n ∨ d = bar * s^n := by
  have rep (n : ℕ) : s^n = ((1:Multiplicative (ZMod 2)),s.2 ^ n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero];rfl
    | succ n ih =>
      rw [pow_succ s,ih,pow_succ s.2]
      exact Prod.ext (one_mul _) rfl
  by_cases h : d.1 = 1
  · obtain ⟨n,e⟩ := generator d.2
    exact ⟨n,.inl (by rw [rep,e];exact Prod.ext h rfl)⟩
  · obtain ⟨n,e⟩ := generator (bar.2⁻¹*d.2)
    have f : d.1 = bar.1 :=
      (by decide : ∀ x : Multiplicative (ZMod 2), x ≠ 1 → x = bar.1) _ h
    exact ⟨n,.inr (by
      rw [rep,e]
      exact Prod.ext (f.trans (mul_one _).symm) (mul_inv_cancel_left _ _).symm)⟩

variable {K : Type*} [Field K] {ι : E →+* K} (h : Base ι) (F : Grid)

def pair (v : J) : B := term h F v + term h F (flip v)

def weighted (v : J) : B := coeff v * pair h F v

def delta (i : Index) : B := term h F (1,i) - term h F (jIndex,i)

theorem flip_pair (v : J) : weighted h F (flip v) = weighted h F v := by
  rw [weighted,weighted,pair,pair,coeff_flip,VariableSplitUnitRealLift.flip_flip,add_comm]

variable {h F} (r : Lifted h F) (w : Scale h)
include r w

theorem rotate_pair (v : J) : weighted h F (turn v) = weighted h F v := by
  have eq : pair h F (turn v) = k^19 * pair h F v := by
    rw [pair,pair,flip_turn,VariableSplitUnitFormalScale.scale r w,
      VariableSplitUnitFormalScale.scale r w,mul_add]
  obtain ⟨t,ht⟩ := up_of_red (show red (pair h F v) = 0 from paired r w v)
  have factor : red (coeff (turn v) * k^19) = red (coeff v) := by
    rw [map_mul,map_pow,red_k,coeff_red,coeff_red,mul_comm]
    exact weight v.1 v.2
  rw [weighted,weighted,eq,←mul_assoc,←ht,mul_comm _ (up t),mul_comm (coeff v),
    up_mul,up_mul,factor]

theorem turn_pow (n : ℕ) (d : Δ) (i : Index) :
    term h F (s^n*d,i) = (k^19)^n * term h F (d,i) ∧
    weighted h F (s^n*d,i) = weighted h F (d,i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' s n,mul_assoc s,show (s*(s^n*d),i) = turn (s^n*d,i) from rfl,
      VariableSplitUnitFormalScale.scale r w,rotate_pair r w,ih.1,ih.2,pow_succ' (k^19) n,mul_assoc]
    exact ⟨rfl,rfl⟩

theorem constant (d : Δ) (i : Index) :
    weighted h F (d,i) = coeff (1,i) * delta h F i := by
  have fixed : weighted h F (d,i) = weighted h F (1,i) := by
    obtain ⟨n,e⟩ := generate d
    have t := (turn_pow r w n 1 i).2
    rw [mul_one] at t
    rcases e with e|e
    · rwa [e]
    · rw [e,show (bar*s^n,i) = flip (s^n,i) from rfl,flip_pair,t]
  have t := (turn_pow r w 14 jIndex i).1
  rw [show s^14*jIndex = bar by decide,show (k^19)^14 = -1 by decide,neg_one_mul] at t
  rw [fixed,weighted,pair,delta,show flip (1,i) = (bar,i) by
    simp only [VariableSplitUnitLocalData.flip,mul_one],t,sub_eq_add_neg]

#print axioms constant
end
end Proofs.Beal.VariableSplitUnitFormalOrbit
