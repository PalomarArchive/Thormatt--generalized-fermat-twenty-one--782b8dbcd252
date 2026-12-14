module

public import Proofs.Beal.VariableR301UnitFormalScale
import Mathlib.Tactic

/-! # The 84 translates of a row reduce to one signed difference -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitFormalOrbit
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
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

theorem generator (x : Rˣ) : ∃ n : ℕ, s.2 ^ n = x := by
  have p : IsPrimitiveRoot (3:R) 42 := by
    apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
    intro n hn lt
    exact (by decide : ∀ i : Fin 42, 0 < i.val → (3:R)^i.val ≠ 1) ⟨n,lt⟩ hn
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

variable {m : ℕ} (hm : Good m)
variable {K : Type*} [Field K] {ι : E →+* K} (h : Base m ι) (F : Grid)

def pair (v : J m) : B := term h F v + term h F (flip v)

def weighted (v : J m) : B := coeff m v * pair h F v

def delta (i : Index m) : B := term h F (1,i) - term h F (jIndex,i)

include hm in
theorem flip_pair (v : J m) : weighted h F (flip v) = weighted h F v := by
  rw [weighted,weighted,pair,pair,coeff_flip hm,VariableR301UnitRealLift.flip_flip,add_comm]

variable {h F} (r : Lifted h F) (w : Scale h)
include hm r w

theorem rotate_pair (v : J m) : weighted h F (turn v) = weighted h F v := by
  have eq : pair h F (turn v) = k^m * pair h F v := by
    rw [pair,pair,flip_turn,VariableR301UnitFormalScale.scale hm r w,
      VariableR301UnitFormalScale.scale hm r w,mul_add]
  obtain ⟨t,ht⟩ := up_of_red (show red (pair h F v) = 0 from paired hm r w v)
  have factor : red (coeff m (turn v) * k^m) = red (coeff m v) := by
    rw [map_mul,map_pow,red_k,coeff_red,coeff_red,mul_comm]
    exact weight hm v.1 v.2
  rw [weighted,weighted,eq,←mul_assoc,←ht,mul_comm _ (up t),mul_comm (coeff m v),
    up_mul,up_mul,factor]

theorem turn_pow (n : ℕ) (d : Δ) (i : Index m) :
    term h F (s^n*d,i) = (k^m)^n * term h F (d,i) ∧
    weighted h F (s^n*d,i) = weighted h F (d,i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' s n,mul_assoc s,show (s*(s^n*d),i) = turn (s^n*d,i) from rfl,
      VariableR301UnitFormalScale.scale hm r w,rotate_pair hm r w,ih.1,ih.2,pow_succ' (k^m) n,mul_assoc]
    exact ⟨rfl,rfl⟩

theorem constant (d : Δ) (i : Index m) :
    weighted h F (d,i) = coeff m (1,i) * delta h F i := by
  have fixed : weighted h F (d,i) = weighted h F (1,i) := by
    obtain ⟨n,e⟩ := generate d
    have t := (turn_pow hm r w n 1 i).2
    rw [mul_one] at t
    rcases e with e|e
    · rwa [e]
    · rw [e,show (bar*s^n,i) = flip (s^n,i) from rfl,flip_pair hm,t]
  have t := (turn_pow hm r w 21 jIndex i).1
  rw [show s^21*jIndex = bar by decide,show (k^m)^21 = -1 by rcases hm with rfl|rfl <;> decide,neg_one_mul] at t
  rw [fixed,weighted,pair,delta,show flip (1,i) = (bar,i) by
    simp only [VariableR301UnitLocalData.flip,mul_one],t,sub_eq_add_neg]

#print axioms constant
end
end Proofs.Beal.VariableR301UnitFormalOrbit
