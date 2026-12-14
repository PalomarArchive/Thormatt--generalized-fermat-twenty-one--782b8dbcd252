module

public import Proofs.Beal.VariableSplitDepthLocal
import Mathlib.Tactic

/-! # Interior and endpoint character restrictions from local depth

Only the two tame weights 0 and 26 can occur at a strictly interior
division. At the endpoint a trivial first class puts the deepest
root on the branch line. The exceptional global weight leaves at
least nineteen further local divisions.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDepthSpectrum
open VariableCover VariableLocalization VariableSplitTorsion VariableSplitStable
  VariableSplitThirdChain VariableSplitDepthLocal
noncomputable section
set_option maxHeartbeats 470000
set_option maxRecDepth 7500
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Odd 29) := ⟨by decide⟩

private theorem untwist {C : Type*} [CommGroup C] (x y : C) (m : ℕ) (a : ℤ)
    (eq : 1 / x^((-1:ℤ)^m) = y^a) : ∃ k : ℤ, x=y^k := by
  refine ⟨a * (-((-1:ℤ)^m)),?_⟩
  rw [zpow_mul,←eq,one_div,zpow_neg,inv_zpow,inv_inv,←zpow_mul,←sq,pow_right_comm]
  simp

theorem exceptional_gap {C : Type*} [CommGroup C] {x : C} (nx : x ≠ 1)
    (hx : x^29=1) {j m : ℕ} (hj : j < 28*m) (rel : (x^26)^(2^j:ℕ)=x) :
    j%28=9 ∧ j+19 ≤ 28*m := by
  have ord : orderOf x=29 := orderOf_eq_prime hx nx
  have fin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨29, by decide, hx⟩
  rw [←pow_mul] at rel
  have e : 26*2^j ≡ 1 [MOD 29] := by
    rw [←ord]
    exact fin.pow_eq_pow_iff_modEq.mp (rel.trans (pow_one x).symm)
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_ofNat,Nat.cast_one] at e
  have h : (2:ZMod 29)^j=(2:ZMod 29)^(j%28) :=
    pow_eq_pow_of_modEq (Nat.mod_modEq j 28).symm (by decide)
  rw [h] at e
  have table : ∀ n : Fin 28, 26*(2:ZMod 29)^n.val=1 → n.val=9 := by decide +kernel
  have hj' : j%28=9 := table ⟨_,Nat.mod_lt j (by decide)⟩ e
  exact ⟨hj',by omega⟩

variable {K : Type*} [Field K] [CharZero K] {d b : K} [IsDedekindDomain (Cover 29 d)]
    (r : K) (hr : IsPrimitiveRoot r 29) (hb : b^2=d) (ne : b≠0)

local notation "G" => ClassGroup (Cover 29 d)
local notation "χ" => VariableSplitSigned.signedCharacter 29 hb ne
local notation "ρ" => rotateClass (d:=d) r (IsPrimitiveRoot.pow_eq_one hr)
local notation "λ₀" => D ρ
local notation "T" => generator 29 b hb

theorem interior (σ : K →+* K) (P A : G) {j m : ℕ} (gap : j < 28*m)
    (root : λ₀^[j] P=A^(29^m:ℕ))
    (weights : ∀ X : G, λ₀^[j] X=1 →
      powerMap 29 σ (χ X)=χ X ∨ powerMap 29 σ (χ X)=χ X^22) :
    powerMap 29 σ (χ P)=χ P ∨ powerMap 29 σ (χ P)=χ P^22 := by
  obtain ⟨X,h,_⟩ := correction r hr hb ne P A gap.le root
  have e := weights _ h
  rw [_root_.map_div,VariableSplitDepthLocal.killed r hr hb ne _ (by omega),div_one] at e
  exact e

theorem endpoint (nz : χ T ≠ 1) (P A : G) {m : ℕ}
    (root : λ₀^[28*m] P=A^(29^m:ℕ)) (triv : χ P=1) :
    ∃ a : ℤ, χ A=(χ T)^a := by
  obtain ⟨X,h,e⟩ := correction r hr hb ne P A le_rfl root
  rw [Nat.sub_self,Function.iterate_zero_apply] at h
  obtain ⟨a,eq⟩ := fixed_power r hr hb ne _
    (VariableSplitThirdDichotomy.fixed r hr hb ne nz _ _ h)
  have eval := congrArg χ eq
  rw [_root_.map_div,triv,map_zpow,e] at eval
  exact untwist (χ A) (χ T) m a eval

#print axioms exceptional_gap
#print axioms interior
#print axioms endpoint
end
end Proofs.Beal.VariableSplitDepthSpectrum
