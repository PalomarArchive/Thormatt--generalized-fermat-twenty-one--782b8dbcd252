module

public import Proofs.Beal.VariableSplitTameDouble
import Mathlib.Tactic

/-! # Local restrictions at an arbitrary good split branch -/

@[expose] public section
namespace Proofs.Beal.VariableSplitTameLocal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableSplitTorsion VariableSplitStable
  VariableSplitThirdChain VariableSplitTameDouble
variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]

private theorem untwist {C : Type*} [CommGroup C] (x y : C) (m : ℕ) (a : ℤ)
    (eq : 1 / x^((-1:ℤ)^m) = y^a) : ∃ k : ℤ, x=y^k := by
  refine ⟨a * (-((-1:ℤ)^m)),?_⟩
  rw [zpow_mul,←eq,one_div,zpow_neg,inv_zpow,inv_inv,←zpow_mul,←sq,pow_right_comm]
  simp

variable {K : Type*} [Field K] [CharZero K] {d b : K} [IsDedekindDomain (Cover q d)]
    (r : K) (hr : IsPrimitiveRoot r q) (hb : b^2=d) (ne : b≠0)

local notation "G" => ClassGroup (Cover q d)
local notation "χ" => VariableSplitSigned.signedCharacter q hb ne
local notation "ρ" => rotateClass (d:=d) r (IsPrimitiveRoot.pow_eq_one hr)
local notation "λ₀" => D ρ
local notation "T" => generator q b hb


theorem interior (nz : χ T ≠ 1) (P A : G) {j m : ℕ} (gap : j < (q-1)*m)
    (root : λ₀^[j] P=A^(q^m:ℕ)) : ∃ a : ℤ, χ P=(χ T)^a := by
  obtain ⟨X,h,_⟩ := correction r hr hb ne P A gap.le root
  obtain ⟨a,e⟩ := fixed_power r hr hb ne _ (fixed r hr hb ne nz j _ h)
  have eq := congrArg χ e
  rw [map_div,killed r hr hb ne _ (by omega),div_one,map_zpow] at eq
  exact ⟨a,eq⟩

theorem invariant_value (σ : K →+* K) (sb : σ b=b) : powerMap q σ (χ T) = χ T := by
  obtain ⟨v,hv,e⟩ := signed_generator (q:=q) hb ne
  have fixed : Units.map σ.toMonoidHom v = v := by
    apply Units.ext
    change σ (v:K) = _
    rw [hv,map_neg,map_inv₀,map_pow,map_mul,map_ofNat,sb]
  rw [e]
  exact congrArg (QuotientGroup.mk' (powers q K)) fixed

theorem fixed_local (σ : K →+* K) (sb : σ b=b) (nz : χ T ≠ 1) (P A : G)
    {j m : ℕ} (gap : j < (q-1)*m) (root : λ₀^[j] P=A^(q^m:ℕ)) :
    powerMap q σ (χ P) = χ P := by
  obtain ⟨a,e⟩ := interior r hr hb ne nz P A gap root
  rw [e,map_zpow,invariant_value hb ne σ sb]

theorem endpoint (nz : χ T ≠ 1) (P A : G) {m : ℕ}
    (root : λ₀^[(q-1)*m] P=A^(q^m:ℕ)) (triv : χ P=1) :
    ∃ a : ℤ, χ A=(χ T)^a := by
  obtain ⟨X,h,e⟩ := correction r hr hb ne P A le_rfl root
  rw [Nat.sub_self,Function.iterate_zero_apply] at h
  obtain ⟨a,eq⟩ := fixed_power r hr hb ne _
    (fixed r hr hb ne nz _ _ h)
  have eval := congrArg χ eq
  rw [_root_.map_div,triv,map_zpow,e] at eval
  exact untwist (χ A) (χ T) m a eval

#print axioms interior
#print axioms fixed_local
#print axioms endpoint

end
end Proofs.Beal.VariableSplitTameLocal
