module

public import Proofs.Beal.VariableSplitVirtualBase
public import Proofs.Beal.VariableSplitInflation
import Mathlib.Tactic

/-! # One signed difference for the axis and both infinity models

Take the rotation z ↦ z⁴. In the quadratic seventh-root character it
commutes with τ. If a signed solution vanishes at the two places
indexed by 1 and 4, the combination of its two conjugates gives a
solution for the same trace-zero target on all three branches.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitOne
open NumberField IsDedekindDomain VariableSplitVirtualBase VariableSplitInflation
open VariableExclusion (powerClass)
open VariableLocalization (powerMap)
open VariableCover
noncomputable section
set_option maxHeartbeats 900000

variable {L K : Type*} [Field L] [Field K] [NumberField L]

theorem rotated {x : Lˣ} (h : Away x) (R : L ≃+* L) (n : ℕ) :
    Away ((Units.map R.toMonoidHom x)^n / x) := by
  intro v hv
  obtain ⟨w,h7,hw⟩ := VariableSplitInertiaSeven.transport R v
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val]
  change (29:ℤ) ∣ WithZero.log (v.valuation L ((R (x:L))^n/(x:L)))
  have nz := (map_ne_zero_iff R R.injective).mpr x.ne_zero
  rw [map_div₀,WithZero.log_div ((v.valuation L).ne_zero_iff.mpr (pow_ne_zero n nz))
    ((v.valuation L).ne_zero_iff.mpr x.ne_zero),map_pow,WithZero.log_pow,hw,nsmul_eq_mul]
  exact dvd_sub (dvd_mul_of_dvd_right (h w (mt h7.mp hv)) _) (h v hv)

def target {G : Type*} [CommGroup G] (h₄ h₁ h₂ : G) : G :=
  h₄^4 * h₂^2 / h₁^6

theorem axis {G : Type*} [CommGroup G] (h₄ h₁ h₂ : G) :
    ((h₄/h₁)^2)^2 / (h₁/h₂)^2 = target h₄ h₁ h₂ := by
  unfold target
  rw [←pow_mul,div_pow,div_pow,div_div_eq_mul_div,div_mul_eq_mul_div,div_div,←pow_add]

theorem infinity {G : Type*} [CommGroup G] (h₄ h₁ h₂ c : G) :
    ((h₄^2/h₁)^2*c)^1 / ((h₁^2/h₂)^2*c) = target h₄ h₁ h₂ := by
  unfold target
  rw [pow_one,mul_div_mul_right_eq_div,div_pow,div_pow,←pow_mul,←pow_mul,div_div_eq_mul_div,
    div_mul_eq_mul_div,div_div,←pow_add]

def Detects (J S τ : L ≃+* L) (f : L →+* K) (d : PowerClasses 29 L) : Prop :=
  ∀ w : Lˣ, Away w →
    act J (powerClass 29 w) = (powerClass 29 w)⁻¹ →
    act S (powerClass 29 w) = powerClass 29 w ^ 13 →
    act τ (powerClass 29 w) / powerClass 29 w = d →
    powerMap 29 f (powerClass 29 w) ≠ 1

theorem transfer {J S τ R : L ≃+* L}
    (hj : Function.Commute J R) (hs : Function.Commute S R)
    (ht : Function.Commute τ R) {f : L →+* K}
    {h₄ h₁ h₂ : PowerClasses 29 L}
    (det : Detects J S τ f (target h₄ h₁ h₂)) {x : Lˣ} (hx : Away x)
    (nx : act J (powerClass 29 x) = (powerClass 29 x)⁻¹)
    (wx : act S (powerClass 29 x) = powerClass 29 x ^ 13)
    {y : PowerClasses 29 L}
    (eq : act τ (powerClass 29 x) / powerClass 29 x = y)
    (branch : (act R y = (h₄/h₁)^2 ∧ y = (h₁/h₂)^2) ∨
      ∃ c, act R y = (h₄^2/h₁)^2*c ∧ y = (h₁^2/h₂)^2*c)
    (one : powerMap 29 f (powerClass 29 x) = 1)
    (four : powerMap 29 f (act R (powerClass 29 x)) = 1) : False := by
  have goal : ∃ n : ℕ, (act R y)^n / y = target h₄ h₁ h₂ := by
    rcases branch with ⟨a,b⟩ | ⟨c,a,b⟩
    · exact ⟨2,by rw [a,b]; exact axis h₄ h₁ h₂⟩
    · exact ⟨1,by rw [a,b]; exact infinity h₄ h₁ h₂ c⟩
  obtain ⟨n,hn⟩ := goal
  have hc : powerClass 29 ((Units.map R.toMonoidHom x)^n / x) =
      (act R (powerClass 29 x))^n / powerClass 29 x := by
    rw [_root_.map_div,map_pow,component]
  apply det _ (rotated hx R n)
  · rw [hc,_root_.map_div,map_pow,commute J R hj,nx,map_inv,inv_pow]
    exact (inv_div' ((act R (powerClass 29 x))^n) (powerClass 29 x)).symm
  · rw [hc,_root_.map_div,map_pow,commute S R hs,wx,map_pow,pow_right_comm]
    exact (div_pow ((act R (powerClass 29 x))^n) (powerClass 29 x) 13).symm
  · rw [hc,_root_.map_div,map_pow,commute τ R ht,←hn,←eq,_root_.map_div,div_pow]
    rw [div_div_div_comm]
  · rw [hc,_root_.map_div,map_pow,four,one,one_pow,div_one]

theorem digits : (2*13-18:ZMod 29) = 8 ∧ (4*6-6*14+2*5:ZMod 29) = 8 ∧
    (18-10:ZMod 29) = 8 ∧ (9-1:ZMod 29) = 8 ∧ (-19*8:ZMod 29) ≠ 0 ∧
    (7^4:ZMod 29) = 23 ∧ (7^8:ZMod 29) = 7 := by decide

#print axioms rotated
#print axioms axis
#print axioms infinity
#print axioms transfer
#print axioms digits
end
end Proofs.Beal.VariableSplitOne
