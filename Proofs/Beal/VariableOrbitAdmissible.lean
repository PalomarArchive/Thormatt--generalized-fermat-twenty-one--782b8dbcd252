module

public import Proofs.Beal.VariableOrbitSevenVirtual
public import Proofs.Beal.VariableSplitTameCriterion
import Mathlib.Tactic

/-! # Exact inversion and removal of a branch-line correction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitAdmissible
open NumberField IsDedekindDomain VariableCover VariableLocalization VariableCusp
open VariableOrbitSevenVirtual VariableSplitTameSign
open VariableExclusion (powerClass Admissible)
open VariableKernel (classes_exponent)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [ho : Fact (Odd q)] {E : Type*} [Field E]

theorem halves (x : PowerClasses q E) : (x*x)^((q+1)/2) = x := by
  have h : 2*((q+1)/2)=q+1 := by obtain ⟨k,hk⟩ := ho.out; omega
  rw [←sq,←pow_mul,h,pow_succ,classes_exponent]
  exact one_mul x

/-- The relative quotient is inverted exactly, and division by two in
the exponent recovers the original power class. -/
theorem inverted (j : E ≃+* E) (hj : Function.Involutive j)
    {x : PowerClasses q E} (sign : powerMap q j.toRingHom x=x⁻¹) :
    ∃ y : Eˣ, j (y:E)=(y:E)⁻¹ ∧ powerClass q y=x := by
  obtain ⟨w,hw⟩ := QuotientGroup.mk'_surjective (powers q E) x
  let u := Units.map j.toMonoidHom w
  refine ⟨(w/u)^((q+1)/2),?_,?_⟩
  · rw [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,map_pow,map_div₀,
      show (u:E)=j (w:E) from rfl,hj,←inv_pow,inv_div]
  · have e : powerClass q u=powerMap q j.toRingHom (powerClass q w) := rfl
    rw [map_pow,_root_.map_div (powerClass q) w u,e,hw,sign,div_inv_eq_mul,halves]

variable [NumberField E]

omit ho in
theorem virtual_div {z : E} {x : PowerClasses q E} (h : Virtual q z x)
    {v : Eˣ} (hv : (v:E)=(z⁻¹)^2) (k : ℤ) :
    Virtual q z (x / powerClass q v ^ k) := by
  obtain ⟨y,hy,good⟩ := h
  refine ⟨y/v^k,by rw [_root_.map_div,map_zpow,hy],?_⟩
  intro p hp
  rw [Units.val_div_eq_div_val,map_div₀,WithZero.log_div
    ((p.valuation E).ne_zero_iff.mpr y.ne_zero)
    ((p.valuation E).ne_zero_iff.mpr (v^k).ne_zero)]
  apply dvd_sub (good p hp)
  obtain ⟨γ,e⟩ := hp
  rw [Units.val_zpow_eq_zpow_val,hv,map_zpow₀,map_pow,map_inv₀,e,WithZero.log_zpow,
    WithZero.log_pow,WithZero.log_inv,WithZero.log_pow,zsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_right _ _)) _) _

/-- The sign defect on the second obstruction is removed by a power of
the branch value, preserving virtuality. The correcting exponent uses
only the original sign relation. -/
theorem center {β : E} {J : E →+* E} (jb : J β = -β)
    {v : Eˣ} (hv : (v:E)=((2*β)⁻¹)^2) {x : PowerClasses q E}
    (good : Good q β J (powerClass q v) x) :
    ∃ k : ℤ, VariableSplitTameCriterion.Admissible q β J (x / powerClass q v ^ k) := by
  obtain ⟨virt,m,eq⟩ := good
  let k := m * (↑((q+1)/2:ℕ):ℤ)
  let η := powerClass q v
  have fix : powerMap q J η=η := by
    change powerClass q (Units.map J.toMonoidHom v)=powerClass q v
    apply congrArg (powerClass q)
    apply Units.ext
    change J (v:E)=(v:E)
    rw [hv,map_pow,map_inv₀,map_mul,map_ofNat,jb,mul_neg,inv_neg,neg_sq]
  have double : η^k*η^k=η^m := by
    unfold k
    rw [zpow_mul η,zpow_natCast (η^m)]
    exact (mul_pow (η^m) (η^m) ((q+1)/2)).symm.trans (halves (η^m))
  refine ⟨k,virtual_div virt hv k,?_⟩
  change powerMap q J (x/η^k)=(x/η^k)⁻¹
  apply eq_inv_of_mul_eq_one_left
  rw [_root_.map_div,map_zpow,fix,div_mul_div_comm,mul_comm _ x,eq,double,div_self']

variable {p : ℕ} [Fact p.Prime] [NeZero q] [IsCyclotomicExtension {p*q} ℚ E]

theorem representative {w ξ : E} (odd : Odd p) (hw : IsPrimitiveRoot w p) (hξ : IsPrimitiveRoot ξ q)
    (j : E ≃+* E) (hj : Function.Involutive j) (fix : j ξ=ξ) (br : Branch)
    {x : PowerClasses q E} (h : VariableSplitTameCriterion.Admissible q (beta p q w br) j.toRingHom x) :
    ∃ y : Eˣ, Admissible q j y ∧ powerClass q y=x := by
  obtain ⟨y,inv,eq⟩ := inverted j hj h.2
  exact ⟨y,⟨inv,orders odd hw hξ j fix br h.1 eq inv⟩,eq⟩

#print axioms inverted
#print axioms center
#print axioms representative

end
end Proofs.Beal.VariableOrbitAdmissible
