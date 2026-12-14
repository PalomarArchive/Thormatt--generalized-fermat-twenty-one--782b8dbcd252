module

public import Proofs.Beal.VariableSplitGraphRotation
public import Proofs.Beal.VariableSplitThirdRelations
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic

/-! # Transport graph equations to any twist with trivial local branch character -/

@[expose] public section
namespace Proofs.Beal.VariableSplitGraphScale
open Polynomial VariableSplitThirdPair VariableSplitThirdData VariableCover
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {k : Type*} [Field k]

def S (z : k) := compRingHom (C z * X)

theorem base (c x : k) : S c (C x) = C x := C_comp
theorem var (c : k) : S c X = C c * X := X_comp

theorem commute (a b : k) (p : k[X]) : S a (S b p)=S b (S a p) := by
  simp only [S,coe_compRingHom_apply,comp_assoc,mul_comp,C_comp,X_comp]
  rw [mul_left_comm]

theorem faithful {c : k} (hc : c ≠ 0) (p : k[X]) : S c⁻¹ (S c p) = p := by
  simp only [S,coe_compRingHom_apply,comp_assoc,mul_comp,C_comp,X_comp]
  rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,one_mul,comp_X]

theorem preserved {c : k} (hc : c ≠ 0) {p : k[X]} (hp : p≠0) : S c p ≠ 0 := by
  intro e
  apply hp
  rw [←faithful hc p,e,map_zero]

theorem normalized [CharZero k] {c : k} (hc : c ≠ 0) (p : k[X]) :
    scaleRoots p c = C (c^p.natDegree)*S c⁻¹ p := by
  apply Polynomial.funext
  intro r
  obtain ⟨x,rfl⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp (isUnit_iff_ne_zero.mpr hc)).2 r
  rw [scaleRoots_eval_mul,eval_mul,eval_C,S,coe_compRingHom_apply,eval_comp,eval_mul,
    eval_C,eval_X,inv_mul_cancel_left₀ hc]

variable {β d c w : k} {u v : k[X]}

variable [CharZero k]

theorem twisted (hβ : β^2=d) (hb : β ≠ 0) (hc : c^29=(2*β)^2) :
    C d*S c⁻¹ (4*X^29+1) = branchPolynomial 29 (-d) := by
  have cut : d*4*(c⁻¹)^29 = 1 := by
    rw [inv_pow,hc,←hβ,show β^2*4=(2*β)^2 by ring]
    exact mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero two_ne_zero hb))
  rw [branchPolynomial,map_neg,map_add,map_mul,map_pow,map_ofNat,map_one,var,mul_pow,
    sub_neg_eq_add,mul_add,mul_one,←mul_assoc,←mul_assoc,
    ←show C (4:k)=(4:k[X]) from map_ofNat C 4,←map_pow,←map_mul,←map_mul,cut,map_one,one_mul]

theorem curve (hβ : β^2=d) (hb : β ≠ 0) (hc : c^29=(2*β)^2)
    (p : u ∣ v^2-(4*X^29+1)) :
    S c⁻¹ u ∣ branchPolynomial 29 (-d)-(C β*S c⁻¹ v)^2 := by
  rw [←twisted hβ hb hc,mul_pow,←map_pow,hβ,←mul_sub,←map_pow,←map_sub]
  exact dvd_mul_of_dvd_right (map_dvd _ (dvd_sub_comm.mp p)) _

omit [CharZero k] in
theorem spin (hw : IsPrimitiveRoot w 29)
    (p : u ∣ v^2-(4*X^29+1)) :
    C (w^14)*rescale w⁻¹ u ∣ (rescale w⁻¹ v)^2-(4*X^29+1) := by
  have turn := map_dvd (S w⁻¹) p
  rw [map_sub,map_pow,map_add,map_mul,map_ofNat,map_one,map_pow,var,mul_pow,
    ←map_pow C w⁻¹,inv_pow,hw.pow_eq_one,inv_one,map_one,one_mul] at turn
  have hu : IsUnit (C (w^14)) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (hw.ne_zero (by decide)) : w^14 ≠ 0)).map C
  exact (mul_dvd_mul hu.dvd (dvd_refl (rescale w⁻¹ u)) |>.trans
    (by rw [one_mul];exact turn))

#print axioms normalized
#print axioms curve
#print axioms spin

end
end Proofs.Beal.VariableSplitGraphScale
