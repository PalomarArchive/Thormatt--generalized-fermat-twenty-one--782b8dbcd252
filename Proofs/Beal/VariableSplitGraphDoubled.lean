module

public import Proofs.Beal.VariableSplitGraphScale
public import Proofs.Beal.VariableSplitGraphStep
public import Proofs.Beal.VariableSplitThirdTransport
import Mathlib.Tactic

/-! # The two graph identities give division over any locally trivial twist -/

@[expose] public section
namespace Proofs.Beal.VariableSplitGraphDoubled
open Polynomial VariableSplitThirdPair VariableSplitThirdData VariableCover VariableSplitGraphRotation VariableSplitGraphScale VariableSplitThirdRelations
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {k : Type*} [Field k]

variable [CharZero k] {d β c w : k} {u v l t a b : k[X]}

theorem scaled_nonzero (hb : β ≠ 0) (hc : c^29=(2*β)^2) : c ≠ 0 :=
  fun e => (pow_ne_zero 2 (mul_ne_zero two_ne_zero hb)) (hc.symm.trans (by simp [e]))

variable [IsDedekindDomain (Cover 29 d)]

def point (d β c : k) [IsDedekindDomain (Cover 29 d)] (u v : k[X]) :=
  cl 29 d (S c⁻¹ u) (C β*S c⁻¹ v)

local notation "W" => C (w^14)*rescale w⁻¹ u

omit [CharZero k] in
theorem rotation (hw : IsPrimitiveRoot w 29) (u v : k[X]) :
    rotateClass w⁻¹ hw.inv.pow_eq_one (point d β c u v) =
      point d β c (C (w^14)*rescale w⁻¹ u) (rescale w⁻¹ v) := by
  rw [point,point,rotate _ (pow_ne_zero 14 (hw.ne_zero (by decide)))]
  change cl 29 d (C (w^14)*S w⁻¹ (S c⁻¹ u)) (S w⁻¹ (C β*S c⁻¹ v)) =
    cl 29 d (S c⁻¹ (C (w^14)*S w⁻¹ u)) (C β*S c⁻¹ (S w⁻¹ v))
  rw [map_mul,map_mul,base,base,commute w⁻¹ c⁻¹ u,commute w⁻¹ c⁻¹ v]

theorem step (hβ : β^2=d) (hb : β ≠ 0) (hc : c^29=(2*β)^2)
    (hw : IsPrimitiveRoot w 29) {s : ℤ} (hs : (s:k) ≠ 0)
    (p : Step w s l t u v a b) (q : l ∣ t^2-(4*X^29+1))
    (cop : VariableSplitThirdTransport.Pairwise w u l)
    (nu : u≠0) (nl : l≠0) :
    point d β c u v / rotateClass w⁻¹ hw.inv.pow_eq_one (point d β c u v) =
      point d β c l t := by
  have nc := inv_ne_zero (scaled_nonzero hb hc)
  have nw : W ≠ 0 := mul_ne_zero
    (C_ne_zero.mpr (pow_ne_zero _ (hw.ne_zero (by decide))))
    (preserved (inv_ne_zero (hw.ne_zero (by decide))) nu)
  let f := S c⁻¹
  let B := C β⁻¹*f b
  have ord (r : k[X]) : B*(C β*f r) = f (b*r) := by
    rw [map_mul,show B=C β⁻¹*f b from rfl,mul_mul_mul_comm,←map_mul,inv_mul_cancel₀ hb,map_one,one_mul]
  obtain ⟨hw₁,hw₂,hw₃⟩ := cop
  rw [rotation hw,point,point,point]
  apply VariableSplitGraphStep.relation (curve hβ hb hc p.curve) (curve hβ hb hc (spin hw p.curve))
    (curve hβ hb hc q) (a:=f a) (b:=B) _ _ _ (hw₁.map f) (hw₂.map f) (hw₃.map f)
    (mul_ne_zero (mul_ne_zero (preserved nc nu) (preserved nc nw)) (preserved nc nl))
    (mul_ne_zero (show (4:k)≠0 by norm_num) hs)
  · rw [←twisted hβ hb hc]
    have e : C d*B^2 = (f b)^2 := by
      rw [←hβ,show B=C β⁻¹*f b from rfl,mul_pow,←mul_assoc,←map_pow,←map_mul,
        ←mul_pow,mul_inv_cancel₀ hb,one_pow,map_one,one_mul]
    have h := congrArg f p.norm
    rw [map_sub,map_pow,map_mul,map_pow,map_mul,map_mul,map_mul,map_mul,map_ofNat,
      show f (s:k[X])=C (s:k) by rw [map_intCast,map_intCast]] at h
    rw [mul_right_comm (C d),e,mul_comm ((f b)^2),h,map_mul C,map_ofNat C]
    dsimp only [f]
    ring
  · rw [ord,←map_add]
    exact map_dvd f p.direct
  · rw [ord,←map_sub]
    exact map_dvd f p.rotated
  · rw [ord,←map_sub]
    exact map_dvd f p.previous

#print axioms rotation
#print axioms step

end
end Proofs.Beal.VariableSplitGraphDoubled
