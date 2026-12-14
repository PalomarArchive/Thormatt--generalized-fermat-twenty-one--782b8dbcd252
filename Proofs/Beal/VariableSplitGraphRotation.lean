module

public import Proofs.Beal.VariableSplitGraphProduct
public import Proofs.Beal.VariableSplitThirdPair
import Mathlib.Tactic

/-! # Scaling the abscissa on graph ideals -/

@[expose] public section
namespace Proofs.Beal.VariableSplitGraphRotation
open Polynomial VariableCover VariableMumford VariableSplitThirdPair
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000
variable {k : Type*} [Field k] {N : ℕ} {d : k}
local notation "ev" => atX N d
local notation "G" => graph N d
local notation "Y" => y N d
local notation "D" => branchPolynomial N (-d)

variable [NeZero N] {z : k} (hz : z^N=1)

omit [NeZero N] in
theorem const (c : k) : ev (C c) = constMap N d c := eval₂_C ..
omit [NeZero N] in
theorem var : ev X = x N d := eval₂_X ..

omit [NeZero N] in
theorem eval (p : k[X]) :
    scaleHom N d z hz (ev p) = ev (rescale z p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq]
    simp only [rescale,add_comp,map_add]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial,rescale,mul_comp,pow_comp,C_comp,X_comp,
      map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,const,const,var,scale_x]
    change scaleHom N d z hz ((algebraMap k[X] _) (C c)) * _ = _
    rw [AlgHom.commutes]
    rfl

theorem turn (u v : k[X]) :
    (G u v).map (rotation N d z hz).toRingHom = G (rescale z u) (rescale z v) := by
  rw [graph_span,graph_span,Ideal.map_span,Set.image_pair]
  change Ideal.span {scaleHom N d z hz (ev u),scaleHom N d z hz (Y-ev v)} = _
  rw [map_sub,eval hz,eval hz,show scaleHom N d z hz Y=Y from AlgHom.commutes _ X]

omit [NeZero N] in
theorem adjust {c : k} (hc : c ≠ 0) (u v : k[X]) :
    G (C c*u) v = G u v := by
  rw [graph_span,graph_span,map_mul,Ideal.span_insert,Ideal.span_insert,
    Ideal.span_singleton_mul_left_unit (((isUnit_iff_ne_zero.mpr hc).map C).map ev)]

variable [IsDedekindDomain (Cover N d)]

def cl (N : ℕ) (d : k) [IsDedekindDomain (Cover N d)] (u v : k[X]) :=
  ClassGroup.mk0 (graphIdeal N d u v)

theorem rotate {c : k} (hc : c ≠ 0) (u v : k[X]) :
    rotateClass z hz (cl N d u v) = cl N d (C c * rescale z u) (rescale z v) := by
  rw [rotateClass,cl,cl,ClassGroup.map_mk0 (rotation N d z hz).toRingHom
    (rotation N d z hz).injective _]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change (G u v).map (rotation N d z hz).toRingHom = _
  exact (turn hz u v).trans (adjust hc _ _).symm

#print axioms turn
#print axioms rotate

end
end Proofs.Beal.VariableSplitGraphRotation
