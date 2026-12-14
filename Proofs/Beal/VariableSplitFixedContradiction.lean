module

public import Proofs.Beal.VariableSplitLeadingRoot
import Mathlib.Tactic

/-! # An invariant preimage forces a fixed q-th root

Compare two principal relations and their transforms. After cancelling
the common ideal, the two products of functions differ by a unit.
Their leading ratios agree. The rotation factors from the multiplier
for the invariant class cancel independently at each branch.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFixedContradiction
open Polynomial VariableCover VariableLocalization VariableCyclic
  VariableSplitLeadingLaws VariableSplitLeadingRoot
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 8500

private theorem diagram {M : Type*} [CommMonoid M]
    {A B C D A' B' C' D' I J U V W : M}
    (row : A*J=B*(I*U)) (row' : A'*V=B'*(I*W))
    (col : C*V=D*J) (col' : C'*W=D'*U) :
    A'*B*(C'*D)*J=B'*A*(D'*C)*J := by
  calc
    _ = A'*B*C'*(D*J) := by ac_rfl
    _ = A'*B*C'*(C*V) := by rw [col]
    _ = B*C*C'*(A'*V) := by ac_rfl
    _ = B*C*C'*(B'*(I*W)) := by rw [row']
    _ = B*C*B'*I*(C'*W) := by ac_rfl
    _ = B*C*B'*I*(D'*U) := by rw [col']
    _ = B'*D'*C*(B*(I*U)) := by ac_rfl
    _ = B'*D'*C*(A*J) := by rw [row]
    _ = _ := by ac_rfl

variable {L : Type*} [Field L] [CharZero L] {q : ℕ} [NeZero q] [Fact (Odd q)]
  {d β : L} [IsDedekindDomain (Cover q d)] (hb : β^2=d) (ne : β ≠ 0)
  (r : L) (hr : IsPrimitiveRoot r q) (τ : L →+* L) (td : τ d=d) (tb : τ β=β)
  (tr : τ r=r)

local notation "R" => Cover q d
local notation "T" => coverMap q τ td
local notation "ρ" => rotation q d r (IsPrimitiveRoot.pow_eq_one hr)
local notation "turn" => turnIdeal d r hr
local notation "χ" => VariableSplitSigned.idealCharacter (d:=d) q ne

variable {a b c u : Cover q d} (I J : (Ideal (Cover q d))⁰)
  (fixed : (I:Ideal (Cover q d)).map (coverMap q τ td) = I)
  (row : Ideal.span {a} * (J:Ideal (Cover q d)) =
    Ideal.span {b} * ((I:Ideal (Cover q d)) * turnIdeal d r hr (J:Ideal (Cover q d))))
  (col : Ideal.span {c} * (J:Ideal (Cover q d)).map (coverMap q τ td) =
    Ideal.span {u} * (J:Ideal (Cover q d)))

include fixed row col tr in
omit [CharZero L] [Fact (Odd q)] in
theorem compare :
    Associated (T a*b*(ρ c*u)) (T b*a*(ρ u*c)) := by
  have row' := congrArg (Ideal.map T) row
  have col' := congrArg (Ideal.map (ρ).toRingHom) col
  have sq : (turn (J:Ideal R)).map T = turn ((J:Ideal R).map T) := by
    change ((J:Ideal R).map (ρ).toRingHom).map T = ((J:Ideal R).map T).map (ρ).toRingHom
    rw [Ideal.map_map,Ideal.map_map,rotation_square q τ td r hr.pow_eq_one r hr.pow_eq_one tr]
  rw [Ideal.map_mul,Ideal.map_mul,Ideal.map_mul,Ideal.map_span,Set.image_singleton,
    Ideal.map_span,Set.image_singleton,fixed,sq] at row'
  rw [Ideal.map_mul,Ideal.map_mul,Ideal.map_span,Set.image_singleton,
    Ideal.map_span,Set.image_singleton] at col'
  apply Ideal.span_singleton_eq_span_singleton.mp
  simp only [←Ideal.span_singleton_mul_span_singleton]
  apply mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero J)
  exact diagram row row' col col'

include fixed row col tr tb in
theorem invariant (na : a≠0) (nb : b≠0) (nc : c≠0) (nu : u≠0) :
    τ (ratio hb ne a/ratio hb ne b) = ratio hb ne a/ratio hb ne b := by
  have sa := (map_ne_zero_iff T (coverMap_injective q τ td)).mpr na
  have sb := (map_ne_zero_iff T (coverMap_injective q τ td)).mpr nb
  have rc := (map_ne_zero_iff ρ (ρ).injective).mpr nc
  have ru := (map_ne_zero_iff ρ (ρ).injective).mpr nu
  have eq := ratio_associated hb ne (mul_ne_zero (mul_ne_zero sa nb) (mul_ne_zero rc nu))
    (compare r hr τ td tr I J fixed row col)
  rw [ratio_mul _ _ (mul_ne_zero sa nb) (mul_ne_zero rc nu),
    ratio_mul _ _ (mul_ne_zero sb na) (mul_ne_zero ru nc),ratio_mul _ _ sa nb,
    ratio_mul _ _ sb na,ratio_mul _ _ rc nu,ratio_mul _ _ ru nc,
    cancellation hb ne r hr τ td tb J nc nu col,
    ratio_action hb ne τ td tb na,ratio_action hb ne τ td tb nb] at eq
  rw [map_div₀,div_eq_div_iff ((map_ne_zero τ).mpr (ratio_ne hb ne nb)) (ratio_ne hb ne nb),
    mul_comm (ratio hb ne a)]
  exact mul_right_cancel₀ (mul_ne_zero (ratio_ne hb ne ru) (ratio_ne hb ne nc)) eq

include fixed tr tb hb in
theorem fixed_root (Q : ClassGroup R)
    (pre : Q / rotateClass r hr.pow_eq_one Q = ClassGroup.mk0 I)
    (same : classMap q τ td Q = Q) :
    ∃ z : L, z^q = (χ I:L) ∧ τ z=z := by
  obtain ⟨J,rfl⟩ := ClassGroup.mk0_surjective Q
  rw [div_eq_iff_eq_mul,rotateClass,ClassGroup.map_mk0 (ρ).toRingHom (ρ).injective,
    ←map_mul] at pre
  rw [classMap,ClassGroup.map_mk0] at same
  obtain ⟨a,b,na,nb,row⟩ := ClassGroup.mk0_eq_mk0_iff.mp pre
  obtain ⟨c,u,nc,nu,col⟩ := ClassGroup.mk0_eq_mk0_iff.mp same
  exact ⟨_,root hb ne r hr I J na nb row,
    invariant hb ne r hr τ td tb tr I J fixed row col na nb nc nu⟩

#print axioms compare
#print axioms fixed_root
end
end Proofs.Beal.VariableSplitFixedContradiction
