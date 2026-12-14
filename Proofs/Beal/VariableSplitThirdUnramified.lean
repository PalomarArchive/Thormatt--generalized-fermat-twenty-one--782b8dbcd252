module

public import Proofs.Beal.VariableSplitThirdTruncated
import Mathlib.Tactic

/-! # A uniform nonpower test after unramified extension -/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdUnramified
open Polynomial VariableSplitThirdPair VariableSplitThirdData VariableWitt VariableAmbient VariableIntegral VariableSplitThirdNonpower
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {k : Type*} [Field k]

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable (L : Type*) [Field L] [Finite L] [CharP L 29]
local notation "M" => T 29 L
local notation "O" => order 29 L
local notation "ζ" => ξ 29 L
local notation "Z" => xiOrder 29 L
local notation "t" => VariableLocalMatrix.T 29 L
def includeOrder : O →+* M := (order 29 L).val.toRingHom
local notation "i" => includeOrder L

theorem reductions :
    reduce 29 L (N Z) = N (1+t) ∧ reduce 29 L (D Z) = D (1+t) := by
  rw [map_N,map_D,reduce_xi]
  exact ⟨rfl,rfl⟩

theorem units : N ζ ≠ 0 ∧ D ζ ≠ 0 := by
  have h := VariableSplitThirdTruncated.nzd (L:=L)
  have e := reductions L
  constructor
  · intro k
    have a : N Z = 0 := by
      apply Subtype.ext
      change i (N Z) = 0
      rw [map_N,show i Z=ζ from xi_val 29 L,k]
    exact h.1 (by rw [←e.1,a,map_zero])
  · intro k
    have a : D Z = 0 := by
      apply Subtype.ext
      change i (D Z) = 0
      rw [map_D,show i Z=ζ from xi_val 29 L,k]
    exact h.2 (by rw [←e.2,a,map_zero])

theorem forbid (z : M) : z^29 ≠ N ζ / D ζ := by
  intro e
  let y := z * D ζ
  let a : O := N Z * D Z^28
  have eq : y^29=i a := by
    dsimp only [y,a]
    rw [mul_pow,e,map_mul,map_pow,map_N,map_D,show i Z=ζ from xi_val 29 L,
      pow_succ (D ζ),mul_comm (D ζ ^ 28),←mul_assoc,div_mul_cancel₀ _ (units L).2]
  have hy : IsIntegral (W 29 L) y := by
    apply IsIntegral.of_pow (show 0<29 by decide)
    rw [eq]
    exact adjoin_le_integralClosure (xi_sub_integral 29 L) a.property
  let b : O := ⟨y,integral_in_order 29 L hy⟩
  have eb : b^29 = a := by
    apply Subtype.ext
    change i (b^29)=i a
    rw [map_pow]
    exact eq
  apply VariableSplitThirdTruncated.obstruction (reduce 29 L b)
  rw [←map_pow,eb,show a=N Z*D Z^28 from rfl,map_mul,map_pow,(reductions L).1,(reductions L).2]

theorem move (w : M) (hw : IsPrimitiveRoot w 29) : ∃ f : M →+* M, f w = ζ := by
  have h := ξ_primitive 29 L
  obtain ⟨n,hn,e⟩ := hw.eq_pow_of_pow_eq_one h.pow_eq_one
  have cop : n.Coprime 29 := by
    rw [Nat.coprime_comm,(show Nat.Prime 29 by decide).coprime_iff_not_dvd]
    intro dv
    have z : n=0 := Nat.eq_zero_of_dvd_of_lt dv hn
    rw [z,pow_zero] at e
    exact h.ne_one (by decide) e.symm
  let f : M →+* M := AdjoinRoot.lift (AdjoinRoot.of (phi 29 L)) (ζ^n) (by
    rw [eval₂_eq_eval_map]
    simp only [phi,map_cyclotomic]
    exact (h.pow_of_coprime n cop).isRoot_cyclotomic (by decide))
  have g : f ζ = ζ^n := AdjoinRoot.lift_root ..
  obtain ⟨j,_,ej⟩ := h.eq_pow_of_pow_eq_one hw.pow_eq_one
  refine ⟨f,?_⟩
  rw [←ej,map_pow,g,pow_right_comm,ej,e]

theorem obstruction (w : M) (hw : IsPrimitiveRoot w 29) :
    N w ≠ 0 ∧ D w ≠ 0 ∧ ∀ z : M, z^29 ≠ N w / D w := by
  obtain ⟨f,h⟩ := move L w hw
  rw [←map_ne_zero f (a:=N w),←map_ne_zero f (a:=D w)]
  rw [map_N,map_D,h]
  refine ⟨(units L).1,(units L).2,?_⟩
  intro z e
  apply forbid L (f z)
  rw [←map_pow,e,map_div₀,map_N,map_D,h]

#print axioms units
#print axioms forbid
#print axioms obstruction

end
end Proofs.Beal.VariableSplitThirdUnramified
