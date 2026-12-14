module

public import Proofs.Beal.VariableSplitCoverAction
import Mathlib.Tactic

/-! # The Kummer defect of a preimage

Only a nonzero exponent modulo q is needed. This lets us normalize
by the actual defect without choosing a sign for the identification of
divisor classes with the Jacobian.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitBranchDefect
open VariableCover VariableLocalization VariableSplitCoverAction
  VariableSplitStable VariableSplitTorsion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

variable {L : Type*} [Field L] [CharZero L] {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {d β : L} [IsDedekindDomain (Cover q d)] (r : L) (hr : IsPrimitiveRoot r q)
  (hb : β^2=d) (ne : β ≠ 0)

local notation "χ" => VariableSplitSigned.signedCharacter q hb ne
local notation "T" => generator q β hb
local notation "π" => QuotientGroup.mk' (powers q L)

theorem value (η : Lˣ) (he : (η:L) = ((2*β)⁻¹)^2) : χ T = π η := by
  obtain ⟨z,hz,e⟩ := signed_generator (q:=q) hb ne
  have eq : z = (-1:Lˣ)^q*η := by
    apply Units.ext
    rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
      (Fact.out : Odd q).neg_one_pow,neg_one_mul,he,hz,inv_pow]
  rw [e,eq,map_mul,map_pow,VariableKernel.classes_exponent]
  exact one_mul (π η : PowerClasses q L)

variable (τ : L →+* L) (td : τ d=d) (tr : τ r=r)

local notation "t" => classMap q τ td

include tr hr ne in
theorem relation (Q : ClassGroup (Cover q d))
    (fixed : t (Q / rotateClass r hr.pow_eq_one Q) = Q / rotateClass r hr.pow_eq_one Q) :
    ∃ n : ℤ, t Q / Q = T^n := by
  apply fixed_power r hr hb ne
  rw [_root_.map_div,rotate_commutes q τ td r hr.pow_eq_one r hr.pow_eq_one tr] at fixed
  rw [_root_.map_div]
  exact (div_eq_div_iff_div_eq_div.mp fixed).symm

include tr hr in
theorem nonzero (tb : τ β=β) (η : Lˣ) (he : (η:L) = ((2*β)⁻¹)^2)
    (Q : ClassGroup (Cover q d))
    (fixed : t (Q / rotateClass r hr.pow_eq_one Q) = Q / rotateClass r hr.pow_eq_one Q)
    (move : t Q ≠ Q) :
    ∃ n : ℤ, ¬ (q:ℤ) ∣ n ∧ t Q / Q = T^n ∧ powerMap q τ (χ Q) / χ Q = (π η)^n := by
  obtain ⟨n,e⟩ := relation r hr hb ne τ td tr Q fixed
  refine ⟨n,?_,e,?_⟩
  · rintro ⟨a,ha⟩
    apply move
    rw [←div_eq_one,e,ha,zpow_mul,zpow_natCast,killed r hr hb,one_zpow]
  · have z := congrArg χ e
    rw [_root_.map_div,map_zpow,value hb ne η he] at z
    rw [←VariableSplitCoverAction.signed_character_map q τ td ne ne tb hb hb Q]
    exact z

#print axioms value
#print axioms relation
#print axioms nonzero
end
end Proofs.Beal.VariableSplitBranchDefect
