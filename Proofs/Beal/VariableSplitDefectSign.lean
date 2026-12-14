module

public import Proofs.Beal.VariableSplitPreimageDefect
public import Proofs.Beal.VariableSplitGoodAway
import Mathlib.Tactic

/-! # Inversion of the signed class modulo the branch line

The involution fixes ξ, hence commutes with 1 − rotation. Any two
preimages have quotient in the branch subgroup. Reversing the branch
used in evaluation inverts the resulting power class.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDefectSign
open VariableCover VariableLocalization VariableSplitCoverAction
  VariableSplitUnitAction VariableSplitUnitBranches VariableR203OrbitUnits
  VariableR203Kernel VariableSplitInflation VariableCusp VariableSplitSection
noncomputable section
set_option maxHeartbeats 640000
set_option maxRecDepth 7500

section Abstract
variable {L : Type*} [Field L] [CharZero L] {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {d a : L} [IsDedekindDomain (Cover q d)] (ha : a^2=d) (ne : a ≠ 0)
local notation "χ" => VariableSplitSigned.signedCharacter q ha ne

theorem negative (r : L) (hr : IsPrimitiveRoot r q) (J : L →+* L)
    (jd : J d=d) (jr : J r=r) (ja : J a= -a) (v : Lˣ) (hv : (v:L)=((2*a)⁻¹)^2)
    (Q : ClassGroup (Cover q d))
    (fixed : classMap q J jd (Q / rotateClass r hr.pow_eq_one Q) =
      Q / rotateClass r hr.pow_eq_one Q) :
    ∃ m : ℤ, χ Q * powerMap q J (χ Q) = (QuotientGroup.mk' (powers q L) v)^m := by
  obtain ⟨m,hm⟩ := VariableSplitBranchDefect.relation r hr ha ne J jd jr Q fixed
  have h := congrArg χ hm
  rw [_root_.map_div,map_zpow,VariableSplitBranchDefect.value ha ne v hv] at h
  refine ⟨-m,?_⟩
  rw [←VariableSplitCoverAction.signed_character_map q J jd ne (neg_ne_zero.mpr ne)
      ja ha ((neg_sq a).trans ha),signed_neg q ne ha,←div_eq_mul_inv,←inv_div,h]
  exact (zpow_neg (QuotientGroup.mk' (powers q L) v : PowerClasses q L) m).symm

end Abstract

theorem beta_s (br : Branch) : b s (β br) = β br := by
  have zs : b s z=z := by rw [b_z,ite_eq_left (by decide)]
  have e : b s disc=disc := by rw [disc,map_sub,map_ofNat,map_add,map_inv₀,zs]
  rw [β,map_mul,map_div₀,map_add,map_sub,map_one,zs]
  congr 1
  cases br <;> simp only [Branch.scale,map_mul,map_pow,map_ofNat,map_natCast,map_div₀,e]

theorem beta_j (br : Branch) : b jIndex (β br) = -β br := by
  have zj : b jIndex z=z⁻¹ := by rw [b_z,ite_eq_right (by decide)]
  have e : b jIndex disc=disc := by rw [disc,map_sub,map_ofNat,map_add,map_inv₀,zj,inv_inv,add_comm]
  have h : b jIndex (br.scale 7 29 disc)=br.scale 7 29 disc := by
    cases br <;> simp only [Branch.scale,map_mul,map_pow,map_ofNat,map_natCast,map_div₀,e]
  rw [β,map_mul,h,map_div₀,map_add,map_sub,map_one,zj,←mul_neg]
  congr 1
  have nz : z ≠ 0 := hz.ne_zero (by decide)
  have nn : 1-z⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa using (show z ≠ 1 from hz.ne_one (by decide)))
  rw [←neg_div,div_eq_div_iff nn minus_ne]
  linear_combination -2 * (mul_inv_cancel₀ nz)

theorem xi_j : b jIndex ξ = ξ := by
  rw [b_ξ,show jIndex.2.val.val=1 from rfl,pow_one]

theorem eta_s {L : Type} [Field L] [NumberField L] [Algebra E L] {S : Gal(L/ℚ)}
    (ext : Extends (b s) S) (br : Branch) :
    act S.toRingEquiv (cl L (η br)) = cl L (η br) := by
  apply congrArg (VariableExclusion.powerClass 29)
  apply Units.ext
  exact (ext (η br:E)).trans (congrArg (algebraMap E L)
    (show b s (((2 * β br)⁻¹)^2)=_ by rw [map_pow,map_inv₀,map_mul,map_ofNat,beta_s];rfl))

#print axioms negative
#print axioms beta_j
#print axioms eta_s
end
end Proofs.Beal.VariableSplitDefectSign
