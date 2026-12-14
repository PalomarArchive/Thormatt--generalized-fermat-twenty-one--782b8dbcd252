module

public import Proofs.Beal.VariableSplitGlobalField
public import Proofs.Beal.VariableSplitAssembly
public import Proofs.Beal.VariableSplitDefectSign
public import Proofs.Beal.VariableSplitThirdChain
import Mathlib.Tactic

/-! # The global twist and its two signed branch ordinates

At conductor 203 the seventh root used for the real coefficient field
is z^29 = z. In particular the signed branch is exactly the one used
for the three unit evaluations in the second obstruction.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitGlobalCurve
open NumberField Polynomial VariableCover VariableRealFactor VariableCusp
open VariableR203OrbitUnits (E)
open VariableR203Kernel (hz)
open VariableSplitUnitAction (z)
open VariableSplitUnitBranches (β disc η)
open VariableAwayAssembly (real embed)
open VariableSplitGlobalField
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

local notation "i" => algebraMap k E

theorem ne (br : Branch) : β br ≠ 0 := by
  intro e
  have h : ((2*β br)⁻¹)^2 ≠ 0 := Units.ne_zero (η br)
  exact h (by rw [e];norm_num)

theorem good (br : Branch) : VariableSplitGoodAway.Good (β br) :=
  VariableSplitGoodAway.good E br

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} (hv : IsPrimitiveRoot v 7) (br : Branch)

abbrev d := VariableAwayJointDisk.curve E h hv br

omit [IsCMField B] in
theorem root_eq : embed E h hv v = z := by
  rw [embed,VariableAwayFields.embed_root]
  change z^29 = z
  exact (pow_eq_pow_of_modEq (by decide : 29 ≡ 1 [MOD 7]) hz.pow_eq_one).trans (pow_one _)

omit [IsCMField B] in
theorem tame_embed (y : B) : σ (embed E h hv y) = embed E h hv y := by
  have e : (σ.toRingHom.comp (embed E h hv)).toRatAlgHom = (embed E h hv).toRatAlgHom := by
    apply (hv.powerBasis ℚ).algHom_ext
    rw [hv.powerBasis_gen ℚ]
    change σ (embed E h hv v) = embed E h hv v
    rw [root_eq,tame_z]
  exact DFunLike.congr_fun e y

theorem tame_real (a : F B) : δ (real E h hv a) = real E h hv a := by
  apply (i).injective
  rw [apply_δ,VariableAwayAssembly.real_compat,tame_embed]

theorem sd : δ (d hv br) = d hv br := tame_real hv _

theorem beta_eq : VariableAwayJointDisk.beta E h hv br = β br := by
  have e : i (real E h hv (VariableSubstitution.D hv)) = disc := by
    rw [VariableAwayAssembly.real_compat,VariableSubstitution.map_D,map_sub,map_add,map_ofNat,
      map_inv₀,root_eq,disc]
  rw [VariableAwayJointDisk.beta,root_eq,VariableSplitUnitBranches.β]
  congr 1
  cases br <;> simp only [VariableAwayJointDisk.scalar,Branch.scale,map_div₀,map_pow,
    map_ofNat,map_natCast,map_mul,e]

theorem hb : (β br)^2 = i (d hv br) := by
  rw [←beta_eq hv]
  exact VariableAwayJointDisk.beta_square E h hv br

theorem nonzero : d hv br ≠ 0 := by
  intro e
  exact pow_ne_zero 2 (ne br) (by rw [hb hv,e,map_zero])

theorem nonsquare (y : k) : y^2 ≠ d hv br := by
  intro e
  have he : (i y)^2 = (β br)^2 := by rw [←map_pow,e,hb hv]
  have f : j (i y) = i y := fix y
  have b : j (β br) = -β br := VariableSplitDefectSign.beta_j br
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with eq|eq
  · rw [eq,b] at f
    exact ne br (CharZero.neg_eq_self_iff.mp f)
  · rw [eq,map_neg,b,neg_inj] at f
    exact ne br (CharZero.neg_eq_self_iff.mp f)

scoped instance irreducible : Fact (Irreducible (branchPoly (d hv br))) :=
  ⟨irreducible_X_pow_sub_C_of_prime (by decide) (nonsquare hv br)⟩

scoped instance dedekind : IsDedekindDomain (Cover 29 (d hv br)) :=
  cover_dedekind 29 (nonzero hv br)

theorem extended (L : Type*) [Field L] [CharZero L] [Algebra k L] :
    IsDedekindDomain (Cover 29 (algebraMap k L (d hv br))) :=
  cover_dedekind 29 ((_root_.map_ne_zero _).mpr (nonzero hv br))

scoped instance upstairs : IsDedekindDomain (Cover 29 (i (d hv br))) :=
  extended hv br E

abbrev charAt := signedCharacter 29 (β br) (hb hv br)
abbrev diff := VariableSplitThirdChain.D (rotateClass (d:=d hv br) r hr.pow_eq_one)

#print axioms beta_eq
#print axioms hb
#print axioms nonsquare
#print axioms tame_real
end
end Proofs.Beal.VariableSplitGlobalCurve
