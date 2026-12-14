module

public import Proofs.Beal.VariableR301GlobalField
public import Proofs.Beal.VariableAwayJointDisk
public import Proofs.Beal.VariableSplitThirdChain
import Mathlib.Tactic

/-! # The cover over the fixed field of the involution at conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301GlobalCurve
open NumberField Polynomial VariableCover VariableRealFactor VariableCusp
open VariableOrbitUnits (E)
open VariableR301Admissible (z hz β disc ne)
open VariableAwayAssembly (real embed)
open VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local notation "K" => E 301
local notation "i" => algebraMap k K

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {7} ℚ B]
    [IsCMField B] {v : B} (hv : IsPrimitiveRoot v 7) (br : Branch)

abbrev d := VariableAwayJointDisk.curve K h hv br

omit [IsCMField B] in
theorem root_eq : embed K h hv v = z := by
  rw [embed,VariableAwayFields.embed_root]
  change z^43=z
  exact (pow_eq_pow_of_modEq (by decide : 43 ≡ 1 [MOD 7]) hz.pow_eq_one).trans (pow_one _)

omit [IsCMField B] in
theorem tame_embed (y : B) : σ (embed K h hv y)=embed K h hv y := by
  have eq : (σ.toRingHom.comp (embed K h hv)).toRatAlgHom = (embed K h hv).toRatAlgHom := by
    apply (hv.powerBasis ℚ).algHom_ext
    rw [hv.powerBasis_gen ℚ]
    change σ (embed K h hv v)=embed K h hv v
    rw [root_eq,tame_z]
  exact DFunLike.congr_fun eq y

theorem tame_real (a : F B) : δ (real K h hv a)=real K h hv a := by
  apply (i).injective
  rw [apply_δ,VariableAwayAssembly.real_compat,tame_embed]

theorem sd : δ (d hv br)=d hv br := tame_real hv _

/-- All three scales give the signed ordinate used by the arithmetic
admissibility test. -/
theorem beta_eq : VariableAwayJointDisk.beta K h hv br=β br := by
  have e : i (real K h hv (VariableSubstitution.D hv))=disc := by
    rw [VariableAwayAssembly.real_compat,VariableSubstitution.map_D,map_sub,map_add,map_ofNat,
      map_inv₀,root_eq,disc]
  rw [VariableAwayJointDisk.beta,root_eq,VariableR301Admissible.β]
  congr 1
  cases br <;> simp only [VariableAwayJointDisk.scalar,Branch.scale,map_div₀,map_pow,
    map_ofNat,map_natCast,map_mul,e]

theorem hb : (β br)^2=i (d hv br) := by
  rw [←beta_eq hv]
  exact VariableAwayJointDisk.beta_square K h hv br

theorem nonzero : d hv br≠0 := by
  intro eq
  exact pow_ne_zero 2 (ne br) (by rw [hb hv,eq,map_zero])

theorem nonsquare (y : k) : y^2≠d hv br := by
  intro eq
  have he : (i y)^2=(β br)^2 := by rw [←map_pow,eq,hb hv]
  have f : j (i y)=i y := fix y
  have b : j (β br) = -β br := VariableR301Admissible.jb hj br
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with u|u
  · rw [u,b] at f
    exact ne br (CharZero.neg_eq_self_iff.mp f)
  · rw [u,map_neg,b,neg_inj] at f
    exact ne br (CharZero.neg_eq_self_iff.mp f)

scoped instance irreducible : Fact (Irreducible (branchPoly (d hv br))) :=
  ⟨irreducible_X_pow_sub_C_of_prime (by decide) (nonsquare hv br)⟩

scoped instance dedekind : IsDedekindDomain (Cover 43 (d hv br)) :=
  cover_dedekind 43 (nonzero hv br)

theorem extended (L : Type*) [Field L] [CharZero L] [Algebra k L] :
    IsDedekindDomain (Cover 43 (algebraMap k L (d hv br))) :=
  cover_dedekind 43 ((_root_.map_ne_zero _).mpr (nonzero hv br))

scoped instance upstairs : IsDedekindDomain (Cover 43 (i (d hv br))) := extended hv br K

abbrev charAt := signedCharacter 43 (β br) (hb hv br)
abbrev diff := VariableSplitThirdChain.D (rotateClass (d:=d hv br) r hr.pow_eq_one)

#print axioms beta_eq
#print axioms hb
#print axioms nonsquare
#print axioms tame_real

end
end Proofs.Beal.VariableR301GlobalCurve
