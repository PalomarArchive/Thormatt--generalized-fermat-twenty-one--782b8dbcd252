module

public import Proofs.Beal.FortyOneNegativeUnits
public import Proofs.Beal.FortyOneReduction
import Mathlib.Tactic

/-! # Compatible involutions at conductor 287

The global embedding sends the chosen generator to the product of the
Teichmüller lift and the seventh root of unity. The involution inverting
the former acts on the Witt ring by the twentieth power of Frobenius.
The other involution fixes the entire unramified field.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneFields

open NumberField Polynomial
open FortyOneIntegral (Unramified Ambient phi residueRoot liftRoot)
open FortyOneWitt (K W)
open FortyOneOrbitUnits (generator generator_primitive)
noncomputable section
set_option maxRecDepth 5000

abbrev E := FortyOneOrbitUnits.E

/-- The two exponents are the Chinese remainder idempotents at 41 and 7. -/
def z : E := generator^42
def xi : E := generator^246

theorem generator_eq : generator = z * xi := by
  rw [z, xi, ←pow_add, show 42+246=287+1 by decide, pow_succ,
    generator_primitive.pow_eq_one, one_mul]

private theorem product_primitive :
    IsPrimitiveRoot (FortyOneIntegral.z * FortyOneIntegral.xi) 287 :=
  FortyOneNegativeUnits.product_primitive FortyOneIntegral.z_primitive FortyOneIntegral.xi_primitive

private theorem embedding_root :
    aeval (FortyOneIntegral.z * FortyOneIntegral.xi) (minpoly ℚ generator) = 0 := by
  rw [←generator_primitive.minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic.irreducible_rat (by decide)), aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact product_primitive.isRoot_cyclotomic (by decide)

def embeddingAlg : E →ₐ[ℚ] Ambient :=
  (generator_primitive.powerBasis ℚ).lift (FortyOneIntegral.z * FortyOneIntegral.xi)
    (by exact embedding_root)

def embedding : E →+* Ambient := embeddingAlg.toRingHom

theorem embedding_generator : embedding generator = FortyOneIntegral.z * FortyOneIntegral.xi :=
  PowerBasis.lift_gen ..

theorem embedding_z : embedding z = FortyOneIntegral.z := by
  rw [z, map_pow, embedding_generator, mul_pow, show 42=41+1 by decide,
    pow_succ, FortyOneIntegral.z_primitive.pow_eq_one, show 41+1=7*6 by decide, pow_mul,
    FortyOneIntegral.xi_primitive.pow_eq_one, one_pow, one_mul, mul_one]

theorem embedding_xi : embedding xi = FortyOneIntegral.xi := by
  rw [xi, map_pow, embedding_generator, mul_pow, show 246=41*6 by decide,
    pow_mul, FortyOneIntegral.z_primitive.pow_eq_one, show 41*6=7*35+1 by decide,
    pow_succ FortyOneIntegral.xi, pow_mul, FortyOneIntegral.xi_primitive.pow_eq_one]
  simp

theorem z_primitive : IsPrimitiveRoot z 41 :=
  IsPrimitiveRoot.of_map_of_injective (f:=embedding)
    (by rw [embedding_z]; exact FortyOneIntegral.z_primitive) embedding.injective

theorem xi_primitive : IsPrimitiveRoot xi 7 :=
  IsPrimitiveRoot.of_map_of_injective (f:=embedding)
    (by rw [embedding_xi]; exact FortyOneIntegral.xi_primitive) embedding.injective

abbrev j := FortyOneClassBound.j E
def hExponent : (ZMod 287)ˣ := ⟨83,83,by decide,by decide⟩
def h := FortyOneClassBound.sigma E hExponent

theorem j_z : j z = z⁻¹ := FortyOneClassBound.j_z E z_primitive.pow_eq_one
theorem j_xi : j xi = xi := FortyOneClassBound.j_xi E xi_primitive.pow_eq_one

theorem h_zeta {w : E} (hw : w^287 = 1) : h w = w^83 := by
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 287 E h hw]
  simp [h, FortyOneClassBound.sigma, hExponent, ZMod.val_ofNat]

theorem h_z : h z = z := by
  have hw : z^287 = 1 := by
    change z^(41*7) = 1
    rw [pow_mul, z_primitive.pow_eq_one, one_pow]
  rw [h_zeta hw, show 83=41*2+1 by decide, pow_succ, pow_mul, z_primitive.pow_eq_one,
    one_pow, one_mul]

theorem h_xi : h xi = xi⁻¹ := by
  have hw : xi^287 = 1 := by
    change xi^(7*41) = 1
    rw [pow_mul, xi_primitive.pow_eq_one, one_pow]
  rw [h_zeta hw]
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ, show 83+1=7*12 by decide, pow_mul, xi_primitive.pow_eq_one, one_pow]

def integerFrob : W →+* W := WittVector.map (iterateFrobenius K 7 20) (p:=7)
def fieldFrob : Unramified →+* Unramified :=
  IsFractionRing.map (WittVector.map_injective (p:=7) _ (iterateFrobenius K 7 20).injective)

theorem fieldFrob_apply (x : W) :
    fieldFrob (algebraMap W Unramified x) = algebraMap W Unramified (integerFrob x) := by
  unfold fieldFrob IsFractionRing.map
  rw [IsLocalization.map_eq]
  rfl

theorem integerFrob_involutive : Function.Involutive integerFrob := by
  have frob (a : K) : iterateFrobenius K 7 20 (iterateFrobenius K 7 20 a) = a := by
    let _ := Fintype.ofFinite K
    have card : Fintype.card K = 7^40 := by
      rw [←Nat.card_eq_fintype_card]
      exact GaloisField.card 7 40 (by decide)
    rw [←iterateFrobenius_add_apply, iterateFrobenius_def, show 20+20=40 by decide, ←card]
    exact FiniteField.pow_card a
  intro x
  ext n
  simp only [integerFrob, WittVector.map_coeff, frob]

theorem fieldFrob_involutive : Function.Involutive fieldFrob := by
  have eq : fieldFrob.comp fieldFrob = RingHom.id Unramified := by
    apply IsFractionRing.ringHom_ext (A:=W)
    intro x
    simp only [RingHom.comp_apply, fieldFrob_apply, integerFrob_involutive x, RingHom.id_apply]
  exact DFunLike.congr_fun eq

theorem frob_root : fieldFrob (algebraMap W Unramified liftRoot) =
    (algebraMap W Unramified liftRoot)⁻¹ := by
  have product : iterateFrobenius K 7 20 residueRoot * residueRoot = 1 := by
    change residueRoot^(7^20) * residueRoot = 1
    rw [←pow_succ]
    apply (FortyOneIntegral.residue_primitive.pow_eq_one_iff_dvd _).mpr
    decide +kernel
  have eq : integerFrob liftRoot * liftRoot = 1 := by
    unfold integerFrob FortyOneIntegral.liftRoot
    rw [WittVector.map_teichmuller, ←map_mul, product, map_one]
  apply eq_inv_of_mul_eq_one_left
  rw [fieldFrob_apply, ←map_mul, eq, map_one]

/-- Frobenius to the twentieth power on the coefficient field, fixing ξ. -/
def J : Ambient →+* Ambient :=
  AdjoinRoot.map fieldFrob phi phi (by rw [map_cyclotomic])

/-- The automorphism over the unramified field inverting ξ. -/
def H : Ambient →+* Ambient :=
  AdjoinRoot.lift (AdjoinRoot.of phi) (FortyOneIntegral.xi⁻¹) (by
    rw [eval₂_eq_eval_map]
    simp only [phi, map_cyclotomic]
    exact FortyOneIntegral.xi_primitive.inv.isRoot_cyclotomic (by decide))

theorem J_of (x : Unramified) :
    J (AdjoinRoot.of phi x) = AdjoinRoot.of phi (fieldFrob x) :=
  AdjoinRoot.map_of _ _ _ _ _

theorem H_of (x : Unramified) : H (AdjoinRoot.of phi x) = AdjoinRoot.of phi x :=
  AdjoinRoot.lift_of _

theorem J_z : J FortyOneIntegral.z = FortyOneIntegral.z⁻¹ := by
  rw [FortyOneIntegral.z, J_of, frob_root, map_inv₀]

theorem J_xi : J FortyOneIntegral.xi = FortyOneIntegral.xi := AdjoinRoot.map_root _ _ _ _
theorem H_z : H FortyOneIntegral.z = FortyOneIntegral.z := H_of _
theorem H_xi : H FortyOneIntegral.xi = FortyOneIntegral.xi⁻¹ := AdjoinRoot.lift_root _

theorem J_involutive : Function.Involutive J := by
  have eq : J.comp J = RingHom.id Ambient := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, J_of, fieldFrob_involutive x, RingHom.id_apply]
    · change J (J FortyOneIntegral.xi) = FortyOneIntegral.xi
      rw [J_xi, J_xi]
  exact DFunLike.congr_fun eq

theorem H_involutive : Function.Involutive H := by
  have eq : H.comp H = RingHom.id Ambient := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, H_of, RingHom.id_apply]
    · change H (H FortyOneIntegral.xi) = FortyOneIntegral.xi
      rw [H_xi, map_inv₀, H_xi, inv_inv]
  exact DFunLike.congr_fun eq

theorem JH_commute : Function.Commute J H := by
  have eq : J.comp H = H.comp J := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, J_of, H_of]
    · change J (H FortyOneIntegral.xi) = H (J FortyOneIntegral.xi)
      rw [H_xi, map_inv₀, J_xi, H_xi]
  exact DFunLike.congr_fun eq

/-- Maps on the global field are determined by their action on the two roots. -/
theorem embedding_ext {f g : E →+* Ambient} (fz : f z = g z) (fx : f xi = g xi) : f = g := by
  have eq : f.toRatAlgHom = g.toRatAlgHom := by
    apply (generator_primitive.powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen, generator_eq]
    change f (z*xi) = g (z*xi)
    rw [map_mul, map_mul, fz, fx]
  exact congrArg AlgHom.toRingHom eq

theorem j_embeds (a : E) : embedding (j a) = J (embedding a) := by
  have eq : embedding.comp j.toRingHom = J.comp embedding := by
    apply embedding_ext
    · change embedding (j z) = J (embedding z)
      rw [j_z, map_inv₀, embedding_z, J_z]
    · change embedding (j xi) = J (embedding xi)
      rw [j_xi, embedding_xi, J_xi]
  exact DFunLike.congr_fun eq a

theorem h_embeds (a : E) : embedding (h a) = H (embedding a) := by
  have eq : embedding.comp h.toRingHom = H.comp embedding := by
    apply embedding_ext
    · change embedding (h z) = H (embedding z)
      rw [h_z, embedding_z, H_z]
    · change embedding (h xi) = H (embedding xi)
      rw [h_xi, map_inv₀, embedding_xi, H_xi]
  exact DFunLike.congr_fun eq a

theorem j_involutive : Function.Involutive j := by
  intro x
  apply embedding.injective
  rw [j_embeds, j_embeds, J_involutive _]

theorem h_involutive : Function.Involutive h := by
  intro x
  apply embedding.injective
  rw [h_embeds, h_embeds, H_involutive _]

theorem jh_commute : Function.Commute j h := by
  intro x
  apply embedding.injective
  rw [j_embeds, h_embeds, h_embeds, j_embeds, JH_commute _]

/-- The class bound uses this same j on this model of the field. -/
theorem no_inverted_classes : FortyOneClassBound.NoInvertedSevenClasses E :=
  FortyOneReduction.no_inverted_classes E

/-- Localization of the relative unit at the chosen embedding detects a
seventh power in the global field. -/
theorem unit_principle (u : (𝓞 E)ˣ)
    (loc : ∃ y, embedding ((u : E) / j (u : E)) = y^7) :
    ∃ w : E, (u : E) / j (u : E) = w^7 :=
  FortyOneNegativeUnits.unit_principle z_primitive xi_primitive j j_z j_xi
    embedding embedding_z embedding_xi u loc

#print axioms embedding_z
#print axioms embedding_xi
#print axioms J_z
#print axioms H_xi
#print axioms j_embeds
#print axioms h_embeds
#print axioms j_involutive
#print axioms h_involutive
#print axioms jh_commute
#print axioms no_inverted_classes
#print axioms unit_principle

end
end Proofs.Beal.FortyOneFields
