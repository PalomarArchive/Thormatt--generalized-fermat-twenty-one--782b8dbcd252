module

public import Proofs.Beal.NinetySevenUnitDetection
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import all Proofs.Beal.NinetySevenRotation
import all Proofs.Beal.NinetySevenSaturation
import Mathlib.Tactic

/-! # The conductor-485 field and the character of a global divisor at exponent 97 -/

@[expose] public section
namespace Proofs.Beal.NinetySevenGlobalCharacter
open Polynomial NinetySevenRotation NinetySevenSaturation SeventeenCurveDescent
open ElevenAffineRing SeventeenReducedCharacter SeventeenKummerEvaluation SeventeenRotationKernel NumberField
noncomputable section
set_option maxRecDepth 4000

private theorem xi_primitive : IsPrimitiveRoot xi 5 :=
  fifthRoot_primitive.map_of_injective (f:=small.subtype) small.subtype_injective

private theorem product_primitive : IsPrimitiveRoot (z * xi) 485 := by
  have cop : (orderOf z).Coprime (orderOf xi) := by
    rw [←z_primitive.eq_orderOf, ←xi_primitive.eq_orderOf]
    decide
  have order := (Commute.all z xi).orderOf_mul_eq_mul_orderOf_of_coprime cop
  rw [←z_primitive.eq_orderOf, ←xi_primitive.eq_orderOf] at order
  simpa only [order] using IsPrimitiveRoot.orderOf (z * xi)

private theorem product_z : (z * xi)^195 = z := by
  rw [mul_pow, show 195=97*2+1 by decide, pow_add, pow_mul, z_primitive.pow_eq_one]
  rw [show 97*2+1=5*39 by decide, pow_mul, xi_primitive.pow_eq_one]
  simp

private theorem product_xi : (z * xi)^291 = xi := by
  rw [mul_pow, show 291=97*3 by decide, pow_mul, z_primitive.pow_eq_one]
  rw [show 97*3=5*58+1 by decide, pow_add, pow_mul, xi_primitive.pow_eq_one]
  simp

/-- The field used by the signed global character is generated over ℚ by zξ. -/
theorem field_generated : upper.restrictScalars ℚ = IntermediateField.adjoin ℚ {z * xi} := by
  let F := IntermediateField.adjoin ℚ ({z * xi} : Set Ambient)
  have gen : z * xi ∈ F := IntermediateField.subset_adjoin _ _ rfl
  have hz : z ∈ F := product_z ▸ F.pow_mem gen 195
  have hx : xi ∈ F := product_xi ▸ F.pow_mem gen 291
  have base : basisField ≤ F.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro a (rfl | h)
    · exact F.add_mem hz (F.inv_mem hz)
    · exact Set.mem_singleton_iff.mp h ▸ hx
  apply le_antisymm
  · change upper.toSubfield ≤ F.toSubfield
    apply Subfield.closure_le.mpr
    rintro a (⟨b,rfl⟩ | h)
    · exact base b.property
    · exact Set.mem_singleton_iff.mp h ▸ hz
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    exact upper.mul_mem globalZ.property (upper.algebraMap_mem globalRoot)

def generator : upper := globalZ * algebraMap basisField upper globalRoot

theorem generator_primitive : IsPrimitiveRoot generator 485 :=
  IsPrimitiveRoot.of_map_of_injective (f:=upper.val) product_primitive upper.val.injective

instance : IsCyclotomicExtension {485} ℚ upper :=
  (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
    485 ℚ Ambient (upper.restrictScalars ℚ) product_primitive).mpr field_generated

instance : NumberField upper := IsCyclotomicExtension.numberField {485} ℚ upper

theorem field_degree : Module.finrank ℚ upper = 384 := by
  rw [IsCyclotomicExtension.finrank upper (cyclotomic.irreducible_rat (by decide : 0<485))]
  decide

def exponent : (ZMod 485)ˣ := ⟨96,96,by decide,by decide⟩

/-- Exponent 96 fixes the fifth root and inverts the 97th root. -/
def j : upper ≃ₐ[ℚ] upper := (IsCyclotomicExtension.Rat.galEquivZMod 485 upper).symm exponent

theorem j_generator : j generator = generator ^ 96 := by
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 485 upper j generator_primitive.pow_eq_one]
  simp [j, exponent, ZMod.val_ofNat]

/-- The number-field action agrees with the existing local conjugation. -/
theorem j_embeds (a : upper) : ((j a : upper) : Ambient) = conjugation (a : Ambient) := by
  let f := (upper.val.toRingHom.comp j.toRingHom).toRatAlgHom
  let g := (conjugation.comp upper.val.toRingHom).toRatAlgHom
  have eq : f = g := by
    apply (generator_primitive.powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change upper.val (j generator) = conjugation (z * xi)
    rw [j_generator, map_pow]
    change (z * xi)^96 = conjugation (z * xi)
    have hz : z^96=z⁻¹ := (mul_eq_one_iff_eq_inv₀ z_ne_zero).mp
      (by rw [←pow_succ]; exact z_primitive.pow_eq_one)
    have hx : xi^96=xi := by
      change xi^(5*19+1)=xi
      rw [pow_add, pow_mul, xi_primitive.pow_eq_one]
      simp
    have fixed : conjugation xi=xi := fixed_on_small fifthRoot
    rw [mul_pow, hz, hx, map_mul, conjugate_z, fixed]
  exact DFunLike.congr_fun eq a

theorem j_base (a : basisField) : j (algebraMap basisField upper a) = algebraMap basisField upper a := by
  apply upper.val.injective
  exact (j_embeds _).trans (fixed_on_small (baseEmbedding a))

theorem j_beta (b : Branch) : j (globalBeta b) = -globalBeta b := by
  apply upper.val.injective
  change ((j (globalBeta b) : upper) : Ambient) = -(globalBeta b : Ambient)
  rw [j_embeds, beta_maps, beta, map_mul, fixed_on_small, ratio_conjugate, mul_neg]

private theorem fixed_polynomial (u : basisField[X]) :
    (u.map (algebraMap basisField upper)).map j.toRingHom = u.map (algebraMap basisField upper) := by
  rw [Polynomial.map_map, show j.toRingHom.comp (algebraMap basisField upper) = _ from RingHom.ext j_base]

private theorem class_fifth (a : FifthClasses upper) : a^5=1 := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (fifthPowers upper) a
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

/-- A reduced divisor representative for the actual signed character, with
its exact value before passing to classes modulo fifth powers. -/
structure Representative (b : Branch) (p : Global b) where
  u : upper[X]
  v : upper[X]
  monic : u.Monic
  degree : u.natDegree ≤ 2
  constant : u.coeff 0 ≠ 0
  fixed_u : u.map j.toRingHom=u
  fixed_v : v.map j.toRingHom=v
  curve : u ∣ X^5+C ((globalBeta b)^2)-v^2
  signed : upperˣ
  evaluation : (signed:upper)=value u v (globalBeta b) / value u v (-globalBeta b)
  character_eq : (globalCharacter b p).toMul=QuotientGroup.mk' (fifthPowers upper) signed

theorem representative (b : Branch) (p : Global b) : Nonempty (Representative b p) := by
  classical
  let d := globalParameter b
  let B := globalBeta b
  have ns : ∀ y:basisField, y^2≠d := global_nonsquare b
  have dn : d≠0 := fun eq => ns 0 (by simp [eq])
  let : IsDedekindDomain (Curve d) := ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr dn)
  let f := ClassGroup.mulEquiv (curveEquiv d).symm
  obtain ⟨u,v,mon,deg,_,cv,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (f.symm p.toMul)
  have pair : p.toMul=pairClass d u v := f.symm_apply_eq.mp rep
  have divides : u ∣ branchPolynomial (-d)-v^2 := by simpa only [neg_sub] using dvd_neg.mpr cv
  have cn := constant_ne_zero ns (by simpa [branchPolynomial] using divides)
  let i := algebraMap basisField upper
  let U := u.map i
  let V := v.map i
  have curve : U ∣ X^5+C (B^2)-V^2 := by
    rw [show B^2=i d from beta_square b]
    simpa only [U,V,branchPolynomial,coe_mapRingHom,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_add,map_C,map_neg,sub_neg_eq_add] using map_dvd (mapRingHom i) divides
  have constant : U.coeff 0 ≠ 0 := by simpa only [U,coeff_map,_root_.map_ne_zero] using cn
  obtain ⟨a,ha,ev⟩ := character_pair B (beta_square b) dn u v mon divides cn
  let a' := Units.map j.toMonoidHom a
  have conjugate : (a':upper)=value U V (-B) := by
    change j (a:upper)=_
    rw [ha]
    change j.toRingHom (value U V B)=_
    rw [value_map, show U.map j.toRingHom = U from fixed_polynomial u,
      show V.map j.toRingHom = V from fixed_polynomial v, show j.toRingHom B = -B from j_beta b]
  let x := (-1:upper)^U.natDegree * U.coeff 0
  let w := Units.mk0 x (mul_ne_zero (pow_ne_zero _ (by norm_num)) constant)
  have prod : a*a'=w^5 := by
    apply Units.ext
    change (a:upper)*(a':upper)=x^5
    rw [ha,conjugate]
    exact product_eq_fifth (mon.map i) B curve
  let q := QuotientGroup.mk' (fifthPowers upper)
  have neg : q a'=(q a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [←map_mul, prod, map_pow]
    exact class_fifth _
  let c := (globalCharacter b p).toMul
  have cube : c^3=q a := by
    change curveCharacter B (beta_square b) p.toMul = _
    rw [pair]
    exact ev
  refine ⟨⟨U,V,mon.map i,(natDegree_map_eq_of_injective i.injective u).le.trans deg,constant,
    fixed_polynomial u, fixed_polynomial v,curve,a/a',?_,?_⟩⟩
  · rw [Units.val_div_eq_div_val,ha,conjugate]
  · change c=q (a/a')
    calc
      c = (c^3)^2 := by
        rw [←pow_mul,show 3*2=5+1 by decide,pow_succ,class_fifth]
        exact (_root_.one_mul c).symm
      _ = q (a/a') := by rw [cube,_root_.map_div,neg,div_inv_eq_mul,pow_two]

/-- At the field level the chosen representative is inverted exactly. -/
theorem representative_inverted {b : Branch} {p : Global b} (r : Representative b p) :
    j (r.signed:upper) = (r.signed:upper)⁻¹ := by
  change j.toRingHom (r.signed:upper)=_
  rw [r.evaluation, map_div₀, value_map, value_map, r.fixed_u, r.fixed_v, map_neg, show j.toRingHom (globalBeta b) = -globalBeta b from j_beta b, neg_neg, inv_div]

/-- Every prime at which 2β is a unit has order divisible by five in the
principal ideal of the chosen signed representative. -/
theorem order_at_good_prime {b : Branch} {p : Global b} (r : Representative b p)
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 upper)) (good : P.valuation upper (2*globalBeta b)=1) :
    (5:ℤ) ∣ WithZero.log (P.valuation upper (r.signed:upper)) := by
  rw [r.evaluation]
  exact divisor_order r.monic r.degree r.curve r.constant P good

end
end Proofs.Beal.NinetySevenGlobalCharacter
