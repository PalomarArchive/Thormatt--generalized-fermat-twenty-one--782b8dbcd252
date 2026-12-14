module

public import Proofs.Beal.VariableTransfer
public import Proofs.Beal.VariableSubstitution
public import Proofs.Beal.VariableDescent
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.Tactic

/-! # The tower of conductors p and pq

The Chinese remainder involution j inverts the p-th roots and fixes
the q-th roots. Its fixed field has relative index two and contains the
images of the real trace field and all q-th roots of unity.
-/

@[expose] public section
namespace Proofs.Beal.VariableFields
open NumberField VariableRealFactor VariableSubstitution
open IsCyclotomicExtension.Rat
noncomputable section
set_option maxHeartbeats 900000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

/-- Simultaneous residue −1 modulo p and +1 modulo q. -/
def residue (h : q < p) : ZMod (p*q) :=
  (ZMod.chineseRemainder ((Nat.coprime_primes hp.out hq.out).mpr h.ne')).symm (-1,1)

theorem residue_square (h : q < p) : residue h * residue h = 1 := by
  unfold residue
  rw [← map_mul]
  simp

def exponent (h : q < p) : (ZMod (p*q))ˣ :=
  ⟨residue h,residue h,residue_square h,residue_square h⟩

theorem residue_spec (h : q < p) :
    ((residue h).val : ZMod p) = -1 ∧ ((residue h).val : ZMod q) = 1 := by
  let f := ZMod.chineseRemainder ((Nat.coprime_primes hp.out hq.out).mpr h.ne')
  have he : f (((residue h).val : ℕ) : ZMod (p*q)) = (-1,1) := by
    rw [ZMod.natCast_zmod_val]
    exact f.apply_symm_apply _
  rw [map_natCast] at he
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]

def sigma (h : q < p) : E ≃ₐ[ℚ] E :=
  (galEquivZMod (p*q) E).symm (exponent h)

def j (h : q < p) : E ≃+* E := (sigma E h).toRingEquiv

theorem j_pow (h : q < p) {x : E} (hx : x^(p*q) = 1) :
    j E h x = x^(residue h).val := by
  change sigma E h x = _
  rw [galEquivZMod_apply_of_pow_eq (p*q) E (sigma E h) hx,sigma,MulEquiv.apply_symm_apply]
  rfl

theorem j_z (h : q < p) {x : E} (hx : x^p = 1) : j E h x = x⁻¹ := by
  rw [j_pow E h (by rw [pow_mul,hx,one_pow] : x^(p*q) = 1)]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  have hd : p ∣ (residue h).val+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_one,(residue_spec h).1,neg_add_cancel]
  obtain ⟨m,hm⟩ := hd
  rw [hm,pow_mul,hx,one_pow]

theorem j_xi (h : q < p) {x : E} (hx : x^q = 1) : j E h x = x := by
  have hd : (residue h).val ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one,(residue_spec h).2]
  rw [j_pow E h (by rw [Nat.mul_comm,pow_mul,hx,one_pow] : x^(p*q) = 1),
    pow_eq_pow_of_modEq hd hx,pow_one]

/-- Fixed choice of primitive roots of the two prime orders. -/
def z (_h : q < p) := IsCyclotomicExtension.zeta (p*q) ℚ E ^ q

def xi (_h : q < p) := IsCyclotomicExtension.zeta (p*q) ℚ E ^ p

theorem z_primitive (h : q < p) : IsPrimitiveRoot (z E h) p :=
  (IsCyclotomicExtension.zeta_spec (p*q) ℚ E).pow (Nat.mul_pos hp.out.pos hq.out.pos) (Nat.mul_comm _ _)

theorem xi_primitive (h : q < p) : IsPrimitiveRoot (xi E h) q :=
  (IsCyclotomicExtension.zeta_spec (p*q) ℚ E).pow (Nat.mul_pos hp.out.pos hq.out.pos) rfl

theorem order_sigma (h : q < p) : orderOf (sigma E h) = 2 := by
  apply orderOf_eq_prime_iff.mpr
  constructor
  · apply (galEquivZMod (p*q) E).injective
    rw [map_pow,map_one,sigma,MulEquiv.apply_symm_apply,sq]
    exact Units.ext (residue_square h)
  · intro he
    have hx := j_z E h (z_primitive E h).pow_eq_one
    change sigma E h (z E h) = _ at hx
    rw [he,AlgEquiv.one_apply] at hx
    have hd : p ∣ 2 := by
      apply ((z_primitive E h).pow_eq_one_iff_dvd 2).mp
      rw [sq]
      exact (congrArg (· * z E h) hx).trans (inv_mul_cancel₀ ((z_primitive E h).ne_zero hp.out.ne_zero))
    exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_lt hq.out.two_le h) hd

abbrev fixedField (h : q < p) := IntermediateField.fixedField (Subgroup.zpowers (sigma E h))

abbrev k (h : q < p) := ↥(fixedField E h)

theorem degree (h : q < p) : Module.finrank (k E h) E = 2 := by
  exact (IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers (sigma E h))).trans
    ((Nat.card_zpowers _).trans (order_sigma E h))

theorem mem_fixed (h : q < p) (x : E) : x ∈ fixedField E h ↔ j E h x = x := by
  rw [fixedField,IntermediateField.mem_fixedField_iff,Subgroup.forall_mem_zpowers]
  exact MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g := sigma E h)

theorem fixed (h : q < p) (x : k E h) :
    j E h (algebraMap (k E h) E x) = algebraMap (k E h) E x :=
  (mem_fixed E h x).mp x.property

def r (h : q < p) : k E h :=
  ⟨xi E h,(mem_fixed E h _).mpr (j_xi E h (xi_primitive E h).pow_eq_one)⟩

theorem primitive (h : q < p) : IsPrimitiveRoot (r E h) q :=
  IsPrimitiveRoot.of_map_of_injective (f := algebraMap (k E h) E)
    (xi_primitive E h) (algebraMap (k E h) E).injective

theorem degree_coprime (h : q < p) (ho : Odd q) : (Module.finrank (k E h) E).Coprime q := by
  rw [degree E h]
  exact ho.coprime_two_left

section Embedding

variable {C : Type*} [Field C] [NumberField C] [IsCyclotomicExtension {p} ℚ C]
  {v : C} {w : E}

/-- The chosen p-th root may map to any primitive p-th root upstairs. -/
def embed (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p) : C →+* E :=
  ((hv.powerBasis ℚ).lift w (by
    rw [hv.powerBasis_gen ℚ,← hv.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hp.out.pos), Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hw.isRoot_cyclotomic hp.out.pos)).toRingHom

theorem embed_root (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p) :
    embed E hv hw v = w := PowerBasis.lift_gen ..

theorem embed_conj (h : q < p) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p) :
    j E h (embed E hv hw v) = (embed E hv hw v)⁻¹ := by
  rw [embed_root,j_z E h hw.pow_eq_one]

variable [IsCMField C]

/-- The involution upstairs restricts to complex conjugation on C. -/
theorem restrict (h : q < p) (f : C →+* E) (a : C) :
    j E h (f a) = f (IsCMField.complexConj C a) := by
  let t := IsCyclotomicExtension.zeta p ℚ C
  have ht : IsPrimitiveRoot t p := IsCyclotomicExtension.zeta_spec p ℚ C
  have conj : IsCMField.complexConj C t = t⁻¹ := by
    let φ : C →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,ht.pow_eq_one,map_one])
      hp.out.ne_zero
  have eq : ((j E h).toRingHom.comp f).toRatAlgHom =
      (f.comp (IsCMField.complexConj C).toRingHom).toRatAlgHom := by
    apply (ht.powerBasis ℚ).algHom_ext
    rw [ht.powerBasis_gen ℚ]
    change j E h (f t) = f (IsCMField.complexConj C t)
    rw [j_z E h (ht.map_of_injective f.injective).pow_eq_one,conj,map_inv₀]
  exact DFunLike.congr_fun eq a

/-- Restrict an arbitrary chosen embedding to the real subfield. -/
def restrictReal (h : q < p) (f : C →+* E) : F C →+* k E h :=
  (f.comp (algebraMap (F C) C)).codRestrict (fixedField E h) (by
    intro x
    apply (mem_fixed E h _).mpr
    change j E h (f (x : C)) = f (x : C)
    rw [restrict E h f,IsCMField.complexConj_apply_eq_self])

def realMap (h : q < p) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p) : F C →+* k E h :=
  restrictReal E h (embed E hv hw)

theorem realMap_compat (h : q < p) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    (a : F C) :
    algebraMap (k E h) E (realMap E h hv hw a) = embed E hv hw (algebraMap (F C) C a) := rfl

theorem realMap_D (h : q < p) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p) :
    algebraMap (k E h) E (realMap E h hv hw (D hv)) = 2-(w+w⁻¹) := by
  rw [realMap_compat,map_D,map_sub,map_add,map_ofNat,map_inv₀,embed_root]

omit [IsCMField C] in
theorem classNumber_coprime (h : q < p) (test : q.Coprime (classNumber E)) :
    q.Coprime (classNumber C) := by
  let f := embed E (IsCyclotomicExtension.zeta_spec p ℚ C) (z_primitive E h)
  let : Algebra C E := f.toAlgebra
  exact VariableTransfer.coprime_p h.ne' test

theorem minus (h : q < p) (test : VariableDetection.NoInvertedClasses q (j E h)) :
    VariableQuotient.NoInvertedClasses q C := by
  let f := embed E (IsCyclotomicExtension.zeta_spec p ℚ C) (z_primitive E h)
  let : Algebra C E := f.toAlgebra
  exact VariableTransfer.minus_p h.ne' (restrict E h f) test

end Embedding


section Compatibility

variable [IsCMField E]

omit [IsCyclotomicExtension {p*q} ℚ E] [IsCMField E] [NumberField E] in
theorem product_primitive (h : q < p) {w t : E} (hw : IsPrimitiveRoot w p)
    (ht : IsPrimitiveRoot t q) : IsPrimitiveRoot (w*t) (p*q) := by
  have cop : (orderOf w).Coprime (orderOf t) := by
    rw [← hw.eq_orderOf,← ht.eq_orderOf]
    exact (Nat.coprime_primes hp.out hq.out).mpr h.ne'
  have ord := (Commute.all w t).orderOf_mul_eq_mul_orderOf_of_coprime cop
  rw [← hw.eq_orderOf,← ht.eq_orderOf] at ord
  simpa only [ord] using IsPrimitiveRoot.orderOf (w*t)

section Pair

variable {T : Type*} [Field T] [CharZero T]

omit hq in
private theorem separate {A : Type*} [Field A] (cop : p.Coprime q)
    {a b x y : A} (ha : a^p = 1) (hb : b^q = 1) (hx : x^p = 1) (hy : y^q = 1)
    (h : a*b = x*y) : a = x := by
  have hx0 : x ≠ 0 := by
    intro he
    rw [he,zero_pow hp.out.ne_zero] at hx
    exact zero_ne_one hx
  have he := congrArg (· ^ q) h
  rw [mul_pow,mul_pow,hb,hy,mul_one,mul_one] at he
  have hd : (a/x)^p = 1 := by rw [div_pow,ha,hx,div_one]
  have hd' : (a/x)^q = 1 := by rw [div_pow,he,div_self (pow_ne_zero q hx0)]
  apply (div_eq_one_iff_eq hx0).mp
  rw [← orderOf_eq_one_iff,← Nat.dvd_one,← cop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hd) (orderOf_dvd_of_pow_eq_one hd')

variable (h : q < p) {w t : E} (hw : IsPrimitiveRoot w p) (ht : IsPrimitiveRoot t q)
  {x y : T} (hx : IsPrimitiveRoot x p) (hy : IsPrimitiveRoot y q)

/-- Embed the pq field with prescribed images for both prime-order roots. -/
def mapPair : E →+* T :=
  (((product_primitive E h hw ht).powerBasis ℚ).lift (x*y) (by
    have hg := product_primitive E h hw ht
    rw [hg.powerBasis_gen ℚ,← hg.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (Nat.mul_pos hp.out.pos hq.out.pos)),
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (product_primitive T h hx hy).isRoot_cyclotomic (Nat.mul_pos hp.out.pos hq.out.pos))).toRingHom

omit [IsCMField E] in
theorem mapPair_product : mapPair E h hw ht hx hy (w*t) = x*y := PowerBasis.lift_gen ..

omit [IsCMField E] in
theorem mapPair_p : mapPair E h hw ht hx hy w = x := by
  have he := mapPair_product E h hw ht hx hy
  rw [map_mul] at he
  exact separate ((Nat.coprime_primes hp.out hq.out).mpr h.ne')
    (by rw [← map_pow,hw.pow_eq_one,map_one]) (by rw [← map_pow,ht.pow_eq_one,map_one])
    hx.pow_eq_one hy.pow_eq_one he

omit [IsCMField E] in
theorem mapPair_q : mapPair E h hw ht hx hy t = y := by
  have he := mapPair_product E h hw ht hx hy
  rw [map_mul,mapPair_p] at he
  exact mul_left_cancel₀ (hx.ne_zero hp.out.ne_zero) he

end Pair

omit [IsCyclotomicExtension {p*q} ℚ E] in
private theorem complex_root {m : ℕ} (hm : 0 < m) {x : E} (hx : x^m = 1) :
    IsCMField.complexConj E x = x⁻¹ := by
  let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  rw [map_inv₀, IsCMField.complexEmbedding_complexConj]
  apply (Complex.inv_eq_conj _).symm
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hx,map_one]) hm.ne'

variable {l T : Type*} [Field l] [Field T]

/-- Check the conjugation square for the whole field on two roots of unity. -/
theorem compatibility [CharZero T] (h : q < p) {w t : E}
    (hw : IsPrimitiveRoot w p) (ht : IsPrimitiveRoot t q)
    (f : E →+* T) (H : T →+* T) (hw' : H (f w) = f w) (ht' : H (f t) = (f t)⁻¹)
    (x : E) : H (f x) = f (IsCMField.complexConj E (j E h x)) := by
  have he : (H.comp f).toRatAlgHom =
      ((f.comp (IsCMField.complexConj E).toRingHom).comp (j E h).toRingHom).toRatAlgHom := by
    have hwt := product_primitive E h hw ht
    apply (hwt.powerBasis ℚ).algHom_ext
    rw [hwt.powerBasis_gen ℚ]
    change H (f (w*t)) = f (IsCMField.complexConj E (j E h (w*t)))
    rw [map_mul,map_mul,hw',ht',map_mul,j_z E h hw.pow_eq_one,j_xi E h ht.pow_eq_one,
      map_mul,map_inv₀,complex_root E hp.out.pos hw.pow_eq_one,
      complex_root E hq.out.pos ht.pow_eq_one,inv_inv,map_mul,map_inv₀]
  exact DFunLike.congr_fun he x

variable [Algebra l T]
open VariableDetection VariableLocalization VariableDescent

/-- The global portion of a single-place descent datum. -/
def setup (h : q < p) (ho : Odd q) (i : k E h →+* l) (f : E →+* T)
    (sq : f.comp (algebraMap (k E h) E) = (algebraMap l T).comp i)
    (H : T →+* T) (compat : ∀ x, H (f x) = f (IsCMField.complexConj E (j E h x)))
    (test : NoInvertedClasses q (j E h))
    (units : ∀ u, powerMap q f (relativeClass q (j E h) u) = 1 → relativeClass q (j E h) u = 1) :
    Setup p q (k E h) E l T :=
  ⟨j E h,fixed E h,r E h,primitive E h,degree_coprime E h ho,i,f,sq,H,compat,test,units,h⟩

end Compatibility

#print axioms product_primitive
#print axioms mapPair_p
#print axioms mapPair_q
#print axioms compatibility
#print axioms setup
#print axioms j_z
#print axioms j_xi
#print axioms degree
#print axioms fixed
#print axioms primitive
#print axioms degree_coprime
#print axioms embed_root
#print axioms embed_conj
#print axioms restrict
#print axioms realMap_compat
#print axioms realMap_D
#print axioms classNumber_coprime
#print axioms minus

end
end Proofs.Beal.VariableFields
