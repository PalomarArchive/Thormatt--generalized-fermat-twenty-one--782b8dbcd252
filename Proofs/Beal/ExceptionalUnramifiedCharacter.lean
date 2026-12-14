module

public import Proofs.Beal.ExceptionalKummerRadical
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.RamificationInertia.Ramification
import all Proofs.Beal.VariableTransfer
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # Realizing order-five characters in an unramified Galois extension -/

@[expose] public section
namespace Proofs.Beal.ExceptionalUnramifiedCharacter
open NumberField IsDedekindDomain VariableLocalization VariableExclusion
noncomputable section
set_option maxHeartbeats 1600000
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

abbrev Character (K L : Type*) [Field K] [Field L] [Algebra K L] :=
  (L ≃ₐ[K] L) →* rootsOfUnity 5 K

def value (χ : Character K L) (g : L ≃ₐ[K] L) : K := ((χ g : Kˣ) : K)

theorem value_five (χ : Character K L) (g : L ≃ₐ[K] L) : value χ g ^ 5 = 1 := by
  exact congrArg Units.val (χ g).property

/-- A single eigenvector realizes the entire character. -/
theorem eigenvector [FiniteDimensional K L] (χ : Character K L) : ∃ y : Lˣ, ∀ g : L ≃ₐ[K] L,
    g (y:L) = algebraMap K L (value χ g) * y := by
  let f : (L ≃ₐ[K] L) →* Lˣ := (Units.map (algebraMap K L).toMonoidHom).comp
    ((rootsOfUnity 5 K).subtype.comp χ)
  have coc : groupCohomology.IsMulCocycle₁ ⇑f := by
    intro g h
    have fixed : g • f h = f h := Units.ext (g.commutes _)
    rw [map_mul,fixed,mul_comm (f g)]
  obtain ⟨y,hy⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f coc
  use y
  intro g
  have h := congrArg Units.val (hy g)
  rw [Units.val_div_eq_div_val] at h
  change g (y:L) / y = algebraMap K L (value χ g) at h
  exact (div_eq_iff y.ne_zero).mp h

theorem radicand [FiniteDimensional K L] [IsGalois K L] (χ : Character K L) (y : Lˣ)
    (eig : ∀ g : L ≃ₐ[K] L, g (y:L) = algebraMap K L (value χ g) * y) :
    ∃ x : Kˣ, algebraMap K L (x:K) = (y:L)^5 := by
  have fixed (g : L ≃ₐ[K] L) : g ((y:L)^5) = (y:L)^5 := by
    rw [map_pow,eig,mul_pow,← map_pow,value_five,map_one,one_mul]
  obtain ⟨x,hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=K) (y.val^5)).mpr fixed
  have h : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact (pow_ne_zero 5 y.ne_zero) hx.symm
  exact ⟨Units.mk0 x h,hx⟩

/-- A fifth power downstairs makes the original character trivial whenever
    all five roots of unity are already in the base. -/
theorem trivial_of_power {ζ : K} (hz : IsPrimitiveRoot ζ 5) (χ : Character K L) (y : Lˣ)
    (eig : ∀ g : L ≃ₐ[K] L, g (y:L) = algebraMap K L (value χ g) * y)
    (z : K) (pow : (algebraMap K L z)^5 = (y:L)^5) : χ = 1 := by
  have nz : algebraMap K L z ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at pow; exact (pow_ne_zero 5 y.ne_zero) pow.symm
  have hz' := hz.map_of_injective (algebraMap K L).injective
  have ratio : ((y:L)/algebraMap K L z)^5 = 1 := by rw [div_pow,pow,div_self (pow_ne_zero 5 y.ne_zero)]
  obtain ⟨k,_,hk⟩ := hz'.eq_pow_of_pow_eq_one ratio
  have hy : (y:L) = algebraMap K L (ζ^k*z) := by
    rw [map_mul,map_pow,hk,div_mul_cancel₀ _ nz]
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K L).injective
  change algebraMap K L (value χ g) = algebraMap K L 1
  rw [map_one]
  apply mul_right_cancel₀ y.ne_zero
  rw [← eig,hy,g.commutes,one_mul]

/-- Conjugation by the lift transports the character to the inverse after
    applying the base action to its roots of unity. -/
def Twists (χ : Character K L) (σ : K ≃+* K) (τ : L ≃+* L) : Prop :=
  ∀ g : L ≃ₐ[K] L, ∃ f : L ≃ₐ[K] L, (∀ z, g (τ z) = τ (f z)) ∧
    σ (value χ f) * value χ g = 1

theorem inverted_class [FiniteDimensional K L] [IsGalois K L]
    (χ : Character K L) (σ : K ≃+* K) (τ : L ≃+* L)
    (extendsBase : ∀ z, τ (algebraMap K L z) = algebraMap K L (σ z))
    (twist : Twists χ σ τ) (y : Lˣ) (eig : ∀ g : L ≃ₐ[K] L,
      g (y:L) = algebraMap K L (value χ g) * y)
    (x : Kˣ) (pow : algebraMap K L (x:K) = (y:L)^5) :
    powerMap 5 σ.toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹ := by
  have fixed (g : L ≃ₐ[K] L) : g (τ (y:L)*y) = τ (y:L)*y := by
    obtain ⟨f,hf,one⟩ := twist g
    rw [map_mul,hf,eig,eig,map_mul,extendsBase,mul_mul_mul_comm,← map_mul,one,map_one,one_mul]
  obtain ⟨b,hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=K) (τ (y:L)*y)).mpr fixed
  have eq : σ (x:K)*(x:K) = b^5 := by
    apply (algebraMap K L).injective
    rw [map_mul,← extendsBase,pow,map_pow,map_pow,hb,mul_pow]
  apply eq_inv_of_mul_eq_one_left
  change powerClass 5 ((Units.map σ.toMonoidHom) x) * powerClass 5 x = 1
  rw [← map_mul,VariableDetection.trivial_iff]
  exact ⟨b,eq⟩

section ClassCharacter
variable {A M : Type*} [CommGroup A] [Finite A] [CommGroup M]

/-- A nonzero j-negative, c-positive fifth-torsion class forces a surjective
character with the same two signs. Its value on the given class need not be nontrivial. -/
theorem exists_character (j c : MulAut A)
    (jj : ∀ z, j (j z) = z) (cc : ∀ z, c (c z) = z) (jc : ∀ z, j (c z) = c (j z))
    (card : Nat.card M = 5) (x : A) (five : x^5 = 1) (nontrivial : x ≠ 1)
    (jx : j x = x⁻¹) (cx : c x = x) :
    ∃ η : A →* M, Function.Surjective η ∧ (∀ z, η (j z) = (η z)⁻¹) ∧
      (∀ z, η (c z) = η z) := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let D : A →* A := (MonoidHom.id A * c.toMonoidHom) /
    (j.toMonoidHom * c.toMonoidHom.comp j.toMonoidHom)
  have formula (z : A) : D z = z * c z / (j z * c (j z)) := rfl
  have negative (z : A) : D (j z) = (D z)⁻¹ := by rw [formula,formula,jj,inv_div]
  have positive (z : A) : D (c z) = D z := by rw [formula,formula,cc,jc,cc,mul_comm (c z) z,mul_comm (c (j z)) (j z)]
  have fourth : D x = x^4 := by rw [formula,jx,cx,map_inv,cx]; simp [div_eq_mul_inv, pow_succ, mul_assoc]
  have order : orderOf (D.rangeRestrict x) = 5 := by
    apply orderOf_eq_prime
    · rw [← map_pow,five,map_one]
    · intro h
      have e : D x = 1 := congrArg Subtype.val h
      rw [fourth] at e
      exact nontrivial (by simpa [pow_succ x 4,e] using five)
  have divides : 5 ∣ Nat.card D.range := order ▸ orderOf_dvd_natCard (D.rangeRestrict x)
  obtain ⟨H,hi,hN⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card divides
  let q := QuotientGroup.mk' H
  let e : (D.range ⧸ H) ≃* M := mulEquivOfPrimeCardEq (H.index_eq_card.symm.trans hi) card
  let f := e.toMonoidHom.comp q
  use f.comp D.rangeRestrict
  refine ⟨e.surjective.comp ((QuotientGroup.mk'_surjective H).comp D.rangeRestrict_surjective), ?_, ?_⟩
  · intro z
    change f (D.rangeRestrict (j z)) = (f (D.rangeRestrict z))⁻¹
    rw [← map_inv]
    exact congrArg f (Subtype.ext (negative z))
  · intro z
    exact congrArg f (Subtype.ext (positive z))

end ClassCharacter

/-- Equivariance of Artin lets a class-group character compute the twist rule
for the corresponding Galois character. -/
theorem twist_of_artin {A : Type*} [Group A] (art : A ≃* (L ≃ₐ[K] L))
    (a : MulAut A) (σ : K ≃+* K) (τ : L ≃+* L)
    (equivariant : ∀ v z, art (a v) (τ z) = τ (art v z))
    (η : A →* rootsOfUnity 5 K)
    (sign : ∀ v, σ (((η v : Kˣ) : K)) * (((η (a v) : Kˣ) : K)) = 1) :
    Twists (η.comp art.symm.toMonoidHom) σ τ := by
  intro g
  let v := a.symm (art.symm g)
  have eq : art (a v) = g := by simp [v]
  refine ⟨art v, ?_, ?_⟩
  · intro z
    rw [← eq]
    exact equivariant v z
  · rw [← eq]
    simpa [value] using sign v

section Valuation
variable [NumberField K] [NumberField L]

/-- This also covers places over five. It only uses ramification index one. -/
theorem valuations (unram : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (x : Kˣ) (y : Lˣ) (eq : algebraMap K L (x:K) = (y:L)^5)
    (v : HeightOneSpectrum (𝓞 K)) : (5:ℤ) ∣ WithZero.log (v.valuation K (x:K)) := by
  obtain ⟨Q,_,hQ⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q,inferInstance,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  let _ : w.asIdeal.LiesOver v.asIdeal := hQ
  let _ := unram w
  have he := v.valuation_liesOver (K:=K) (L:=L) w (x:K)
  rw [Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 K),pow_one,eq,map_pow] at he
  rw [he,WithZero.log_pow,nsmul_eq_mul]
  exact dvd_mul_right _ _

/-- Every character with the two specified twist rules is trivial if the
    odd singular classes in the base vanish. -/
theorem character_trivial [FiniteDimensional K L] [IsGalois K L]
    {ζ : K} (hz : IsPrimitiveRoot ζ 5) (χ : Character K L)
    (unram : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (j c : K ≃+* K) (J C : L ≃+* L)
    (ej : ∀ z, J (algebraMap K L z) = algebraMap K L (j z))
    (ec : ∀ z, C (algebraMap K L z) = algebraMap K L (c z))
    (tj : Twists χ j J) (tc : Twists χ c C)
    (singular : ∀ x : Kˣ,
      (∀ v : HeightOneSpectrum (𝓞 K), (5:ℤ) ∣ WithZero.log (v.valuation K (x:K))) →
      powerMap 5 j.toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹ →
      powerMap 5 c.toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹ →
      ∃ z : K, (x:K) = z^5) : χ = 1 := by
  obtain ⟨y,eig⟩ := eigenvector χ
  obtain ⟨x,hx⟩ := radicand χ y eig
  obtain ⟨z,hz'⟩ := singular x (valuations unram x y hx)
    (inverted_class χ j J ej tj y eig x hx) (inverted_class χ c C ec tc y eig x hx)
  exact trivial_of_power hz χ y eig z (by rw [← map_pow,← hz',hx])

/-- The class action on integral representatives agrees with Mathlib's
class group equivalence, as used in the equivariant Artin theorem. -/
theorem action_eq (σ : K ≃+* K) :
    VariableClassAction.action K σ = ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ) := by
  ext x
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective x
  rw [ClassGroup.mulEquiv_mk0,← ClassGroup.mk_mk0 K,VariableClassAction.action_mk,
    ← ClassGroup.mk_mk0 K]
  apply congrArg (ClassGroup.mk K)
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv K K (RingOfIntegers.mapRingEquiv σ)
    (FractionalIdeal.mk0 K I).val = _
  rw [FractionalIdeal.coe_mk0,VariableTransfer.transport,FractionalIdeal.coe_mk0]
  rfl

/-- Artin reciprocity plus odd singular-class vanishing excludes all
j-negative, c-positive ideal classes killed by five. -/
theorem even_class_trivial [FiniteDimensional K L] [IsGalois K L]
    {ζ : K} (hz : IsPrimitiveRoot ζ 5)
    (art : ClassGroup (𝓞 K) ≃* (L ≃ₐ[K] L))
    (unram : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (j c : K ≃+* K) (J C : L ≃+* L)
    (ej : ∀ z, J (algebraMap K L z) = algebraMap K L (j z))
    (ec : ∀ z, C (algebraMap K L z) = algebraMap K L (c z))
    (aj : ∀ v z, art (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv j) v) (J z) = J (art v z))
    (ac : ∀ v z, art (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv c) v) (C z) = C (art v z))
    (jj : j*j=1) (cc : c*c=1) (jc : j*c=c*j)
    (jμ : ∀ v : rootsOfUnity 5 K, j ((v : Kˣ) : K) = (v : Kˣ))
    (cμ : ∀ v : rootsOfUnity 5 K, c ((v : Kˣ) : K) = ((v : Kˣ) : K)⁻¹)
    (singular : ∀ x : Kˣ,
      (∀ v : HeightOneSpectrum (𝓞 K), (5:ℤ) ∣ WithZero.log (v.valuation K (x:K))) →
      powerMap 5 j.toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹ →
      powerMap 5 c.toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹ →
      ∃ z : K, (x:K) = z^5)
    (x : ClassGroup (𝓞 K)) (five : x^5=1)
    (hj : VariableClassAction.action K j x = x⁻¹)
    (hc : VariableClassAction.action K c x = x) : x=1 := by
  classical
  by_contra h
  let a := VariableClassAction.action K
  have comp (f g : K ≃+* K) (v : ClassGroup (𝓞 K)) :
      a f (a g v) = a (f*g) v := by rw [map_mul]; rfl
  obtain ⟨η,onto,negative,positive⟩ := exists_character (a j) (a c)
    (fun z => by rw [comp,jj,map_one]; rfl)
    (fun z => by rw [comp,cc,map_one]; rfl)
    (fun z => by rw [comp,comp,jc]) hz.card_rootsOfUnity x five h hj hc
  have tj := twist_of_artin art (a j) j J (by simpa only [a,action_eq] using aj) η (fun v => by
    rw [jμ,negative]; exact congrArg (fun b : rootsOfUnity 5 K => ((b : Kˣ) : K)) (mul_inv_cancel (η v)))
  have tc := twist_of_artin art (a c) c C (by simpa only [a,action_eq] using ac) η (fun v => by
    rw [cμ,positive]; exact inv_mul_cancel₀ (η v : Kˣ).ne_zero)
  have trivial := character_trivial hz (η.comp art.symm.toMonoidHom) unram j c J C ej ec tj tc singular
  have one (v : rootsOfUnity 5 K) : v=1 := by
    obtain ⟨b,rfl⟩ := onto v
    simpa using DFunLike.congr_fun trivial (art b)
  have card := Nat.card_eq_one_iff_exists.mpr ⟨1,one⟩
  rw [hz.card_rootsOfUnity] at card
  contradiction

/-- Arithmetic input furnished by an equivariant Hilbert class field. -/
structure Reciprocity (K L : Type*) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] where
  art : ClassGroup (𝓞 K) ≃* (L ≃ₐ[K] L)
  unram : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal
  lift : ∀ σ : K ≃+* K, ∃ τ : L ≃+* L,
    (∀ z, τ (algebraMap K L z) = algebraMap K L (σ z)) ∧
    ∀ v z, art (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ) v) (τ z) = τ (art v z)

open ExceptionalClassAction IsCyclotomicExtension.Rat

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Specialize the two characters to the actual cyclotomic involutions.
The cardinal inequality follows by identifying the even piece with a singleton. -/
theorem reflection_of_reciprocity {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p*5} ℚ K] [IsCMField K]
    [FiniteDimensional K L] [IsGalois K L] (hp : 5<p) (data : Reciprocity K L)
    (singular : ∀ x : Kˣ,
      (∀ v : HeightOneSpectrum (𝓞 K), (5:ℤ) ∣ WithZero.log (v.valuation K (x:K))) →
      powerMap 5 (VariableFields.j K hp).toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹ →
      powerMap 5 (IsCMField.complexConj K).toRingHom (powerClass 5 x) = (powerClass 5 x)⁻¹ →
      ∃ z : K, (x:K) = z^5) : Reflection p K (VariableFields.exponent hp) := by
  let j := VariableFields.j K hp
  let c := (IsCMField.complexConj K).toRingEquiv
  let e := VariableFields.exponent hp
  let φ := (forget K).comp (galEquivZMod (p*5) K).symm.toMonoidHom
  have eqj : φ e = j := rfl
  have eqc : φ (-1) = c := congrArg AlgEquiv.toRingEquiv (conjugation p K)
  have jj : j*j=1 := by
    rw [← eqj,← map_mul,show e*e=1 from Units.ext (VariableFields.residue_square hp),map_one]
  have cc : c*c=1 := by rw [← eqc,← map_mul,neg_one_mul,neg_neg,map_one]
  have jc : j*c=c*j := by rw [← eqj,← eqc,← map_mul,← map_mul]; exact congrArg φ (mul_comm e (-1))
  have jμ (v : rootsOfUnity 5 K) : j ((v:Kˣ):K) = (v : Kˣ) :=
    VariableFields.j_xi K hp (congrArg Units.val v.property)
  have cμ (v : rootsOfUnity 5 K) : c ((v:Kˣ):K) = ((v:Kˣ):K)⁻¹ := by
    let embed : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply embed.injective
    rw [map_inv₀]
    change embed (IsCMField.complexConj K _) = _
    rw [IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    apply Complex.norm_eq_one_of_pow_eq_one (n:=5) _ (by decide)
    rw [← map_pow,show ((v:Kˣ):K)^5=1 from congrArg Units.val v.property,map_one]
  obtain ⟨J,ej,aj⟩ := data.lift j
  obtain ⟨C,ec,ac⟩ := data.lift c
  have even (y : Piece p K e false) : y.val=0 := by
    obtain ⟨x,five,hj,hc⟩ := y
    have je : VariableClassAction.action K j x.toMul = x.toMul⁻¹ := by
      change VariableClassAction.action K (φ e⁻¹) x.toMul = x.toMul⁻¹ at hj
      rwa [show e⁻¹=e from Units.ext rfl,eqj] at hj
    have ce : VariableClassAction.action K c x.toMul = x.toMul := by
      change VariableClassAction.action K (φ ((-1 : G p)⁻¹)) x.toMul = x.toMul at hc
      rwa [inv_neg_one,eqc] at hc
    exact congrArg Additive.ofMul (even_class_trivial (VariableFields.xi_primitive K hp)
      data.art data.unram j c J C ej ec aj ac jj cc jc jμ cμ singular x.toMul five je ce)
  let zeroPiece (b : Bool) : Piece p K e b :=
    ⟨0,by rw [nsmul_zero],by rw [map_zero,neg_zero],by rw [map_zero,neg_zero,ite_self]⟩
  have one : Nat.card (Piece p K e false)=1 := Nat.card_eq_one_iff_exists.mpr
    ⟨zeroPiece false,fun x => Subtype.ext (even x)⟩
  let _ : Nonempty (Piece p K e true) := ⟨zeroPiece true⟩
  change Nat.card (Piece p K e false) ≤ Nat.card (Piece p K e true)
  rw [one]
  exact Nat.card_pos

end Valuation
end
end Proofs.Beal.ExceptionalUnramifiedCharacter
