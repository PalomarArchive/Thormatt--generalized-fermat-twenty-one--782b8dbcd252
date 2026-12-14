module

public import Proofs.Beal.VariableConductorKlein
public import Proofs.Beal.VariableConductorGauss
import Mathlib.Tactic

/-! # Two quartic models in conductor 55

Write ξ for the fifth root, t for its real trace, and a² = −11.
The quadratic generators are (1+a)/2 in the imaginary model and
(t + (ξ−ξ⁻¹)a)/2 in the real model.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorQuartic
open NumberField IntermediateField
open VariableAwayFields VariableConductorGenerator VariableConductorFields
open VariableConductorSubfields VariableConductorKlein
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500

scoped instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
scoped instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev Cyclo := CyclotomicField 5 ℚ
abbrev Base := ↥(maximalRealSubfield Cyclo)

scoped instance cyclo : IsCyclotomicExtension {5} ℚ Cyclo :=
  CyclotomicField.isCyclotomicExtension 5 ℚ

scoped instance cycloCM : IsCMField Cyclo :=
  IsCyclotomicExtension.Rat.isCMField Cyclo (S:={5}) ⟨5,rfl,by decide⟩

theorem base_degree : Module.finrank ℚ Base = 2 := by
  have d := Module.finrank_mul_finrank ℚ Base Cyclo
  rw [Algebra.IsQuadraticExtension.finrank_eq_two Base Cyclo,IsCyclotomicExtension.Rat.finrank 5 Cyclo,
    Nat.totient_prime (by decide)] at d
  omega

abbrev ζ := IsCyclotomicExtension.zeta 5 ℚ Cyclo

theorem primitive : IsPrimitiveRoot ζ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ Cyclo

def t : Base :=
  ⟨ζ + ζ⁻¹, by
    intro φ
    have h : (φ ζ)^5 = 1 := by rw [←map_pow,primitive.pow_eq_one,map_one]
    have hc : star (φ ζ) = (φ ζ)⁻¹ :=
      (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h (by decide))).symm
    rw [map_add,map_inv₀,star_add,star_inv₀,hc,inv_inv,add_comm]⟩

def u : 𝓞 Base :=
  ⟨t,isIntegral_algebraMap_iff (B:=Cyclo) |>.mp
    (show IsIntegral ℤ (ζ + ζ⁻¹) from
      (primitive.isIntegral (by decide)).add (primitive.inv.isIntegral (by decide)))⟩

theorem t_eq : t^2 + t - 1 = 0 := by
  apply Subtype.ext
  change (ζ+ζ⁻¹)^2+(ζ+ζ⁻¹)-1 = 0
  have nz := primitive.ne_zero (by decide)
  have eq : (ζ-1)*ζ^2*((ζ+ζ⁻¹)^2+(ζ+ζ⁻¹)-1) = ζ^5-1 := by
    field_simp
    ring
  rw [primitive.pow_eq_one,sub_self] at eq
  exact (mul_eq_zero.mp eq).resolve_left <|
    mul_ne_zero (sub_ne_zero.mpr (primitive.ne_one (by decide))) (pow_ne_zero 2 nz)

theorem t_outside : t ∉ Set.range (algebraMap ℚ Base) := by
  have hi : IsIntegral ℤ t := u.property
  intro h
  obtain ⟨z,hz⟩ := hi.mem_range_ratCast_iff.mp h
  have e := t_eq
  rw [←hz] at e
  have ez : z^2 + z - 1 = 0 := by exact_mod_cast e
  have ee := congrArg (Int.castRingHom (ZMod 2)) ez
  have no : ∀ x : ZMod 2, x^2 + x - 1 ≠ 0 := by decide +kernel
  exact no _ (by simpa only [map_pow,map_add,map_sub,map_one,map_zero] using ee)

structure Model (F : Type*) [Field F] [NumberField F] (e : Bool) where
  ι : Base →+* F
  degree : Module.finrank ℚ F = 4
  galois : IsGalois ℚ F
  v : 𝓞 F
  outside : (v:F) ∉ Set.range ι
  relation : let w := RingOfIntegers.mapRingHom ι u
             v^2 - (if e then w else 1)*v + (if e then 3*w^2-11 else 3) = 0

namespace Model
variable {F : Type*} [Field F] [NumberField F] {e : Bool} (m : Model F e)

def w : 𝓞 F := RingOfIntegers.mapRingHom m.ι u

theorem trace : m.w^2 + m.w - 1 = 0 := by
  have h : u^2 + u - 1 = 0 := RingOfIntegers.ext t_eq
  simpa only [map_add,map_sub,map_pow,map_one,map_zero,w] using
    congrArg (RingOfIntegers.mapRingHom m.ι) h

theorem quadratic : m.v^2 - (if e then m.w else 1)*m.v + (if e then 3*m.w^2-11 else 3) = 0 :=
  m.relation

theorem relative_degree : let _ := m.ι.toAlgebra
    Module.finrank Base F = 2 := by
  let _ := m.ι.toAlgebra
  have := Module.finrank_mul_finrank ℚ Base F
  rw [base_degree,m.degree] at this
  omega

theorem generate : let _ := m.ι.toAlgebra
    Base⟮(m.v:F)⟯ = ⊤ := by
  let _ := m.ι.toAlgebra
  let _ : FiniteDimensional Base F := Module.Finite.of_restrictScalars_finite ℚ _ _
  have hs := isSimpleOrder_of_finrank_prime Base F (by rw [m.relative_degree]; decide)
  apply (hs.eq_bot_or_eq_top _).resolve_left
  intro eq
  exact m.outside (mem_bot.mp (adjoin_simple_eq_bot_iff.mp eq))

end Model

private theorem integral {F : Type*} [Field F] [NumberField F]
    (b d : 𝓞 F) (y : F) (eq : y^2 - (b:F)*y + (d:F) = 0) : IsIntegral ℤ y := by
  open Polynomial in
    refine isIntegral_trans (A:=𝓞 F) y ⟨X^2 - Polynomial.C b*X + Polynomial.C d,?_,?_⟩
  · monicity <;> decide
  · rw [←Polynomial.aeval_def,map_add,map_sub,map_pow,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,
      Polynomial.aeval_C]
    exact eq

private theorem negative_complex {F : Type*} [Field F] {a : F} (sq : a^2 = -11) :
    IsTotallyComplex F := by
  constructor
  intro w
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro h
  have e := congrArg (InfinitePlace.embedding_of_isReal h) sq
  rw [map_pow,map_neg,map_ofNat] at e
  nlinarith [sq_nonneg (InfinitePlace.embedding_of_isReal h a)]

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {11*5} ℚ E]
    (h : Range 11 5) (odd : Odd 5)

private theorem four : IsPrimitiveRoot (4 : ZMod 11) 5 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide +kernel) (by decide))

theorem real : IsTotallyReal (Fixed (C E h odd)) := by
  change IsTotallyReal (Fixed (C E h odd)).toSubfield
  rw [fixed_C]
  infer_instance

private theorem neg (a : K E h) (sq : a^2 = -11) : C E h odd a = -a := by
  have e : C E h odd a ^ 2 = a^2 := by rw [←map_pow,sq,map_neg,map_ofNat]
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
  intro f
  have mem : a ∈ Fixed (C E h odd) := by
    rw [Fixed,mem_fixedField_iff,Subgroup.forall_mem_zpowers]
    exact (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g := C E h odd) (a := a)).mpr f
  let _ := real E h odd
  let _ := negative_complex (a := (⟨a,mem⟩ : Fixed (C E h odd))) (Subtype.ext sq)
  have d := IsTotallyReal.finrank (Fixed (C E h odd))
  rw [IsTotallyComplex.nrRealPlaces_eq_zero] at d
  exact (Module.finrank_pos (R:=ℚ) (M:=Fixed (C E h odd))).ne' d

theorem root : ∃ a : K E h, a^2 = -11 ∧ J E h a = -a := by
  let _ := IsCyclotomicExtension.isGalois {11*5} ℚ E
  let _ := IsGalois.tower_top_of_isGalois ℚ (K E h) E
  obtain ⟨a,sq,n,_⟩ := VariableConductorGauss.exists_root (z_primitive E h)
    (by decide : 11=2*5+1) ⟨2,rfl⟩ four (τ E h) (gen E h) (tau_z E h)
    (j E h) (j_z E h (z_primitive E h).pow_eq_one) (j₀ E h) (compat E h)
  exact ⟨a,by simpa using sq,n⟩

private def i : Base →+* K E h :=
  (incl E h Cyclo).comp (algebraMap Base Cyclo)

private theorem i_trace : i E h t = smallRoot E h + (smallRoot E h)⁻¹ := by
  change incl E h Cyclo (ζ + ζ⁻¹) = _
  rw [map_add,map_inv₀,incl,embed_root]

private theorem i_J (x : Base) : J E h (i E h x) = i E h x :=
  fixes E h Cyclo _

private theorem i_C (x : Base) : C E h odd (i E h x) = i E h x := by
  let _ := cm_K E h odd
  apply (IsCMField.complexConj_eq_self_iff (K E h) _).mpr
  intro φ
  exact x.property (φ.comp (incl E h Cyclo))

private theorem construct (e : Bool) (δ : K E h ≃ₐ[ℚ] K E h)
    (deg : Module.finrank ℚ (Fixed δ) = 4) (fix : ∀ x, δ (i E h x) = i E h x)
    (y : K E h) (fy : δ y = y) (ny : J E h y ≠ y)
    (eq : let t := i E h VariableConductorQuartic.t
          y^2 - (if e then t else 1)*y + (if e then 3*t^2-11 else 3) = 0) :
    Nonempty (Model (Fixed δ) e) := by
  let _ := IsCyclotomicExtension.isAbelianGalois {11*5} ℚ E
  have mem (x : K E h) (hx : δ x = x) : x ∈ Fixed δ := by
    rw [Fixed,mem_fixedField_iff,Subgroup.forall_mem_zpowers]
    exact (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g:=δ) (a:=x)).mpr hx
  let ι := (i E h).codRestrict (Fixed δ) (fun x => mem _ (fix x))
  let u : Fixed δ := ⟨y,mem _ fy⟩
  let t := RingOfIntegers.mapRingHom ι VariableConductorQuartic.u
  let b : 𝓞 (Fixed δ) := if e then t else 1
  let d : 𝓞 (Fixed δ) := if e then 3*t^2-11 else 3
  have rel : u^2 - (b:Fixed δ)*u + (d:Fixed δ) = 0 := by
    apply Subtype.ext
    cases e <;> exact eq
  refine ⟨⟨ι,deg,inferInstance,⟨u,integral b d u rel⟩,?_,?_⟩⟩
  · rintro ⟨x,hx⟩
    have hy : i E h x = y := congrArg (fun a : Fixed δ => (a:K E h)) hx
    apply ny
    rw [←hy,i_J]
  · exact RingOfIntegers.ext rel

theorem real_nonempty : Nonempty (Model (Fixed (C E h odd)) true) := by
  obtain ⟨a,ha,ja⟩ := root E h
  let ξ := smallRoot E h
  let t := i E h VariableConductorQuartic.t
  let y := (t + (ξ - ξ⁻¹)*a)/2
  have jξ : J E h ξ = ξ := fixed_root E h
  have cξ : C E h odd ξ = ξ⁻¹ := C_root E h odd
  have jt : J E h t = t := i_J E h _
  have ct : C E h odd t = t := i_C E h odd _
  refine construct E h true _ (degrees E h odd four rfl).2.1 (i_C E h odd) y ?_ ?_ ?_
  · dsimp only [y]
    rw [map_div₀,map_add,map_mul,map_sub,map_inv₀,cξ,ct,neg E h odd a ha,map_ofNat,inv_inv]
    ring
  · dsimp only [y]
    rw [map_div₀,map_add,map_mul,map_sub,map_inv₀,jξ,jt,ja,map_ofNat]
    intro eq
    have nz : a ≠ 0 := by intro e; rw [e] at ha; norm_num at ha
    have prod : (ξ-ξ⁻¹)*a = 0 := by linear_combination -eq
    have inv := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right nz)
    have bad : 5 ∣ 2 := by
      apply ((smallPrimitive E h).pow_eq_one_iff_dvd 2).mp
      rw [sq]
      exact (congrArg (· * ξ) inv).trans
        (inv_mul_cancel₀ ((smallPrimitive E h).ne_zero (by decide)))
    exact (by decide : ¬5 ∣ 2) bad
  · change y^2 - t*y + (3*t^2-11) = 0
    have u : ξ * ξ⁻¹ = 1 := mul_inv_cancel₀ ((smallPrimitive E h).ne_zero (by decide))
    have v : t = ξ+ξ⁻¹ := i_trace E h
    dsimp only [y]
    rw [v]
    linear_combination (ξ-ξ⁻¹)^2/4 * ha + 11*u

theorem imaginary_nonempty : Nonempty (Model (Fixed (J E h * C E h odd)) false) := by
  obtain ⟨a,ha,ja⟩ := root E h
  refine construct E h false _ (degrees E h odd four rfl).2.2 ?_ ((1+a)/2) ?_ ?_ ?_
  · intro x
    rw [AlgEquiv.mul_apply,i_C,i_J]
  · rw [AlgEquiv.mul_apply,map_div₀,map_add,map_one,map_ofNat,neg E h odd a ha,
      map_div₀,map_add,map_one,map_ofNat,map_neg,ja,neg_neg]
  · rw [map_div₀,map_add,map_one,map_ofNat,ja]
    intro eq
    have bad : a = 0 := by linear_combination -eq
    rw [bad] at ha
    norm_num at ha
  · change ((1+a)/2)^2 - 1*((1+a)/2) + 3 = 0
    linear_combination ha/4

def real_model : Model (Fixed (C E h odd)) true := Classical.choice (real_nonempty E h odd)

def imaginary_model : Model (Fixed (J E h * C E h odd)) false :=
  Classical.choice (imaginary_nonempty E h odd)

theorem Model.totally_complex {F : Type*} [Field F] [NumberField F] (m : Model F false) :
    IsTotallyComplex F := by
  apply negative_complex (a := 2*(m.v:F)-1)
  have eq : (m.v:F)^2 - 1*(m.v:F) + 3 = 0 :=
    congrArg (fun x : 𝓞 F => (x:F)) m.quadratic
  linear_combination 4*eq

theorem imaginary : IsTotallyComplex (Fixed (J E h * C E h odd)) :=
  (imaginary_model E h odd).totally_complex

#print axioms t_outside
#print axioms Model.generate
#print axioms real_nonempty
#print axioms imaginary_nonempty
#print axioms real
#print axioms imaginary

end
end Proofs.Beal.VariableConductorQuartic
