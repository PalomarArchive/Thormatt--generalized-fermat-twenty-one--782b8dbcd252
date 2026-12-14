module

public import Proofs.Beal.Variable203Quartic
public import Proofs.Beal.Variable203Field
public import Proofs.Beal.VariableConductorReal
import all Proofs.Beal.VariableTransfer
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # The norm-class test at conductor 29

The degree-four field embeds in the tame layer at 203 with relative
index six. To go back up the cyclic extension of degree seven, remove
the principal prime over 29 from an invariant ideal and descend by trace.
The norm hypothesis on units is supplied by the calculation at 2843.
-/

@[expose] public section
namespace Proofs.Beal.Variable203Real
open NumberField VariableClassAction VariableRealFactor FractionalIdeal Finset
open VariableQuotient (FI)
open VariableConductorTrace (act extension)
open Variable203Quartic
open Variable203Field (K E)
open scoped Variable203Field nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

section Embed

abbrev ζ := IsCyclotomicExtension.zeta 29 ℚ B
theorem prim : IsPrimitiveRoot ζ 29 := IsCyclotomicExtension.zeta_spec 29 ℚ B

def inc : B →+* E :=
  VariableAwayFields.embed E prim (VariableAwayFields.z_primitive E Variable203Field.h)

theorem equivariant (x : B) : Variable203Field.σ (inc x) = inc (σ x) := by
  have eq : (Variable203Field.σ.toRingHom.comp inc).toRatAlgHom =
      (inc.comp σ.toRingHom).toRatAlgHom := by
    apply (prim.powerBasis ℚ).algHom_ext
    rw [prim.powerBasis_gen ℚ]
    change Variable203Field.σ (inc ζ) = inc (σ ζ)
    have he : inc ζ ^ 29 = 1 := by rw [←map_pow,prim.pow_eq_one,map_one]
    have hg : inc ζ ^ 203 = 1 := by
      change inc ζ ^ (29 * 7) = 1
      rw [pow_mul,he,one_pow]
    rw [Variable203Field.σ_pow hg,σ_pow prim.pow_eq_one,map_pow]
    exact pow_eq_pow_of_modEq (by decide : 190 ≡ 16 [MOD 29]) he
  exact DFunLike.congr_fun eq x

def embed : C →+* K where
  toFun x := ⟨inc x, (Variable203Field.mem_base _).mpr (by
    rw [equivariant,(mem_base _).mp x.property])⟩
  map_one' := Subtype.ext (map_one inc)
  map_zero' := Subtype.ext (map_zero inc)
  map_add' x y := Subtype.ext (map_add inc _ _)
  map_mul' x y := Subtype.ext (map_mul inc _ _)

theorem quartic (classes : Nat.Coprime 7 (classNumber K)) :
    Nat.Coprime 7 (classNumber C) := by
  let _ : Algebra C K := embed.toAlgebra
  let _ : IsScalarTower ℚ C K := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast,map_ratCast]
  let _ : FiniteDimensional C K := Module.Finite.of_restrictScalars_finite ℚ C _
  have h := Module.finrank_mul_finrank ℚ C K
  rw [four,Variable203Field.degree] at h
  exact VariableTransfer.classNumber_coprime (C:=C) (E:=K)
    (by rw [show Module.finrank C K = 6 by omega]; decide) classes
end Embed

section Descent
variable {L F : Type*} [Field L] [Field F] [NumberField L] [NumberField F]
  [Algebra L F] [FiniteDimensional L F] [IsGalois L F]

omit [IsGalois L F] [NumberField L] in
/-- Clearing the product of conjugates of the denominator works for
a relative Galois group just as for the full group over ℚ. -/
private theorem clear_stable (I : (FI F)ˣ)
    (fixed : ∀ δ : Gal(F/L), ideal F δ.toRingEquiv I = I) :
    ∃ (a : F) (J : Ideal (𝓞 F)), (I:FI F) = spanSingleton (𝓞 F)⁰ a * (J:FI F) ∧
      ∀ δ : Gal(F/L), J.map (act δ).toRingHom = J := by
  classical
  let A := (I:FI F)
  let b : 𝓞 F := A.den
  let d := ∏ δ : Gal(F/L), act δ b
  have nb : b ≠ 0 := nonZeroDivisors.coe_ne_zero A.den
  have nd : d ≠ 0 := prod_ne_zero_iff.mpr fun δ _ he =>
    nb ((act δ).injective (he.trans (map_zero _).symm))
  have ne : (d:F) ≠ 0 := fun he => nd (RingOfIntegers.ext he)
  have stable (δ : Gal(F/L)) : act δ d = d := by
    dsimp only [d]
    rw [map_prod]
    exact Equiv.prod_comp (Equiv.mulLeft δ) (fun γ : Gal(F/L) => act γ b)
  have dvd : b ∣ d := dvd_prod_of_mem (fun δ : Gal(F/L) => act δ b) (mem_univ 1)
  obtain ⟨u,hu⟩ := dvd
  let J := Ideal.span ({u} : Set (𝓞 F)) * A.num
  have eq : (J:FI F) = spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d) * A := by
    rw [hu,map_mul,map_mul,mul_comm (spanSingleton _ (algebraMap (𝓞 F) F b)),mul_assoc]
    dsimp only [J,b]
    rw [den_mul_self_eq_num',coeIdeal_mul,coeIdeal_span_singleton]
  refine ⟨(algebraMap (𝓞 F) F d)⁻¹,J,?_,?_⟩
  · rw [eq,←mul_assoc,←map_mul,inv_mul_cancel₀ ne,map_one,one_mul]
  intro δ
  apply (FractionalIdeal.coeIdeal_inj (K:=F)).mp
  rw [←VariableTransfer.transport,eq,map_mul,ringEquivOfRingEquiv_spanSingleton,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap,stable]
  exact congrArg (spanSingleton (𝓞 F)⁰ (d:F) * ·) (congrArg Units.val (fixed δ))

variable [IsCyclotomicExtension {29} ℚ F] {z : F} (hz : IsPrimitiveRoot z 29)
include hz in
omit [FiniteDimensional L F] [IsGalois L F] in
private theorem sep (δ : Gal(F/L)) (fixed : act δ hz.toInteger = hz.toInteger) :
    δ = 1 := by
  have eq : (δ.restrictScalars ℚ).toAlgHom = (1:Gal(F/ℚ)).toAlgHom := by
    apply (hz.powerBasis ℚ).algHom_ext
    rw [hz.powerBasis_gen ℚ]
    exact congrArg (fun a : 𝓞 F => (a:F)) fixed
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun eq x)

include hz in
private theorem remove (I : (FI F)ˣ)
    (fixed : ∀ δ : Gal(F/L), ideal F δ.toRingEquiv I = I) :
    ∃ (a : F) (J : Ideal (𝓞 F)), (I:FI F) = spanSingleton (𝓞 F)⁰ a * (J:FI F) ∧
      extension L J = J := by
  obtain ⟨y,A,eq,hA⟩ := clear_stable I fixed
  have ne : A ≠ 0 := by
    intro he
    exact I.ne_zero (by rw [eq,he]; simp)
  let P := Ideal.span ({hz.toInteger-1} : Set (𝓞 F))
  have prime : Prime P := Ideal.prime_span_singleton_iff.mpr hz.zeta_sub_one_prime'
  obtain ⟨J,factor,nd⟩ := (prime.finiteMultiplicity_iff_ne_zero.mpr ne).exists_eq_pow_mul_and_not_dvd
  have stable (δ : Gal(F/L)) : J.map (act δ).toRingHom = J := by
    apply mul_left_cancel₀ (pow_ne_zero (multiplicity P A) prime.ne_zero)
    have he := hA δ
    have hp : P.map (act δ).toRingHom = P := by
      have hs := hz.map_of_injective δ.injective
      rw [show P = Ideal.span {hz.toInteger-1} from rfl,Ideal.map_span,Set.image_singleton,
        map_sub,map_one]
      exact Ideal.span_singleton_eq_span_singleton.mpr
        (IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot 29 hz hs).symm
    conv_lhs at he => arg 2; rw [factor]
    rw [Ideal.map_mul,Ideal.map_pow,hp] at he
    exact he.trans factor
  have stab (δ : Gal(F/L)) (x : 𝓞 F) (hx : x ∈ J) : act δ x ∈ J :=
    (stable δ) ▸ (Ideal.mem_map_of_mem (act δ).toRingHom hx)
  have cop : ∃ u ∈ J, (29:𝓞 F) ∣ 1-u := by
    obtain ⟨x,hx,nx⟩ : ∃ x ∈ J, ¬hz.toInteger-1 ∣ x := by
      by_contra! all
      exact nd (Ideal.dvd_iff_le.mpr fun x hx => Ideal.mem_span_singleton.mpr (all x hx))
    obtain ⟨a,b,hab⟩ := IsCyclotomicExtension.Rat.isCoprime_of_not_zeta_sub_one_dvd 29 hz nx
    exact ⟨b*x,J.mul_mem_left _ hx,a,by rw [←hab,add_sub_cancel_right,mul_comm,Nat.cast_ofNat]⟩
  have root : hz.toInteger^29 = 1 := RingOfIntegers.ext hz.pow_eq_one
  have inv : hz.toInteger^28 * hz.toInteger = 1 := by rw [←pow_succ]; exact root
  refine ⟨y * algebraMap (𝓞 F) F ((hz.toInteger-1)^(multiplicity P A)),J,?_,
    VariableConductorTrace.descended L J stab root inv (sep hz) cop⟩
  conv_lhs => rw [eq,factor,coeIdeal_mul]
  rw [map_mul,←coeIdeal_span_singleton,
    ←Ideal.span_singleton_pow,mul_assoc]

include hz in
private theorem stable (g : Gal(F/L)) (hg : ∀ δ, δ ∈ Subgroup.zpowers g)
    (classes : Nat.Coprime 7 (classNumber L)) (I : (FI F)ˣ)
    (fixed : ideal F g.toRingEquiv I = I) (kill : ClassGroup.mk F I ^ 7 = 1) :
    ClassGroup.mk F I = 1 := by
  have all (δ : Gal(F/L)) : ideal F δ.toRingEquiv I = I := by
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg δ)
    change ideal F (g^n).toRingEquiv I = I
    induction n with
    | zero => exact ideal_one F I
    | succ n ih =>
      rw [pow_succ']
      change ideal F (g.toRingEquiv * (g^n).toRingEquiv) I = I
      rw [ideal_mul,ih,fixed]
  obtain ⟨a,J,he,hd⟩ := remove hz I all
  have nj : (J:FI F) ≠ 0 := by
    intro e
    exact I.ne_zero (by rw [he,e,mul_zero])
  let U := Units.mk0 (J:FI F) nj
  have same : ClassGroup.mk F I = ClassGroup.mk F U := by
    rw [←div_eq_one,←map_div,ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff]
    refine ⟨a,?_⟩
    rw [Units.val_div_eq_div_val]
    exact (div_eq_iff nj).mpr he
  have ann := VariableConductorIdeals.annihilated L (J:=U) rfl hd
  rw [←same] at ann
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←classes]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill) (orderOf_dvd_of_pow_eq_one ann)

end Descent

theorem class_number (classes : Nat.Coprime 7 (classNumber K)) :
    Nat.Coprime 7 (classNumber B) := by
  have per : τ^7 = 1 := by
    have card : Nat.card Gal(B/C) = 7 := (IsGalois.card_aut_eq_finrank C B).trans degree
    have e : τ ^ Nat.card Gal(B/C) = 1 := pow_card_eq_one'
    rwa [card] at e
  exact VariableConductorAmbiguous.class_number_coprime τ gen per
    (fun u _ => norms prim degree τ gen (τ_pow prim.pow_eq_one) four u)
    (stable prim τ gen (quartic classes))

theorem norm_classes (classes : Nat.Coprime 7 (classNumber K)) :
    NormClasses 7 B := NormClasses.of_full (class_number classes)

#print axioms quartic
#print axioms class_number
#print axioms norm_classes
end
end Proofs.Beal.Variable203Real
