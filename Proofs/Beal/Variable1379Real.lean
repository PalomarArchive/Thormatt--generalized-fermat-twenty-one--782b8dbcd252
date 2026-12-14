module

public import Proofs.Beal.Variable1379RealQuartic
public import Proofs.Beal.Variable755RealPower
import all Proofs.Beal.Variable755RealPower
public import Proofs.Beal.Variable1379Quartic
public import Proofs.Beal.VariableRealFactor
import Mathlib.Tactic

/-! # The real class test for 197

Descent via the degree-four subfield proves the full class number
prime to seven, hence the norm-class condition for the real factor.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Real
open NumberField VariableClassAction VariableRealFactor FractionalIdeal
open VariableQuotient (FI)
open VariableConductorTrace (act extension)
open scoped nonZeroDivisors
open Variable1379Field (K E J)
open Variable1379RealQuartic
open scoped Variable1379Field
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

local instance cm : IsCMField E :=
  IsCyclotomicExtension.Rat.isCMField E (S := {1379}) ⟨1379,rfl,by decide⟩

section Descent
variable {L F : Type*} [Field L] [Field F] [NumberField L] [NumberField F]
  [Algebra L F] [FiniteDimensional L F] [IsGalois L F]

variable [IsCyclotomicExtension {197} ℚ F] {z : F} (hz : IsPrimitiveRoot z 197)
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
  obtain ⟨y,A,eq,hA⟩ := Variable755RealPower.clear_stable I fixed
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
        (IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot 197 hz hs).symm
    conv_lhs at he => arg 2; rw [factor]
    rw [Ideal.map_mul,Ideal.map_pow,hp] at he
    exact he.trans factor
  have stab (δ : Gal(F/L)) (x : 𝓞 F) (hx : x ∈ J) : act δ x ∈ J :=
    (stable δ) ▸ (Ideal.mem_map_of_mem (act δ).toRingHom hx)
  have cop : ∃ u ∈ J, (197:𝓞 F) ∣ 1-u := by
    obtain ⟨x,hx,nx⟩ : ∃ x ∈ J, ¬hz.toInteger-1 ∣ x := by
      by_contra! all
      exact nd (Ideal.dvd_iff_le.mpr fun x hx => Ideal.mem_span_singleton.mpr (all x hx))
    obtain ⟨a,b,hab⟩ := IsCyclotomicExtension.Rat.isCoprime_of_not_zeta_sub_one_dvd 197 hz nx
    exact ⟨b*x,J.mul_mem_left _ hx,a,by rw [←hab,add_sub_cancel_right,mul_comm,Nat.cast_ofNat]⟩
  have root : hz.toInteger^197 = 1 := RingOfIntegers.ext hz.pow_eq_one
  have inv : hz.toInteger^196 * hz.toInteger = 1 := by rw [←pow_succ]; exact root
  refine ⟨y * algebraMap (𝓞 F) F ((hz.toInteger-1)^(multiplicity P A)),J,?_,
    VariableConductorTrace.descended L J stab root inv (sep hz) cop⟩
  conv_lhs => rw [eq,factor,coeIdeal_mul]
  rw [map_mul,←coeIdeal_span_singleton,
    ←Ideal.span_singleton_pow,mul_assoc]

include hz in
theorem stable (g : Gal(F/L)) (hg : ∀ δ, δ ∈ Subgroup.zpowers g)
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

variable (s : K ≃+* K)
    (fix : ∀ x : K, IsCMField.complexConj E (J (x:E)) = (x:E) → s x = x)
    (inv : ∀ x : ClassGroup (𝓞 K), x^7=1 → action K s x = x⁻¹)

include fix inv in
theorem class_number : Nat.Coprime 7 (classNumber B) := by
  have per : τ^49 = 1 := by
    have card : Nat.card Gal(B/C) = 49 := (IsGalois.card_aut_eq_finrank C B).trans degree
    have e : τ ^ Nat.card Gal(B/C) = 1 := pow_card_eq_one'
    rwa [card] at e
  exact Variable755RealPower.class_number_coprime τ gen (k:=2) per
    (fun u _ => Variable1379Quartic.norms prim degree τ gen (τ_pow prim.pow_eq_one) four u)
    (stable prim τ gen (quartic s fix inv))

include fix inv in
theorem norm_classes : NormClasses 7 (CyclotomicField 197 ℚ) :=
  NormClasses.of_full (class_number s fix inv)

#print axioms class_number
#print axioms norm_classes
end
end Proofs.Beal.Variable1379Real
