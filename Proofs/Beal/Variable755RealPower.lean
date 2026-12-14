module

public import Proofs.Beal.Variable755Power
import all Proofs.Beal.VariableConductorAmbiguous
import all Proofs.Beal.VariableTransfer
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # Removing the single ramified prime over 151

The prime over 151 is principal. An invariant ideal with this factor
removed descends by trace to the smaller field. The fixed-point
argument applies to an arbitrary cyclic group of prime-power order.
-/

@[expose] public section
namespace Proofs.Beal.Variable755RealPower
open NumberField VariableClassAction FractionalIdeal Finset
open VariableQuotient (FI)
open VariableConductorTrace (act extension)
open VariableConductorAmbiguous (fixed_ratio make_stable action_period)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

local instance : Fact (Nat.Prime 151) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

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

variable [IsCyclotomicExtension {151} ℚ F] {z : F} (hz : IsPrimitiveRoot z 151)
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
        (IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot 151 hz hs).symm
    conv_lhs at he => arg 2; rw [factor]
    rw [Ideal.map_mul,Ideal.map_pow,hp] at he
    exact he.trans factor
  have stab (δ : Gal(F/L)) (x : 𝓞 F) (hx : x ∈ J) : act δ x ∈ J :=
    (stable δ) ▸ (Ideal.mem_map_of_mem (act δ).toRingHom hx)
  have cop : ∃ u ∈ J, (151:𝓞 F) ∣ 1-u := by
    obtain ⟨x,hx,nx⟩ : ∃ x ∈ J, ¬hz.toInteger-1 ∣ x := by
      by_contra! all
      exact nd (Ideal.dvd_iff_le.mpr fun x hx => Ideal.mem_span_singleton.mpr (all x hx))
    obtain ⟨a,b,hab⟩ := IsCyclotomicExtension.Rat.isCoprime_of_not_zeta_sub_one_dvd 151 hz nx
    exact ⟨b*x,J.mul_mem_left _ hx,a,by rw [←hab,add_sub_cancel_right,mul_comm,Nat.cast_ofNat]⟩
  have root : hz.toInteger^151 = 1 := RingOfIntegers.ext hz.pow_eq_one
  have inv : hz.toInteger^150 * hz.toInteger = 1 := by rw [←pow_succ]; exact root
  refine ⟨y * algebraMap (𝓞 F) F ((hz.toInteger-1)^(multiplicity P A)),J,?_,
    VariableConductorTrace.descended L J stab root inv (sep hz) cop⟩
  conv_lhs => rw [eq,factor,coeIdeal_mul]
  rw [map_mul,←coeIdeal_span_singleton,
    ←Ideal.span_singleton_pow,mul_assoc]

include hz in
theorem stable (g : Gal(F/L)) (hg : ∀ δ, δ ∈ Subgroup.zpowers g)
    (classes : Nat.Coprime 5 (classNumber L)) (I : (FI F)ˣ)
    (fixed : ideal F g.toRingEquiv I = I) (kill : ClassGroup.mk F I ^ 5 = 1) :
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

variable {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E]
  [Algebra K E] [FiniteDimensional K E] [IsGalois K E] {q : ℕ}
variable (τ : Gal(E/K)) (gen : ∀ σ, σ ∈ Subgroup.zpowers τ)

include gen in
/-- Ordinary version for the full class number, without a second involution. -/
theorem class_number_coprime [hq : Fact q.Prime] {k : ℕ} (period : τ^(q^k)=1)
    (norms : ∀ u : (𝓞 K)ˣ, (∃ b : Eˣ, Algebra.norm K (b:E) = (u:K)) →
      ∃ v : (𝓞 E)ˣ, Algebra.norm K (v:E) = (u:K))
    (stable : ∀ I : (FI E)ˣ, ideal E τ.toRingEquiv I = I →
      (ClassGroup.mk E I)^q = 1 → ClassGroup.mk E I = 1) :
    q.Coprime (classNumber E) := by
  apply hq.out.coprime_iff_not_dvd.mpr
  intro dvd
  have card : q ∣ Nat.card (ClassGroup (𝓞 E)) := by rw [Nat.card_eq_fintype_card]; exact dvd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' q card
  have ne : x ≠ 1 := by intro he; rw [he,orderOf_one] at hx; exact hq.out.ne_one hx.symm
  apply ne
  apply Variable755Power.of_fixed (action E τ.toRingEquiv) (MulEquiv.inv _) (action_period τ period)
    (MulEquiv.ext fun z => map_inv (action E τ.toRingEquiv) z) _ x (hx ▸ pow_orderOf_eq_one x) rfl
  intro y kill _ fix
  obtain ⟨I,rfl⟩ := onto E y
  obtain ⟨a,ha⟩ := fixed_ratio τ fix
  obtain ⟨J,hJ,eq⟩ := make_stable τ gen ha fun u hu => norms u ⟨a,hu⟩
  exact eq.symm.trans (stable J hJ (by rw [eq,kill]))

#print axioms stable
#print axioms class_number_coprime
end
end Proofs.Beal.Variable755RealPower
