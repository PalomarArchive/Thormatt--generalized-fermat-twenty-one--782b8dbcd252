module

public import Proofs.Beal.VariableSplitComplement
public import Proofs.Beal.VariableSplitDecomposition
import Mathlib.Tactic

/-! # Distinguished primes above 29

Every base prime q above 29 is fixed by δ. Above q, a chosen lift g
permutes the 29 primes by an affine action with multiplier nine.
Since 18(1−9) = 1 modulo 29, there is exactly one fixed prime.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFixedPrime
open NumberField Polynomial VariableSplitKummer VariableSplitCentered VariableSplitComplement
open scoped VariableSplitAuxiliary Pointwise
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 8200

variable {E : Type*} [Field E] [NumberField E] [IsCyclotomicExtension {203} ℚ E]
variable {Z ξ : E} (hZ : IsPrimitiveRoot Z 7) (hξ : IsPrimitiveRoot ξ 29)
variable (q : Ideal (𝓞 E)) [hq : q.IsPrime] (hm : (29 : 𝓞 E) ∈ q)

include hm in
theorem delta_inertia (x : 𝓞 E) : δ E • x - x ∈ q := by
  have h := IsCyclotomicExtension.zeta_spec 203 ℚ E
  have h' : IsPrimitiveRoot ((IsCyclotomicExtension.zeta 203 ℚ E)^7) 29 :=
    h.pow (by decide) rfl
  let f := Ideal.Quotient.mk q
  let a := MulSemiringAction.toRingHom Gal(E/ℚ) (𝓞 E) (δ E)
  have e : f (h.toInteger^7) = 1 := by
    rw [←sub_eq_zero,←map_one f,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    have hd := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 29 h'
    rw [←show h'.toInteger = h.toInteger^7 from RingOfIntegers.ext rfl]
    exact hq.mem_of_pow_mem _ (q.mem_of_dvd hd.symm.dvd hm)
  have eq : (f.comp a).toIntAlgHom = f.toIntAlgHom := by
    apply h.integralPowerBasis.algHom_ext
    rw [h.integralPowerBasis_gen]
    change f (a h.toInteger) = f h.toInteger
    rw [show a h.toInteger = h.toInteger^176 from RingOfIntegers.ext (delta_pow E h.pow_eq_one),
      show 176=7*25+1 by decide,pow_succ,pow_mul,map_mul,map_pow,e,one_pow,one_mul]
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun eq x

variable (L : Type*) [Field L] [NumberField L] [Algebra E L]
  [IsSplittingField E L (radical 29 (centered hZ hξ : 𝓞 E))]

include hm in
theorem lies {g : Gal(L/ℚ)} (hg : Lifts E g) (P : Ideal (𝓞 L)) [P.LiesOver q] :
    (g • P).LiesOver q := by
  have compat (x : 𝓞 E) :
      algebraMap (𝓞 E) (𝓞 L) (δ E • x) = g • algebraMap (𝓞 E) (𝓞 L) x :=
    RingOfIntegers.ext (hg x).symm
  constructor
  ext x
  obtain ⟨y,rfl⟩ : ∃ y : 𝓞 E, δ E • y = x := ⟨(δ E)⁻¹ • x, smul_inv_smul _ _⟩
  rw [Ideal.mem_under,compat,Ideal.smul_mem_pointwise_smul_iff,←Ideal.mem_of_liesOver P q]
  have e := delta_inertia q hm y
  exact ⟨fun h => sub_sub_cancel (δ E • y) y ▸ q.sub_mem h e,
    fun h => sub_add_cancel (δ E • y) y ▸ q.add_mem e h⟩

include hZ hξ in
theorem affine {g : Gal(L/ℚ)} (hg : Lifts E g) (τ : Gal(L/E)) (P : Ideal (𝓞 L)) :
    g • (τ • P) = τ^9 • (g • P) := by
  simp only [Ideal.pointwise_smul_def,Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro x
  exact RingOfIntegers.ext (nine hZ hξ L hg τ x)

include hZ hξ hm in
theorem distinguished {g : Gal(L/ℚ)} (hg : Lifts E g) :
    ∃! P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver q ∧ g • P = P := by
  have := (exceptional hZ hξ).extension L |>.1
  have : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  obtain ⟨⟨P,hP,hpq⟩⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 L)))
  have ho := lies q hm L hg P
  obtain ⟨ρ,hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 E) (𝓞 L) Gal(L/E)
    P (g • P) (hpq.over.symm.trans ho.over)
  have h₂₉ : ρ^29=1 := by rw [←(exceptional hZ hξ).card L]; exact pow_card_eq_one'
  let Q := ρ^18 • P
  have fix : g • Q = Q := by
    unfold Q
    rw [affine hZ hξ L hg,hρ,←mul_smul,←pow_mul,←pow_succ]
    exact congrArg (fun t : Gal(L/E) => t • P)
      (pow_eq_pow_of_modEq (by decide : 18*9+1 ≡ 18 [MOD 29]) h₂₉)
  have hQ : Q.IsPrime := by unfold Q; infer_instance
  have hqQ : Q.LiesOver q := by unfold Q; infer_instance
  refine ⟨Q,⟨hQ,hqQ,fix⟩,?_⟩
  rintro T ⟨hT,hqT,ht⟩
  obtain ⟨τ,rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 E) (𝓞 L) Gal(L/E)
    Q T (hqQ.over.symm.trans hqT.over)
  rw [affine hZ hξ L hg,fix] at ht
  have hmem : (29:𝓞 L) ∈ Q := by
    simpa only [map_ofNat] using (Ideal.mem_of_liesOver Q q _).mp hm
  have hbot := VariableSplitDecomposition.decomposition (exceptional hZ hξ) L Q hmem
  have he : τ⁻¹*τ^9 ∈ MulAction.stabilizer Gal(L/E) Q := by
    rw [MulAction.mem_stabilizer_iff,mul_smul,ht,inv_smul_smul]
  rw [hbot,Subgroup.mem_bot,inv_mul_eq_one] at he
  rw [trivial hZ hξ L he.symm,one_smul]

include hZ hξ in
theorem complement : ∃ g : Gal(L/ℚ), Lifts E g ∧ orderOf g = 28 ∧
    ∀ v : Ideal (𝓞 E), v.IsPrime → (29:𝓞 E) ∈ v →
      ∃! P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver v ∧ g • P = P := by
  obtain ⟨g,hg⟩ := lift_exists hZ hξ L
  exact ⟨g,hg,order hZ hξ L hg,fun v _ hv => distinguished hZ hξ v hv L hg⟩

#print axioms delta_inertia
#print axioms lies
#print axioms affine
#print axioms distinguished
#print axioms complement
end
end Proofs.Beal.VariableSplitFixedPrime
