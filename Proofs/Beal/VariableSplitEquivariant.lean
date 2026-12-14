module

public import Proofs.Beal.VariableSplitFixedPrime
public import Proofs.Beal.VariableSplitSection
import Mathlib.Tactic

/-! # Equivariance of the distinguished primes

The lifted group section centralizing g transports the unique g-fixed
prime over q to the unique g-fixed prime over σq. The same section works
for all primes over 29 simultaneously.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitEquivariant
open NumberField Polynomial VariableSplitCentered VariableSplitKummer VariableSplitComplement
open VariableSplitSection VariableSplitFixedPrime
open scoped VariableSplitAuxiliary Pointwise
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev Prime29 (E : Type*) [Field E] := {q : Ideal (𝓞 E) // q.IsPrime ∧ (29:𝓞 E) ∈ q}

variable {E : Type*} [Field E] [NumberField E]

def move (σ : Gal(E/ℚ)) (q : Prime29 E) : Prime29 E := by
  have : q.val.IsPrime := q.property.1
  refine ⟨σ • q.val, inferInstance, ?_⟩
  have e : σ • (29:𝓞 E) = (29:𝓞 E) :=
    map_ofNat (MulSemiringAction.toRingHom _ (𝓞 E) σ) 29
  have mem := Ideal.smul_mem_pointwise_smul σ _ _ q.property.2
  rw [e] at mem
  exact mem

theorem transport {K : Type*} [Field K] [NumberField K] [Algebra E K]
    {σ : Gal(E/ℚ)} {t : Gal(K/ℚ)} (he : Extends σ t)
    (P : Ideal (𝓞 K)) (v : Ideal (𝓞 E)) [P.LiesOver v] : (t • P).LiesOver (σ • v) := by
  have compat (x : 𝓞 E) :
      algebraMap (𝓞 E) (𝓞 K) (σ • x) = t • algebraMap (𝓞 E) (𝓞 K) x :=
    RingOfIntegers.ext (he x).symm
  constructor
  ext x
  obtain ⟨y,rfl⟩ : ∃ y : 𝓞 E, σ • y = x := ⟨σ⁻¹ • x, smul_inv_smul _ _⟩
  rw [Ideal.smul_mem_pointwise_smul_iff, Ideal.mem_under,compat,Ideal.smul_mem_pointwise_smul_iff,
    Ideal.mem_of_liesOver P v]

variable [IsCyclotomicExtension {203} ℚ E]
variable {Z ξ : E} (hZ : IsPrimitiveRoot Z 7) (hξ : IsPrimitiveRoot ξ 29)
variable (L : Type*) [Field L] [NumberField L] [Algebra E L]
  [IsSplittingField E L (radical 29 (centered hZ hξ : 𝓞 E))]
variable {g : Gal(L/ℚ)} (hg : Lifts E g)

include hZ hξ hg in
theorem system :
    ∃ (s : Gal(E/ℚ) →* Gal(L/ℚ)) (W : Prime29 E → Ideal (𝓞 L)),
      Function.Injective s ∧ s (δ E) = g ∧
      (∀ σ, Extends σ (s σ) ∧ Commute g (s σ)) ∧
      (∀ q, (W q).IsPrime ∧ (W q).LiesOver q.val ∧ g • W q = W q) ∧
      ∀ σ q, W (move σ q) = s σ • W q := by
  obtain ⟨s,hs,hδ,he⟩ := section_exists hZ hξ L hg
  have hu (q : Prime29 E) :
      ∃! P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver q.val ∧ g • P = P := by
    have := q.property.1
    exact distinguished hZ hξ q.val q.property.2 L hg
  let W (q : Prime29 E) := (hu q).choose
  have hw (q : Prime29 E) : (W q).IsPrime ∧ (W q).LiesOver q.val ∧ g • W q = W q :=
    (hu q).choose_spec.1
  refine ⟨s,W,hs,hδ,he,hw,?_⟩
  intro σ q
  obtain ⟨hP,hv,hfix⟩ := hw q
  apply (hu (move σ q)).unique (hw _)
  refine ⟨inferInstance,transport (he σ).1 (W q) q.val,?_⟩
  rw [←mul_smul,(he σ).2.eq,mul_smul,hfix]

include hZ hξ in
theorem equivariant :
    ∃ (s : Gal(E/ℚ) →* Gal(L/ℚ)) (W : Prime29 E → Ideal (𝓞 L)),
      Function.Injective s ∧ (∀ σ, Extends σ (s σ)) ∧ orderOf (s (δ E)) = 28 ∧
      (∀ q, (W q).IsPrime ∧ (W q).LiesOver q.val ∧ s (δ E) • W q = W q) ∧
      ∀ σ q, W (move σ q) = s σ • W q := by
  obtain ⟨g,hg⟩ := lift_exists hZ hξ L
  obtain ⟨s,W,hs,hδ,he,hw,hm⟩ := system hZ hξ L hg
  exact ⟨s,W,hs,fun σ => (he σ).1,hδ.symm ▸ order hZ hξ L hg,hδ.symm ▸ hw,hm⟩

#print axioms move
#print axioms transport
#print axioms system
#print axioms equivariant
end
end Proofs.Beal.VariableSplitEquivariant
