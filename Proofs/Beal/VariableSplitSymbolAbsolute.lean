module

public import Proofs.Beal.VariableSplitSymbolFunctional
public import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Tactic

/-! # Simultaneous realization of all local Kummer coordinates

The closed subsets of a Galois group specifying a radical's image
have the finite intersection property by the monomial argument.
Compactness realizes every prescription at once, including on an
algebraic closure of a characteristic-zero local field. Restriction
to a normal subfield then supplies a decomposition-group element.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolAbsolute
open VariableSplitSymbolFunctional
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 850000

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

theorem closed [IsGalois K Ω] (x y : Ω) :
    IsClosed {g : Gal(Ω/K) | g x = y} where
  isOpen_compl := isOpen_iff_mem_nhds.mpr fun g h => by
    let U := IntermediateField.adjoin K ({x} : Set Ω)
    have : FiniteDimensional K U :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R:=K) x)
    refine mem_nhds_iff.2 ⟨g • U.fixingSubgroup, ?_, U.fixingSubgroup_isOpen.smul g, ?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      change (g*t) x ≠ y
      rw [AlgEquiv.mul_apply,(IntermediateField.mem_fixingSubgroup_iff U t).mp ht x
        (IntermediateField.mem_adjoin_simple_self K x)]
      exact h
    · exact ⟨1,U.fixingSubgroup.one_mem,mul_one _⟩

variable {q : ℕ} [Fact q.Prime]

theorem all [IsGalois K Ω] {ξ : Ω} (hξ : IsPrimitiveRoot ξ q)
    (fix : ∀ g : Gal(Ω/K), g ξ = ξ)
    (ℓ : Kˣ → ZMod q) (add : ∀ x y, ℓ (x*y) = ℓ x + ℓ y) :
    ∃ g : Gal(Ω/K), ∀ (X : Kˣ) (r : Ω), algebraMap K Ω (X:K) = r^q →
      g r = ξ^(ℓ X).val * r := by
  classical
  let I := {p : Kˣ × Ω // algebraMap K Ω (p.1:K) = p.2^q}
  let T := fun p : I => {g : Gal(Ω/K) | g p.val.2 = ξ^(ℓ p.val.1).val * p.val.2}
  suffices h : (⋂ p, T p).Nonempty by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,fun X r hr => Set.mem_iInter.mp hg (⟨(X,r),hr⟩ : I)⟩
  apply CompactSpace.iInter_nonempty (fun _ => closed _ _)
  intro s
  obtain ⟨g,hg⟩ := VariableSplitSymbolFunctional.finite hξ fix ℓ add
    (fun p : s => p.val.val.1) (fun p : s => p.val.val.2) (fun p => p.val.prop)
  exact ⟨g,Set.mem_iInter.mpr (fun p => Set.mem_iInter.mpr (fun hp => hg ⟨p,hp⟩))⟩

theorem restrict {L M : Type*} [Field L] [Field M] [Algebra L M] [Normal L M]
    (f : L →+* K) (r : M →+* Ω)
    (ex : ∀ z, r (algebraMap L M z) = algebraMap K Ω (f z))
    (g : Gal(Ω/K)) :
    ∃ t : Gal(M/L), (∀ a, r (t a) = g (r a)) ∧
      ∀ (a : M) (b : K), r a = algebraMap K Ω b → t a = a := by
  let : Algebra L K := f.toAlgebra
  let : Algebra M Ω := r.toAlgebra
  let : Algebra L Ω := ((algebraMap K Ω).comp f).toAlgebra
  have : IsScalarTower L K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L M Ω := IsScalarTower.of_algebraMap_eq fun z => (ex z).symm
  let t := (g.restrictScalars L).restrictNormal M
  have h (a : M) : r (t a) = g (r a) :=
    (g.restrictScalars L).restrictNormal_commutes M a
  refine ⟨t,h,fun a b ha => r.injective ?_⟩
  rw [h,ha,g.commutes]

theorem simultaneous [IsGalois K Ω] {L M : Type*} [Field L] [Field M]
    [Algebra L M] [Normal L M] (f : L →+* K) (r : M →+* Ω)
    (ex : ∀ z, r (algebraMap L M z) = algebraMap K Ω (f z))
    {ξ : M} (hξ : IsPrimitiveRoot ξ q) (base : ∃ b : K, r ξ = algebraMap K Ω b)
    (ℓ : Kˣ → ZMod q) (add : ∀ x y, ℓ (x*y) = ℓ x + ℓ y) :
    ∃ (g : Gal(Ω/K)) (t : Gal(M/L)),
      (∀ (X : Kˣ) (a : Ω), algebraMap K Ω (X:K) = a^q →
        g a = (r ξ)^(ℓ X).val * a) ∧
      (∀ a, r (t a) = g (r a)) ∧ t ξ = ξ ∧
      ∀ (a : M) (b : K), r a = algebraMap K Ω b → t a = a := by
  obtain ⟨b,hb⟩ := base
  have fix (g : Gal(Ω/K)) : g (r ξ) = r ξ := by rw [hb,g.commutes]
  obtain ⟨g,hg⟩ := all (hξ.map_of_injective r.injective) fix ℓ add
  obtain ⟨t,ht,hold⟩ := restrict f r ex g
  exact ⟨g,t,hg,ht,hold _ _ hb,hold⟩

#print axioms closed
#print axioms all
#print axioms restrict
#print axioms simultaneous

end
end Proofs.Beal.VariableSplitSymbolAbsolute
