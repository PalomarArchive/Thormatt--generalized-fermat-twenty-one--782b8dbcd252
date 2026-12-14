module

public import Proofs.Beal.VariableSplitSymbolCochain
public import Proofs.Beal.VariableSplitCocycle
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Tactic

/-! # A Kummer representative for a character with finite data

Pass to a finite Galois subextension containing the specified data.
Hilbert 90 there supplies one radical for the original character.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolFiniteCharacter
open VariableSplitSymbolCochain VariableSplitCocycle
noncomputable section
set_option maxHeartbeats 900000

variable {q : ℕ} [Fact q.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  [IsGalois K L] {ζ : K} (prim : IsPrimitiveRoot ζ q)
  {d : Gal(L/K) → ZMod q} (add : Law d)

include prim add in
theorem finite [FiniteDimensional K L] :
    ∃ (H : K) (z : L), z ≠ 0 ∧ z^q = algebraMap K L H ∧
      ∀ g : Gal(L/K), g z = (algebraMap K L ζ)^(d g).val * z := by
  let ξ := algebraMap K L ζ
  have hξ : IsPrimitiveRoot ξ q := prim.map_of_injective (algebraMap K L).injective
  let χ : Gal(L/K) → Lˣ := fun g =>
    Units.mk0 (ξ^(d g).val) (pow_ne_zero _ (hξ.ne_zero (NeZero.ne q)))
  have coc : groupCohomology.IsMulCocycle₁ χ := by
    intro g t
    apply Units.ext
    rw [Units.val_mul,AlgEquiv.smul_units_def]
    change ξ^(d (g*t)).val = g (ξ^(d t).val)*ξ^(d g).val
    rw [add,pow_add_mod hξ,map_pow,show g ξ = ξ from g.commutes ζ,mul_comm]
  obtain ⟨a,ha⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units χ coc
  have root (g : Gal(L/K)) : g (a:L) = ξ^(d g).val * (a:L) := by
    have h := congrArg Units.val (ha g)
    rw [Units.val_div_eq_div_val,AlgEquiv.smul_units_def,div_eq_iff a.ne_zero] at h
    exact h
  have invariant (g : Gal(L/K)) : g ((a:L)^q) = (a:L)^q := by
    rw [map_pow,root,mul_pow,pow_right_comm ξ,hξ.pow_eq_one,one_pow,one_mul]
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr invariant)
  exact ⟨b,(a:L),a.ne_zero,hb.symm,root⟩

include prim add in
theorem realize (s : Set L) [Finite s]
    (congr : ∀ g t : Gal(L/K), (∀ x ∈ s, g x = t x) → d g = d t) :
    ∃ (H : K) (z : L), z ≠ 0 ∧ z^q = algebraMap K L H ∧
      ∀ g : Gal(L/K), g z = (algebraMap K L ζ)^(d g).val * z := by
  let M := FiniteGaloisIntermediateField.adjoin K s
  let R : Gal(L/K) →* Gal(M/K) := AlgEquiv.restrictNormalHom M
  have onto : Function.Surjective R := AlgEquiv.restrictNormalHom_surjective _
  choose lift hlift using onto
  let c := fun g => d (lift g)
  have desc (g : Gal(L/K)) : c (R g) = d g := by
    apply congr
    intro x hx
    let y : M := ⟨x,FiniteGaloisIntermediateField.subset_adjoin K s hx⟩
    have eq : algebraMap M L (R (lift (R g)) y) = algebraMap M L (R g y) := by rw [hlift]
    exact ((lift (R g)).restrictNormal_commutes M y).symm.trans
      (eq.trans (g.restrictNormal_commutes M y))
  have law : Law c := by
    intro r t
    have a := desc (lift r * lift t)
    rw [map_mul,hlift,hlift,add] at a
    exact a
  obtain ⟨H,z,nz,hz,rep⟩ := finite prim law
  refine ⟨H,algebraMap M L z,(map_ne_zero_iff _ (algebraMap M L).injective).mpr nz,?_,?_⟩
  · rw [←map_pow,hz,←IsScalarTower.algebraMap_apply K M L]
  intro g
  have t := congrArg (algebraMap M L) (rep (R g))
  rw [map_mul,map_pow,←IsScalarTower.algebraMap_apply K M L,desc] at t
  exact (g.restrictNormal_commutes M z).symm.trans t

#print axioms finite
#print axioms realize
end
end Proofs.Beal.VariableSplitSymbolFiniteCharacter
