module

public import Proofs.Beal.VariableOrbitSymbolRestriction
import Mathlib.Tactic

/-! # Restriction in the tower E ⊂ L ⊂ M

A rotation of L/E on the chosen radical, lifted to M, normalizes
Gal(M/L). The computed scalar on the radical is one. Thus the
prescribed exterior identity yields a solution of the cyclic
difference equation over L.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSymbolTower
open VariableOrbitSymbolKummer VariableOrbitSymbolAction
open VariableSplitInflation (extUnit)
open VariableSplitCocycle VariableOrbitSymbolRestriction VariableSplitSymbolCochain
open VariableExclusion (powerClass)
noncomputable section
variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (2:ZMod ℓ)]
set_option maxHeartbeats 1500000

variable {E L M : Type*} [Field E] [Field L] [Field M] [Algebra E L]
    [Algebra L M] [Algebra E M] [IsScalarTower E L M]

abbrev lower (E L M : Type*) [Field E] [Field L] [Field M] [Algebra E L]
    [Algebra L M] [Algebra E M] [IsScalarTower E L M] : Gal(M/L) →* Gal(M/E) :=
  AlgEquiv.restrictScalarsHom E

variable {τ : Gal(L/E)} {t : Gal(M/E)}
    (lift : ∀ x : L, t (algebraMap L M x) = algebraMap L M (τ x))

theorem conjugate_lower (g : Gal(M/L)) :
    lower E L M (conjugate (s:=τ.toRingEquiv) (S:=t.toRingEquiv) lift g) =
      t⁻¹ * lower E L M g * t := by
  apply AlgEquiv.ext
  intro x
  rfl

omit [NeZero (2:ZMod ℓ)] in
theorem law {ξ a : M} (hξ : IsPrimitiveRoot ξ ℓ)
    (fix : ∀ g : Gal(M/E), g ξ = ξ) (ha : a ≠ 0)
    {d : Gal(M/E) → ZMod ℓ} (e : ∀ g, g a = ξ^(d g).val*a) : Law d := by
  intro g s
  apply VariableSplitSymbolCochain.unique hξ
  apply mul_right_cancel₀ ha
  rw [←e,AlgEquiv.mul_apply,e s,map_mul,map_pow,fix,e g,add_pow hξ]
  ring

omit [NeZero (2:ZMod ℓ)] in
theorem base {ξ : M} (hξ : IsPrimitiveRoot ξ ℓ)
    (fix : ∀ g : Gal(M/E), g ξ = ξ)
    {η : Gal(M/E) → ZMod ℓ} {y : Eˣ} (hy : Represents ξ η y) :
    Law η ∧ Represents ξ (fun g => η (lower E L M g)) (extUnit E L y) := by
  obtain ⟨a,ha,ga⟩ := hy
  have nz : a ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne ℓ)] at ha
    exact y.ne_zero ((algebraMap E M).map_eq_zero_iff.mp ha)
  refine ⟨law hξ fix nz ga,a,?_,fun g => ga (lower E L M g)⟩
  change algebraMap L M (algebraMap E L (y:E)) = _
  rw [←IsScalarTower.algebraMap_apply E L M,ha]

variable [FiniteDimensional L M] [IsGalois L M]

include lift in
theorem from_boundary {ξ : M} (hξ : IsPrimitiveRoot ξ ℓ)
    (fix : ∀ g : Gal(M/E), g ξ = ξ)
    {C T η : Gal(M/E) → ZMod ℓ} {α : L} (ha : α ≠ 0)
    (rotate : algebraMap L M (τ α) = ξ * algebraMap L M α)
    (root : ∀ g, g (algebraMap L M α) = ξ^(T g).val * algebraMap L M α)
    {y : Eˣ} (hy : Represents ξ η y) (hc : Defect C T η) :
    ∃ x : Lˣ, Represents ξ (fun g => -C (lower E L M g)) x ∧
      act ℓ τ.toRingEquiv (powerClass ℓ x) / powerClass ℓ x = powerClass ℓ (extUnit E L y) := by
  have nz := (map_ne_zero_iff _ (algebraMap L M).injective).mpr ha
  have zero (g : Gal(M/L)) : T (lower E L M g) = 0 := by
    apply VariableSplitSymbolCochain.unique hξ
    apply mul_right_cancel₀ nz
    rw [←root,ZMod.val_zero,pow_zero,one_mul]
    exact g.commutes α
  have one : T t = 1 := by
    apply VariableSplitSymbolCochain.unique hξ
    apply mul_right_cancel₀ nz
    rw [←root,lift,rotate,ZMod.val_one,pow_one]
  obtain ⟨hη,y'⟩ := base (L:=L) hξ fix hy
  exact construct (lower E L M) (τ:=τ.toRingEquiv) (S:=t.toRingEquiv) lift hξ
    (fun g => fix (lower E L M g)) (law hξ fix nz root) hη hc zero one
    (conjugate_lower lift) (fix t) y'

#print axioms conjugate_lower
#print axioms law
#print axioms base
#print axioms from_boundary
end
end Proofs.Beal.VariableOrbitSymbolTower
