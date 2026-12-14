module

public import Proofs.Beal.VariableSplitSymbolNormal
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

/-! # Compatible lifts through the first radical layer

Pull back the Galois group along any action of order prime to q on the
ground field. The relative group has exponent dividing q. A complement
therefore supplies simultaneous lifts preserving all group relations.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolSection
open VariableSplitSymbolNormal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {q : ℕ} [Fact q.Prime]
    {G H Δ : Type*} [Group G] [Group H] [Group Δ] [Finite G] [Finite Δ]

omit [Finite Δ] in
theorem right_inverse (π : G →* Δ) (sur : Function.Surjective π)
    (exp : ∀ g, π g = 1 → g^q = 1) (cop : q.Coprime (Nat.card Δ)) :
    ∃ s : Δ →* G, ∀ d, π (s d) = d := by
  have pg : IsPGroup q π.ker := by
    intro g
    refine ⟨1,Subtype.ext ?_⟩
    rw [pow_one]
    exact exp g.val g.prop
  have h : Nat.Coprime (Nat.card π.ker) π.ker.index := by
    obtain ⟨k,hk⟩ := pg.exists_card_eq
    rw [hk,Subgroup.index_eq_card, Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective π sur).toEquiv]
    exact cop.pow_left _
  obtain ⟨C,hc⟩ := Subgroup.exists_left_complement'_of_coprime h
  let e : Δ ≃* C :=
    (QuotientGroup.quotientKerEquivOfSurjective π sur).symm.trans hc.QuotientMulEquiv
  exact ⟨C.subtype.comp e.toMonoidHom,fun d => e.symm_apply_apply d⟩

theorem pullback (π : G →* H) (sur : Function.Surjective π)
    (exp : ∀ g, π g = 1 → g^q = 1) (cop : q.Coprime (Nat.card Δ)) (u : Δ →* H) :
    ∃ s : Δ →* G, ∀ d, π (s d) = u d := by
  let P : Subgroup (G × Δ) :=
    { carrier := {z | π z.1 = u z.2}
      one_mem' := (map_one π).trans (map_one u).symm
      mul_mem' := fun {x y} hx hy => (map_mul π x.1 y.1).trans
        ((congrArg₂ (· * ·) hx hy).trans (map_mul u x.2 y.2).symm)
      inv_mem' := fun {x} hx => (map_inv π x.1).trans
        ((congrArg Inv.inv hx).trans (map_inv u x.2).symm) }
  let a := (MonoidHom.fst G Δ).comp P.subtype
  let b := (MonoidHom.snd G Δ).comp P.subtype
  have onto : Function.Surjective b := by
    intro d
    obtain ⟨g,hg⟩ := sur (u d)
    exact ⟨⟨(g,d),hg⟩,rfl⟩
  have he (g : P) : π (a g) = u (b g) := g.prop
  have power (g : P) (hg : b g = 1) : g^q = 1 := by
    apply Subtype.ext
    apply Prod.ext
    · change a (g^q) = 1
      rw [map_pow]
      exact exp _ (by rw [he,hg,map_one])
    · change b (g^q) = 1
      rw [map_pow,hg,one_pow]
  obtain ⟨s,hs⟩ := right_inverse b onto power cop
  exact ⟨a.comp s,fun d => (he (s d)).trans (congrArg u (hs d))⟩

variable {L : Type*} [Field L] [NumberField L] [Normal ℚ L]

omit [Fact q.Prime] in
theorem relative {F : Type*} [Field F] [CharZero F] [Algebra L F]
    (exp : ∀ g : Gal(F/L), g^q = 1)
    (s : Gal(F/ℚ)) (hs : s.restrictNormal L = 1) : s^q = 1 := by
  have fix (x : L) : s (algebraMap L F x) = algebraMap L F x := by
    rw [←s.restrictNormal_commutes L x,hs]
    rfl
  let g : Gal(F/L) := {s.toRingEquiv with commutes' := fix}
  have eq : AlgEquiv.restrictScalarsHom ℚ g = s := by ext; rfl
  rw [←eq,←map_pow,exp,map_one]

theorem lift {I : Type*} [Fintype I] (A : I → L)
    {ξ : L} (prim : IsPrimitiveRoot ξ q) (cop : q.Coprime (Nat.card Δ)) (u : Δ →* Gal(L/ℚ)) :
    ∃ s : Δ →* Gal(Layer q A/ℚ), ∀ d x,
      s d (algebraMap L (Layer q A) x) = algebraMap L (Layer q A) (u d x) := by
  let F := Layer q A
  have : NumberField F := NumberField.of_module_finite L F
  have : Normal ℚ F := normal A
  let π := (AlgEquiv.restrictNormalHom L : Gal(F/ℚ) →* Gal(L/ℚ))
  obtain ⟨s,hs⟩ := pullback π (AlgEquiv.restrictNormalHom_surjective _)
    (relative (exponent A prim)) cop u
  refine ⟨s,fun d x => ?_⟩
  exact ((s d).restrictNormal_commutes L x).symm.trans
    (congrArg (fun g : Gal(L/ℚ) => algebraMap L F (g x)) (hs d))

#print axioms right_inverse
#print axioms pullback
#print axioms lift

end
end Proofs.Beal.VariableSplitSymbolSection
