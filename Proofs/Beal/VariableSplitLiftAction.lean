module

public import Proofs.Beal.VariableSplitEigen
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-! # Lifting base automorphisms to the exceptional Kummer extension

If α^29 = C and σ(C)=C^m d^29, send α to α^m d. Every rational
automorphism of the cyclotomic base lifts, so the full field is Galois
over the rationals as well.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitLiftAction
open NumberField Polynomial VariableSplitKummer VariableSplitCentered VariableSplitEigen
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {E : Type*} [Field E] [NumberField E]
variable {Z ξ : E} (hZ : IsPrimitiveRoot Z 7) (hξ : IsPrimitiveRoot ξ 29)

private theorem exponent {n : ℕ} [NeZero (n+1)] (hn : 1<n+1)
    {z : E} (hz : IsPrimitiveRoot z (n+1)) (σ : Gal(E/ℚ)) :
    ∃ i : Fin n, σ z = z^(i.val+1) := by
  have h := hz.map_of_injective σ.injective
  obtain ⟨i,hi,_,he⟩ := hz.isPrimitiveRoot_iff.mp h
  have nz : i ≠ 0 := by
    rintro rfl
    exact h.ne_one hn (he.symm.trans (pow_zero _))
  refine ⟨⟨i-1,by omega⟩,?_⟩
  change σ z = z^(i-1+1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i),eq_comm]

include hZ hξ in
theorem exponents (σ : Gal(E/ℚ)) :
    ∃ (r : Fin 6) (b : Fin 28), σ Z = Z^(r.val+1) ∧ σ ξ = ξ^(b.val+1) := by
  obtain ⟨r,hr⟩ := exponent (n:=6) (by decide) hZ σ
  obtain ⟨b,hb⟩ := exponent (n:=28) (by decide) hξ σ
  exact ⟨r,b,hr,hb⟩

variable [IsCyclotomicExtension {203} ℚ E]
variable (L : Type*) [Field L] [NumberField L] [Algebra E L]
  [IsSplittingField E L (radical 29 (centered hZ hξ : 𝓞 E))]

theorem lift_root (σ : Gal(E/ℚ)) (r : Fin 6) (b : Fin 28)
    (hr : σ Z = Z^(r.val+1)) (hb : σ ξ = ξ^(b.val+1))
    (α : L) (he : α^29 = algebraMap E L (value hZ hξ)) :
    ∃ (g : Gal(L/ℚ)) (d : E),
      (∀ x : E, g (algebraMap E L x) = algebraMap E L (σ x)) ∧
      g α = α^(eigen r b)*algebraMap E L d := by
  obtain ⟨d,hd⟩ := action hZ hξ σ r b hr hb
  let f := radical 29 (centered hZ hξ : 𝓞 E)
  let ι := algebraMap E L
  let i := ι.comp σ.toRingHom
  let y := α^(eigen r b) * ι d
  have hy : f.eval₂ i y = 0 := by
    rw [show f = X^29 - C (value hZ hξ) from rfl, eval₂_sub, eval₂_X_pow,eval₂_C,sub_eq_zero]
    change (α^(eigen r b) * ι d)^29 = ι (σ (value hZ hξ))
    rw [hd,map_mul,map_pow,map_pow,mul_pow,pow_right_comm α,he]
  have h := exceptional hZ hξ
  let e := adjoinRootXPowSubCEquiv h.roots h.irreducible he
  let F := ((AdjoinRoot.lift i y hy).comp e.symm.toRingEquiv.toRingHom).toRatAlgHom
  let g := AlgEquiv.ofBijective F ((Algebra.IsAlgebraic.of_finite ℚ L).algHom_bijective₂ F F).1
  refine ⟨g,d,?_,?_⟩
  · intro x
    change AdjoinRoot.lift i y hy (e.symm (ι x)) = i x
    rw [show e.symm (ι x) = AdjoinRoot.of f x from e.symm.commutes x, AdjoinRoot.lift_of]
  · change AdjoinRoot.lift i y hy (e.symm α) = y
    rw [show e.symm α = AdjoinRoot.root f from
      adjoinRootXPowSubCEquiv_symm_eq_root h.roots h.irreducible he, AdjoinRoot.lift_root]

include hZ hξ in
theorem lift (σ : Gal(E/ℚ)) :
    ∃ g : Gal(L/ℚ), ∀ x : E, g (algebraMap E L x) = algebraMap E L (σ x) := by
  obtain ⟨r,b,hr,hb⟩ := exponents hZ hξ σ
  obtain ⟨_,α,ha,_⟩ := (exceptional hZ hξ).rotation L
  obtain ⟨g,_,e,_⟩ := lift_root hZ hξ L σ r b hr hb α ha
  exact ⟨g,e⟩

include hZ hξ in
theorem galois : IsGalois ℚ L := by
  let _ : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast,map_ratCast]
  have := IsCyclotomicExtension.isGalois {203} ℚ E
  have := (exceptional hZ hξ).extension L |>.1
  have := IsSplittingField.finiteDimensional L (radical 29 (centered hZ hξ : 𝓞 E))
  apply IsGalois.of_fixedField_eq_bot
  apply eq_bot_iff.mpr
  intro x hx
  have H := (IntermediateField.mem_fixedField_iff _ x).mp hx
  obtain ⟨a,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=E) x).mpr
    (fun τ => H (τ.restrictScalars ℚ) (Subgroup.mem_top _))
  have hfixed (σ : Gal(E/ℚ)) : σ a = a := by
    obtain ⟨g,hg⟩ := lift hZ hξ L σ
    apply (algebraMap E L).injective
    rw [←hg, H g (Subgroup.mem_top _)]
  obtain ⟨t,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=ℚ) a).mpr hfixed
  exact IntermediateField.mem_bot.mpr ⟨t,IsScalarTower.algebraMap_apply ℚ E L t⟩

include hZ hξ in
theorem absolute_degree : Module.finrank ℚ L = 4872 := by
  let _ : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast,map_ratCast]
  have := IsSplittingField.finiteDimensional L (radical 29 (centered hZ hξ : 𝓞 E))
  rw [← Module.finrank_mul_finrank ℚ E L, (extension hZ hξ L).2.2,
    IsCyclotomicExtension.Rat.finrank 203 E]
  decide

#print axioms absolute_degree
#print axioms exponents
#print axioms lift_root
#print axioms lift
#print axioms galois
end
end Proofs.Beal.VariableSplitLiftAction
