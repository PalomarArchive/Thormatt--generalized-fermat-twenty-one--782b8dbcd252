module

public import Proofs.Beal.VariableR301UnitAction
public import Proofs.Beal.VariableR301Eigen
public import Proofs.Beal.VariableR301Nonpower
public import Proofs.Beal.VariableSplitSection
import Mathlib.Tactic

/-! # Both centered radicals give Galois extensions of the rationals -/

@[expose] public section
namespace Proofs.Beal.VariableR301LiftAction
open NumberField Polynomial VariableOrbitUnits
open VariableR301Centered (Z ξ hZ hξ t T Good)
open VariableR301Eigen (eigen)
open VariableSplitSection (Extends)
open scoped VariableR301GlobalField
open VariableDetection (trivial_iff asUnit)
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local notation "Base" => E 301

abbrev value (m : ℕ) : Base := algebraMap (O 301) Base (t m : O 301)
abbrev poly (m : ℕ) : Base[X] := VariableSplitKummer.radical 43 (t m : O 301)

theorem value_ne (m : ℕ) : value m ≠ 0 := (asUnit Base (t m)).ne_zero

theorem roots : (primitiveRoots 43 Base).Nonempty :=
  ⟨ξ,(mem_primitiveRoots (by decide : 0<43)).mpr hξ⟩

private theorem exponent {n : ℕ} [NeZero (n+1)] (hn : 1<n+1)
    {z : Base} (hz : IsPrimitiveRoot z (n+1)) (σ : Gal(Base/ℚ)) :
    ∃ i : Fin n, σ z = z^(i.val+1) := by
  have h := hz.map_of_injective σ.injective
  obtain ⟨i,hi,_,he⟩ := hz.isPrimitiveRoot_iff.mp h
  have nz : i ≠ 0 := by
    rintro rfl
    exact h.ne_one hn (he.symm.trans (pow_zero _))
  refine ⟨⟨i-1,by omega⟩,?_⟩
  change σ z = z^(i-1+1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i),eq_comm]

theorem exponents (σ : Gal(Base/ℚ)) :
    ∃ (r : Fin 6) (b : Fin 42), σ Z = Z^(r.val+1) ∧ σ ξ = ξ^(b.val+1) := by
  obtain ⟨r,hr⟩ := exponent (n:=6) (by decide) hZ σ
  obtain ⟨b,hb⟩ := exponent (n:=42) (by decide) hξ σ
  exact ⟨r,b,hr,hb⟩

variable {m : ℕ} (hm : Good m)
include hm

theorem nonpower : ¬ ∃ y : Base, value m = y^43 := fun h =>
  VariableR301Nonpower.nontrivial hm ((trivial_iff 43 (asUnit Base (t m))).mpr h)

theorem irreducible : Irreducible (poly m) :=
  irreducible_X_pow_sub_C_of_prime (by decide) fun y e => nonpower hm ⟨y,e.symm⟩

theorem action (σ : Gal(Base/ℚ)) (r : Fin 6) (b : Fin 42)
    (hr : σ Z = Z^(r.val+1)) (hb : σ ξ = ξ^(b.val+1)) :
    ∃ d : Base, σ (value m) = (value m)^eigen m r b * d^43 := by
  let u := asUnit Base (t m)
  let v := Units.map σ.toMonoidHom u
  have e : powerClass 43 (v / u^eigen m r b) = 1 := by
    rw [_root_.map_div,map_pow,div_eq_one]
    exact VariableR301Eigen.action hm σ.toRingEquiv r b hr hb
  obtain ⟨d,hd⟩ := (trivial_iff 43 _).mp e
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val] at hd
  exact ⟨d, (div_eq_iff (pow_ne_zero _ u.ne_zero)).mp hd |>.trans (mul_comm _ _)⟩

variable (L : Type*) [Field L] [Algebra Base L] [IsSplittingField Base L (poly m)]

theorem extension : IsGalois Base L ∧ IsCyclic Gal(L/Base) ∧ Module.finrank Base L = 43 :=
  ⟨isGalois_of_isSplittingField_X_pow_sub_C roots (irreducible hm) L,
   isCyclic_of_isSplittingField_X_pow_sub_C roots (irreducible hm) L,
   finrank_of_isSplittingField_X_pow_sub_C roots (irreducible hm) L⟩

theorem card : Nat.card Gal(L/Base) = 43 := by
  have := IsSplittingField.finiteDimensional L (poly m)
  have := (extension hm L).1
  rw [IsGalois.card_aut_eq_finrank, (extension hm L).2.2]

theorem rotate : ∃ (τ : Gal(L/Base)) (a : L), τ ≠ 1 ∧ a ≠ 0 ∧
      a^43 = algebraMap Base L (value m) ∧ τ a = algebraMap Base L ξ * a := by
  let τ := (autEquivZmod (irreducible hm) L hξ).symm (Multiplicative.ofAdd (1 : ZMod 43))
  let a := rootOfSplitsXPowSubC (by decide : 0<43) (value m) L
  have he : a^43 = algebraMap Base L (value m) := rootOfSplitsXPowSubC_pow (value m) L
  have eq : τ a = algebraMap Base L ξ * a := by
    simpa only [Nat.cast_one,pow_one,Algebra.smul_def] using
      autEquivZmod_symm_apply_natCast (irreducible hm) L he hξ 1
  have nz : a ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 43 ≠ 0)] at he
    exact ((_root_.map_ne_zero _).mpr (value_ne m)) he.symm
  refine ⟨τ,a,?_,nz,he,eq⟩
  intro h
  rw [h,AlgEquiv.one_apply] at eq
  exact (hξ.map_of_injective (algebraMap Base L).injective).ne_one (by decide)
    (mul_right_cancel₀ nz (eq.symm.trans (one_mul _).symm))

variable [NumberField L]

theorem lift_root (σ : Gal(Base/ℚ)) (r : Fin 6) (b : Fin 42)
    (hr : σ Z = Z^(r.val+1)) (hb : σ ξ = ξ^(b.val+1))
    (α : L) (he : α^43 = algebraMap Base L (value m)) :
    ∃ (g : Gal(L/ℚ)) (d : Base), Extends σ g ∧ g α = α^(eigen m r b)*algebraMap Base L d := by
  obtain ⟨d,hd⟩ := action hm σ r b hr hb
  let ι := algebraMap Base L
  let i := ι.comp σ.toRingHom
  let y := α^(eigen m r b) * ι d
  have hy : (poly m).eval₂ i y = 0 := by
    rw [show poly m = X^43 - C (value m) from rfl,eval₂_sub,eval₂_X_pow,eval₂_C,sub_eq_zero]
    change (α^(eigen m r b) * ι d)^43 = ι (σ (value m))
    rw [hd,map_mul,map_pow,map_pow,mul_pow,pow_right_comm α,he]
  let e := adjoinRootXPowSubCEquiv roots (irreducible hm) he
  let φ := ((AdjoinRoot.lift i y hy).comp e.symm.toRingEquiv.toRingHom).toRatAlgHom
  let g := AlgEquiv.ofBijective φ ((Algebra.IsAlgebraic.of_finite ℚ L).algHom_bijective₂ φ φ).1
  refine ⟨g,d,?_,?_⟩
  · intro x
    change AdjoinRoot.lift i y hy (e.symm (ι x)) = i x
    rw [show e.symm (ι x) = AdjoinRoot.of (poly m) x from e.symm.commutes x,AdjoinRoot.lift_of]
  · change AdjoinRoot.lift i y hy (e.symm α) = y
    rw [show e.symm α = AdjoinRoot.root (poly m) from
      adjoinRootXPowSubCEquiv_symm_eq_root roots (irreducible hm) he,AdjoinRoot.lift_root]

theorem lift (σ : Gal(Base/ℚ)) : ∃ g : Gal(L/ℚ), Extends σ g := by
  obtain ⟨r,b,hr,hb⟩ := exponents σ
  obtain ⟨_,α,_,_,ha,_⟩ := rotate hm L
  obtain ⟨g,_,e,_⟩ := lift_root hm L σ r b hr hb α ha
  exact ⟨g,e⟩

theorem galois : IsGalois ℚ L := by
  let _ : IsScalarTower ℚ Base L := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast,map_ratCast]
  have := IsCyclotomicExtension.isGalois {301} ℚ Base
  have := (extension hm L).1
  have := IsSplittingField.finiteDimensional L (poly m)
  apply IsGalois.of_fixedField_eq_bot
  apply eq_bot_iff.mpr
  intro x hx
  have H := (IntermediateField.mem_fixedField_iff _ x).mp hx
  obtain ⟨a,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=Base) x).mpr
    (fun τ => H (τ.restrictScalars ℚ) (Subgroup.mem_top _))
  have hfixed (σ : Gal(Base/ℚ)) : σ a = a := by
    obtain ⟨g,hg⟩ := lift hm L σ
    apply (algebraMap Base L).injective
    rw [←hg, H g (Subgroup.mem_top _)]
  obtain ⟨t,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=ℚ) a).mpr hfixed
  exact IntermediateField.mem_bot.mpr ⟨t,IsScalarTower.algebraMap_apply ℚ Base L t⟩

theorem absolute_degree : Module.finrank ℚ L = 10836 := by
  let _ : IsScalarTower ℚ Base L := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast,map_ratCast]
  have := IsSplittingField.finiteDimensional L (poly m)
  rw [← Module.finrank_mul_finrank ℚ Base L, (extension hm L).2.2,
    IsCyclotomicExtension.Rat.finrank 301 Base]
  decide

#print axioms nonpower
#print axioms action
#print axioms extension
#print axioms rotate
#print axioms lift
#print axioms galois
#print axioms absolute_degree

end
end Proofs.Beal.VariableR301LiftAction
