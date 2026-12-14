module

public import Proofs.Beal.VariableSplitSymbolParameters
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic

/-! # Coefficient inversion and coordinate exchange on two rational variables

Only the primitive root has to be inverted. The independent variables
are fixed under coefficient conjugation. The exchange fixes all constants.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolSymmetry
open VariableSplitSymbolDisk VariableSplitSymbolParameters
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {k : Type*} [Field k]

def twist (σ : k ≃+* k) : K k ≃+* K k :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv I σ)

theorem twist_ground (σ : k ≃+* k) (a : k) :
    twist σ (ground k a) = ground k (σ a) := by
  rw [twist, ground, RingHom.comp_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
  rfl

theorem twist_coord (σ : k ≃+* k) (i : I) :
    twist σ (coord k i) = coord k i := by
  rw [twist, coord, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    MvPolynomial.mapEquiv_apply, MvPolynomial.map_X]

def exchange (k : Type*) [Field k] : K k ≃+* K k :=
  IsFractionRing.ringEquivOfRingEquiv
    (MvPolynomial.renameEquiv k (Equiv.swap (0 : I) 1)).toRingEquiv

theorem exchange_ground (a : k) : exchange k (ground k a) = ground k a := by
  rw [exchange,ground,RingHom.comp_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_toRingEquiv,MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_C]

theorem exchange_coord (i : I) : exchange k (coord k i) = coord k (Equiv.swap 0 1 i) := by
  simp only [exchange,coord,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_toRingEquiv,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X]

open Polynomial

variable {q : ℕ} {L Γ : Type*} [Field L] [CharZero L] [Group Γ] [MulSemiringAction Γ L]

omit [CharZero L] in
private theorem cyclotomic_ext {f : ℚ[X]} {a b : AdjoinRoot f →+* L}
    (eq : a (AdjoinRoot.root f) = b (AdjoinRoot.root f)) : a = b := by
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  have h : a.comp (AdjoinRoot.mk f) = b.comp (AdjoinRoot.mk f) := by
    apply Polynomial.ringHom_ext
    · intro c
      exact DFunLike.congr_fun
        (RingHom.ext_rat (a.comp (AdjoinRoot.of f)) (b.comp (AdjoinRoot.of f))) c
    · exact eq
  exact DFunLike.congr_fun h p

/-- Take the cyclotomic coefficient field, with its primitive root prescribed
by the target. Every automorphism fixing that root fixes this whole field. -/
theorem coefficient {ξ : L} (pos : 0 < q) (prim : IsPrimitiveRoot ξ q)
    (fix : ∀ g : Γ, g • ξ = ξ) :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (ζ : k) (σ : k ≃+* k) (ι : k →+* L),
      IsPrimitiveRoot ζ q ∧ σ ζ = ζ⁻¹ ∧ ι ζ = ξ ∧ ∀ (g : Γ) (a : k), g • ι a = ι a := by
  let f := cyclotomic q ℚ
  let : Fact (Irreducible f) := ⟨cyclotomic.irreducible_rat pos⟩
  let k := AdjoinRoot f
  let ζ := AdjoinRoot.root f
  have hξ : f.eval₂ (algebraMap ℚ L) ξ = 0 := by
    simp only [f, eval₂_eq_eval_map, map_cyclotomic]
    exact prim.isRoot_cyclotomic pos
  let ι := AdjoinRoot.lift (algebraMap ℚ L) ξ hξ
  have eq : ι ζ = ξ := AdjoinRoot.lift_root hξ
  have hp : IsPrimitiveRoot ζ q := IsPrimitiveRoot.of_map_of_injective
    (show IsPrimitiveRoot (ι ζ) q by rw [eq]; exact prim) ι.injective
  have hz : f.eval₂ (algebraMap ℚ k) ζ⁻¹ = 0 := by
    simp only [f, eval₂_eq_eval_map, map_cyclotomic]
    exact hp.inv.isRoot_cyclotomic pos
  let s : k →+* k := AdjoinRoot.lift (algebraMap ℚ k) ζ⁻¹ hz
  have h : s ζ = ζ⁻¹ := AdjoinRoot.lift_root hz
  have hi : Function.Involutive s := by
    have u : s.comp s = RingHom.id k := by
      apply cyclotomic_ext
      change s (s ζ) = ζ
      rw [h,map_inv₀,h,inv_inv]
    exact fun x => DFunLike.congr_fun u x
  let σ : k ≃+* k := {s with invFun := s, left_inv := hi, right_inv := hi}
  refine ⟨k,inferInstance,inferInstance,ζ,σ,ι,hp,h,eq,?_⟩
  intro g a
  have e : (MulSemiringAction.toRingHom Γ L g).comp ι = ι := by
    apply cyclotomic_ext
    change g • ι ζ = ι ζ
    rw [eq,fix]
  exact DFunLike.congr_fun e a

#print axioms coefficient
#print axioms exchange_coord
#print axioms exchange_ground
#print axioms twist_coord
#print axioms twist_ground
end
end Proofs.Beal.VariableSplitSymbolSymmetry
