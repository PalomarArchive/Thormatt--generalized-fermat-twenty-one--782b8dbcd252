module

public import Proofs.Beal.VariableSplitLiftAction
import Mathlib.Tactic

/-! # Conjugation on the exceptional degree-29 extension

For g sending Z ↦ Z^r, ξ ↦ ξ^b, the multiplier on the relative
Galois group is (r/7)b^10. Indeed m=(r/7)b^19 acts on the unit,
so any lift takes its 29th root α to α^m times a base-field scalar.
The multiplier times m is b modulo 29.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitConjugation
open NumberField Polynomial VariableSplitKummer VariableSplitCentered VariableSplitEigen
open VariableSplitLiftAction (exponents)
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

private theorem roots {L : Type*} [Field L] {z x y : L} (hz : IsPrimitiveRoot z 29)
    (e : x^29 = y^29) : ∃ j : ℕ, x = z^j*y := by
  rw [← mem_nthRoots (by decide : 0<29), hz.nthRoots_eq (rfl : y^29 = y^29)] at e
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp e
  exact ⟨j,hj.symm⟩

variable {E : Type*} [Field E] [NumberField E] [IsCyclotomicExtension {203} ℚ E]
variable {Z ξ : E} (hZ : IsPrimitiveRoot Z 7) (hξ : IsPrimitiveRoot ξ 29)
variable (L : Type*) [Field L] [NumberField L] [Algebra E L]
  [IsSplittingField E L (radical 29 (centered hZ hξ : 𝓞 E))]

include hZ hξ in
theorem commute (σ : Gal(E/ℚ)) (r : Fin 6) (b : Fin 28)
    (hr : σ Z = Z^(r.val+1)) (hb : σ ξ = ξ^(b.val+1))
    (g : Gal(L/ℚ)) (hg : ∀ x, g (algebraMap E L x) = algebraMap E L (σ x))
    (τ : Gal(L/E)) (x : L) :
    g (τ x) = (τ ^ multiplier r b) (g x) := by
  let ι := algebraMap E L
  let z := ι ξ
  have hz := hξ.map_of_injective ι.injective
  have h := exceptional hZ hξ
  obtain ⟨_,α,hα,_⟩ := h.rotation L
  have he : α^29 = ι (value hZ hξ) := hα
  have adjoin := Algebra.adjoin_root_eq_top_of_isSplittingField h.roots h.irreducible hα
  have hx : x ∈ Algebra.adjoin E {α} := adjoin.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | algebraMap x => rw [τ.commutes, hg, AlgEquiv.commutes]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy,map_mul,map_mul]
  | mem x hx =>
    rw [show x = α from Set.mem_singleton_iff.mp hx]
    obtain ⟨j,hj⟩ := roots hz (show (τ α)^29 = α^29 by rw [←map_pow,hα,τ.commutes])
    have power (n : ℕ) : (τ^n) α = (z^j)^n * α := by
      induction n with
      | zero => simp
      | succ n ih =>
        have fix : τ (z^j) = z^j := by rw [map_pow]; exact congrArg (·^j) (τ.commutes ξ)
        rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,fix,hj,pow_succ,mul_assoc]
    obtain ⟨d,hd⟩ := action hZ hξ σ r b hr hb
    obtain ⟨i,hi⟩ := roots hz
      (show (g α)^29 = (α^(eigen r b)*ι d)^29 by
        rw [←map_pow,he,show g (ι _) = ι _ from hg (value hZ hξ), hd,map_mul,map_pow,map_pow,
          mul_pow,pow_right_comm α,he])
    have fix : (τ^multiplier r b) z = z := AlgEquiv.commutes _ ξ
    have fix' : (τ^multiplier r b) (ι d) = ι d := AlgEquiv.commutes _ d
    have gz : g z = z^(b.val+1) := (hg ξ).trans (by rw [hb,map_pow])
    have key : ((z^j)^multiplier r b)^eigen r b = (z^(b.val+1))^j := by
      rw [←pow_mul,mul_comm,pow_right_comm z j,
        pow_eq_pow_of_modEq (pair r b) hz.pow_eq_one]
    change τ α = z^j * α at hj
    change g α = z^i * (α^(eigen r b) * ι d) at hi
    rw [hj,map_mul,map_pow,gz,hi,map_mul,map_pow,fix,map_mul,map_pow,power,fix',mul_pow,key]
    ring

include hZ hξ in
theorem conjugation [IsScalarTower ℚ E L] (g : Gal(L/ℚ)) :
    ∃ (r : Fin 6) (b : Fin 28),
      g (algebraMap E L Z) = (algebraMap E L Z)^(r.val+1) ∧
      g (algebraMap E L ξ) = (algebraMap E L ξ)^(b.val+1) ∧
      ∀ τ : Gal(L/E), g * (τ.restrictScalars ℚ) * g⁻¹ =
        (τ^multiplier r b).restrictScalars ℚ := by
  have := IsCyclotomicExtension.isGalois {203} ℚ E
  let σ := g.restrictNormal E
  obtain ⟨r,b,hr,hb⟩ := exponents hZ hξ σ
  have hg (x : E) : g (algebraMap E L x) = algebraMap E L (σ x) :=
    (g.restrictNormal_commutes E x).symm
  refine ⟨r,b,by rw [hg,hr,map_pow],by rw [hg,hb,map_pow],?_⟩
  intro τ
  rw [mul_inv_eq_iff_eq_mul]
  exact AlgEquiv.ext (commute hZ hξ L σ r b hr hb g hg τ)

include hZ hξ in
theorem at_roots (g : Gal(L/ℚ)) (r : Fin 6) (b : Fin 28)
    (hr : g (algebraMap E L Z) = (algebraMap E L Z)^(r.val+1))
    (hb : g (algebraMap E L ξ) = (algebraMap E L ξ)^(b.val+1))
    (τ : Gal(L/E)) (x : L) :
    g (τ x) = (τ^multiplier r b) (g x) := by
  let _ : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun t => by
    simp only [eq_ratCast,map_ratCast]
  have := IsCyclotomicExtension.isGalois {203} ℚ E
  let σ := g.restrictNormal E
  have hg (t : E) : g (algebraMap E L t) = algebraMap E L (σ t) :=
    (g.restrictNormal_commutes E t).symm
  have r' : σ Z = Z^(r.val+1) := by
    apply (algebraMap E L).injective
    rw [←hg,hr,map_pow]
  have b' : σ ξ = ξ^(b.val+1) := by
    apply (algebraMap E L).injective
    rw [←hg,hb,map_pow]
  exact commute hZ hξ L σ r b r' b' g hg τ x

include hZ hξ in
theorem invert_seven (g : Gal(L/ℚ))
    (hr : g (algebraMap E L Z) = (algebraMap E L Z)^6)
    (hb : g (algebraMap E L ξ) = algebraMap E L ξ)
    (τ : Gal(L/E)) (x : L) : g (τ x) = τ⁻¹ (g x) := by
  have eq : τ^29 = 1 := by rw [←(exceptional hZ hξ).card L]; exact pow_card_eq_one'
  have inv : τ^28 = τ⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ←pow_succ]
    exact eq
  rw [at_roots hZ hξ L g 5 0 hr (by simpa using hb),
    show multiplier 5 0 = 28 by decide, inv]

include hZ hξ in
theorem invert_twentynine (g : Gal(L/ℚ))
    (hr : g (algebraMap E L Z) = algebraMap E L Z)
    (hb : g (algebraMap E L ξ) = (algebraMap E L ξ)^28)
    (τ : Gal(L/E)) (x : L) : g (τ x) = τ (g x) := by
  rw [at_roots hZ hξ L g 0 27 (by simpa using hr) hb,
    show multiplier 0 27 = 1 by decide, pow_one]

#print axioms at_roots
#print axioms invert_seven
#print axioms invert_twentynine
#print axioms commute
#print axioms conjugation
end
end Proofs.Beal.VariableSplitConjugation
