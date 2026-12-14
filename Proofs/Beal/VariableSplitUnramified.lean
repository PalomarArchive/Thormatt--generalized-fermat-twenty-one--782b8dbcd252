module

public import Proofs.Beal.VariableSplitKummer
public import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Tactic

/-! # Trivial inertia from a normalized Kummer generator

For α^p=u, put β=(α−1)/(ζ−1), where ζ is a primitive pth root.
The product of β−(1+ζ+⋯+ζ^(i−1)) over i=0,...,p−1 is integral,
so β is integral. The rotation τ satisfies τβ−β=α, a unit. Thus τ
lies in no inertia group. This suffices because the degree is prime.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnramified
open NumberField Polynomial VariableSplitKummer
open scoped VariableSplitAuxiliary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]

private theorem integral {L : Type*} [Field L] [NumberField L]
    (a : ℕ → 𝓞 L) (b : 𝓞 L) (y : L)
    (e : ∏ i ∈ Finset.range p, (y - (a i : L)) = b) :
    IsIntegral ℤ y := by
  refine isIntegral_trans (A := 𝓞 L) y
    ⟨(∏ i ∈ Finset.range p, (X - C (a i))) - C b, ?_, ?_⟩
  · apply (monic_prod_X_sub_C a _).sub_of_left
    apply lt_of_le_of_lt degree_C_le
    rw [degree_eq_natDegree (monic_prod_X_sub_C a _).ne_zero,
      natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]
    simpa using (show (0:WithBot ℕ) < p from WithBot.coe_lt_coe.mpr (Fact.out : p.Prime).pos)
  · rw [← aeval_def, map_sub, map_prod, aeval_C]
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero]
    exact e

private theorem product_formula {L : Type*} [Field L]
    {z α : L} (hz : IsPrimitiveRoot z p) (a : ℕ → L)
    (ha : ∀ i, (z-1)*a i = z^i-1) {b : L} (hb : α^p-1=(z-1)^(p+1)*b) :
    ∏ i ∈ Finset.range p, ((α-1)/(z-1) - a i) = (z-1)*b := by
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr (hz.ne_one (Fact.out : p.Prime).one_lt)
  have fac := congrArg (eval α)
    (X_pow_sub_C_eq_prod hz (Fact.out : p.Prime).pos (one_pow p))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one] at fac
  apply mul_left_cancel₀ (pow_ne_zero p hn)
  rw [← mul_assoc, ← pow_succ, ← hb, fac]
  have he : (z-1)^p = ∏ _i ∈ Finset.range p, (z-1) := by simp
  rw [he, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [mul_sub, mul_div_cancel₀ _ hn, ha]
  ring

def geom (ζ : 𝓞 E) (i : ℕ) : 𝓞 E := ∑ j ∈ Finset.range i, ζ^j

variable {ζ : E} {u : 𝓞 E} (h : Data p ζ u)
variable (L : Type*) [Field L] [NumberField L] [Algebra E L]
  [IsSplittingField E L (radical p u)]

include h in
theorem witness : ∃ (τ : Gal(L/E)) (β : 𝓞 L), IsUnit (τ • β - β) ∧
    algebraMap (𝓞 E) (𝓞 L) (h.root.toInteger - 1) ∣
      ∏ i ∈ Finset.range p, (β - algebraMap (𝓞 E) (𝓞 L) (geom h.root.toInteger i)) := by
  obtain ⟨τ,α,hα,hτ⟩ := h.rotation L
  let ι := algebraMap E L
  let f := algebraMap (𝓞 E) (𝓞 L)
  let π := h.root.toInteger - 1
  let c := geom h.root.toInteger
  have hc (i : ℕ) : (ι ζ-1) * (f (c i) : L) = (ι ζ)^i-1 := by
    have e := congrArg ((algebraMap (𝓞 L) L).comp f) (mul_geom_sum h.root.toInteger i)
    rw [map_mul,map_sub,map_one,map_sub,map_pow,map_one] at e
    exact e
  obtain ⟨b,hb⟩ := h.congruent
  have hb' : α^p-1=(ι ζ-1)^(p+1)*(f b:L) := by
    rw [hα]
    have e := congrArg (ι.comp (algebraMap (𝓞 E) E)) hb
    rw [map_sub,map_one,map_mul,map_pow,map_sub,map_one] at e
    exact e
  have hz := h.root.map_of_injective ι.injective
  have e := product_formula hz (fun i => (f (c i) : L)) hc hb'
  let y := (α-1)/(ι ζ-1)
  let β : 𝓞 L := ⟨y,integral (p:=p) (fun i => f (c i)) (f π*f b) y (by
    change (∏ i ∈ Finset.range p, (y - ↑(f (c i)))) = algebraMap (𝓞 L) L (f π*f b)
    unfold π
    rw [map_mul,map_sub,map_sub,map_one,map_one]
    exact e)⟩
  refine ⟨τ,β,?_, f b, ?_⟩
  · have he : τ y - y = α := by
      have hn := sub_ne_zero.mpr (hz.ne_one (Fact.out : p.Prime).one_lt)
      unfold y ι
      rw [map_div₀,map_sub,map_one,map_sub,map_one,τ.commutes,hτ,←sub_div,div_eq_iff hn]
      ring
    have eq : (τ • β - β)^p = f u := by
      apply RingOfIntegers.ext
      change (τ y-y)^p = _
      rw [he]
      exact hα
    rw [← isUnit_pow_iff (Fact.out : p.Prime).ne_zero, eq]
    exact h.unit.map f
  · apply RingOfIntegers.ext
    change (algebraMap (𝓞 L) L) _ = (algebraMap (𝓞 L) L) _
    rw [map_prod,map_mul]
    simp only [map_sub,map_one]
    exact e

include h in
theorem inertia (P : Ideal (𝓞 L)) [hp : P.IsPrime] : P.inertia Gal(L/E) = ⊥ := by
  have : Fact (Nat.card Gal(L/E)).Prime := ⟨by rw [h.card L]; exact Fact.out⟩
  refine (P.inertia Gal(L/E)).eq_bot_or_eq_top_of_prime_card.resolve_right fun top => ?_
  obtain ⟨τ, β, hu, _⟩ := witness h L
  have ht : τ ∈ P.inertia Gal(L/E) := top.symm ▸ Subgroup.mem_top _
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_inertia.mp ht β) hu)

variable [NumberField E]

include h in
theorem unramified (P : Ideal (𝓞 L)) [P.IsPrime] :
    P.ramificationIdx (𝓞 E) = 1 := by
  have := (h.extension L).1
  have : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  let q := P.under (𝓞 E)
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx q P Gal(L/E),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(L/E)) q P, inertia h L P]
  simp

open VariableSplitCentered
variable {Z ξ : E} (hZ : IsPrimitiveRoot Z 7) (hξ : IsPrimitiveRoot ξ 29)
variable [IsCyclotomicExtension {203} ℚ E]

theorem exceptional_unramified (F : Type*) [Field F] [NumberField F] [Algebra E F]
    [IsSplittingField E F (radical 29 (centered hZ hξ : 𝓞 E))]
    (P : Ideal (𝓞 F)) [P.IsPrime] : P.ramificationIdx (𝓞 E) = 1 :=
  unramified (exceptional hZ hξ) F P

#print axioms witness
#print axioms inertia
#print axioms unramified
#print axioms exceptional_unramified
end
end Proofs.Beal.VariableSplitUnramified
