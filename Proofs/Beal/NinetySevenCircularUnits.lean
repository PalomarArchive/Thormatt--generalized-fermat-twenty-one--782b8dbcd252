module

public import Proofs.Beal.NinetySevenCharacterIdeal
public import Proofs.Beal.NinetySevenCircularResidues
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic

/-! # Global units detected at the split prime 50,441 -/

@[expose] public section
namespace Proofs.Beal.NinetySevenCircularUnits

open NumberField Polynomial NinetySevenSaturation NinetySevenGlobalCharacter
open NinetySevenCircularResidues
noncomputable section
set_option maxRecDepth 4000

abbrev O := 𝓞 upper
abbrev U := Oˣ
def gen : O := generator_primitive.toInteger

theorem primitive : IsPrimitiveRoot gen 485 :=
  (show IsPrimitiveRoot (algebraMap O upper gen) 485 from generator_primitive).of_map_of_injective
    (RingOfIntegers.coe_injective (K := upper))

private theorem conductor {p : ℕ} (hp : p.Prime) (k : ℕ) : p^k ≠ 485 := by
  intro eq
  have h5 : 5 ∣ p := (by decide : Nat.Prime 5).dvd_of_dvd_pow
    (eq ▸ (by decide : 5 ∣ 485))
  have h97 : 97 ∣ p := (by decide : Nat.Prime 97).dvd_of_dvd_pow
    (eq ▸ (by decide : 97 ∣ 485))
  have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5
  omega

/-- The integral unit 1−ζᵃ for every primitive exponent a. -/
def factor (a : Conductor) (ha : a.val.Coprime 485) : U :=
  (show IsUnit (1 - gen ^ a.val) by
    apply isUnit_iff_dvd_one.mpr
    have root := (isRoot_cyclotomic_iff_charZero (by decide : 0 < 485)).mpr
      (primitive.pow_of_coprime a.val ha)
    simpa only [eval_one_cyclotomic_not_prime_pow conductor, root.eq_zero, sub_zero]
      using sub_dvd_eval_sub (1 : O) (gen ^ a.val) (cyclotomic 485 O)).unit

theorem exponents : ∀ h : H, (place h).val.Coprime 485 ∧ (-(place h)).val.Coprime 485 := by
  decide +kernel

def realFactor (h : H) : U :=
  factor (place h) (exponents h).1 * factor (-place h) (exponents h).2

set_option backward.isDefEq.respectTransparency false in
def specialize (a : Conductor) (ha : a.val.Coprime 485) : O →ₐ[ℤ] P :=
  generator_primitive.integralPowerBasis.lift ((8500 : P)^a.val) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly.algebraMap_eq
      (show Function.Injective (algebraMap O upper) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ generator) = 0
    rw [← show cyclotomic 485 ℤ = minpoly ℤ generator from cyclotomic_eq_minpoly
      generator_primitive (by decide), aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (root_order.pow_of_coprime a.val ha).isRoot_cyclotomic (by decide))

theorem specialize_gen (a : Conductor) (ha : a.val.Coprime 485) :
    specialize a ha gen = (8500 : P)^a.val := by
  change specialize a ha generator_primitive.toInteger = _
  rw [← generator_primitive.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

def reduceUnit (a : Conductor) (ha : a.val.Coprime 485) : U →* Pˣ :=
  Units.map (specialize a ha).toRingHom.toMonoidHom

private theorem specialize_factor (a b : Conductor) (ha : a.val.Coprime 485) (hb : b.val.Coprime 485) :
    (reduceUnit a ha (factor b hb) : P) = 1 - (8500 : P)^(a*b).val := by
  change specialize a ha (factor b hb : O) = _
  simp only [factor, IsUnit.unit_spec, map_sub, map_one, map_pow, specialize_gen, ← pow_mul,
    ZMod.val_mul]
  rw [← pow_eq_pow_mod _ root_order.pow_eq_one]

theorem specialize_real (a : Conductor) (ha : a.val.Coprime 485) (h : H) :
    (reduceUnit a ha (realFactor h) : P) = realUnit (a * place h) := by
  simp only [realFactor, map_mul, Units.val_mul, specialize_factor, mul_neg, realUnit]

def realWord (x : H → F) : U := ∏ h : H, (realFactor h)^(x h).val

theorem independent_units {x : H → F} (omitted : H) (absent : x omitted = 0)
    (fifth : ∃ w : U, realWord x = w^5) : x = 0 := by
  apply detect_fifth_powers omitted absent
  obtain ⟨w, hw⟩ := fifth
  intro s
  use reduceUnit (place s) (exponents s).1 w
  have eq := congrArg (fun u : U => (reduceUnit (place s) (exponents s).1 u : P)) hw
  simpa only [realWord, map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val,
    specialize_real] using eq

/-- A fifth root in the number field of an integral unit is an integral unit. -/
theorem lift_fifth {u : U} {y : upper} (hy : y^5 = ((u : O) : upper)) :
    ∃ w : U, u = w^5 := by
  have hi : IsIntegral ℤ y := IsIntegral.of_pow (by decide : 0 < 5) (hy ▸ (u : O).property)
  let v : O := ⟨y, hi⟩
  have hv : v^5 = (u : O) := Subtype.ext hy
  have unit : IsUnit v := (isUnit_pow_iff (by decide : 5 ≠ 0)).mp (hv ▸ u.isUnit)
  exact ⟨unit.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hv])⟩

theorem independent_field {x : H → F} (omitted : H) (absent : x omitted = 0)
    (fifth : ∃ y : upper, y^5 = ((realWord x : O) : upper)) : x = 0 := by
  obtain ⟨y, hy⟩ := fifth
  exact independent_units omitted absent (lift_fifth hy)

/-- This torsion generator and 191 of the real units will cover every class. -/
def torsionGen : U := (primitive.isUnit (by decide)).unit

private def opposite : U →* Pˣ :=
  reduceUnit 1 (by decide) / reduceUnit (-1) (by decide)

private theorem opposite_real (h : H) : opposite (realFactor h) = 1 := by
  apply div_eq_one.mpr
  apply Units.ext
  rw [specialize_real, specialize_real, one_mul, neg_one_mul]
  simp [realUnit, mul_comm]

private theorem opposite_torsion :
    (opposite torsionGen : P) = (8500 : P) / 8500^484 := by
  change ((reduceUnit 1 _ torsionGen / reduceUnit (-1) _ torsionGen : Pˣ) : P) = _
  rw [Units.val_div_eq_div_val]
  change specialize 1 _ (torsionGen : O) / specialize (-1) _ (torsionGen : O) = _
  simp only [torsionGen, IsUnit.unit_spec, specialize_gen]
  rfl

theorem torsion_detected {t : F} {x : H → F} {w : U}
    (hw : torsionGen ^ t.val * realWord x = w^5) : t = 0 := by
  have realTrivial : opposite (realWord x) = 1 := by
    simp only [realWord, map_prod, map_pow, opposite_real, one_pow, Finset.prod_const_one]
  have hu := congrArg opposite hw
  simp only [map_mul, map_pow, realTrivial, mul_one] at hu
  have eq := congrArg (fun v : Pˣ => (v : P)^10088) hu
  change ((opposite torsionGen : P)^t.val)^10088 = ((opposite w : P)^5)^10088 at eq
  rw [opposite_torsion, ← pow_mul (opposite w : P), ZMod.pow_card_sub_one_eq_one (opposite w).ne_zero] at eq
  have test : ∀ a : F, (((8500 : P) / 8500^484)^a.val)^10088 = 1 → a = 0 := by decide +kernel
  exact test t eq

def basisUnit (h : H) : U := if h = 0 then torsionGen else realFactor h
def basisWord (x : H → F) : U := ∏ h : H, (basisUnit h)^(x h).val

private def masked (x : H → F) (h : H) : F := if h = 0 then 0 else x h

private theorem split_word (x : H → F) :
    basisWord x = torsionGen^(x 0).val * realWord (masked x) := by
  calc
    _ = ∏ h : H, (if h = 0 then torsionGen^(x 0).val else 1) *
        (realFactor h)^(masked x h).val := by
      apply Finset.prod_congr rfl
      intro h _
      by_cases eq : h = 0 <;> simp [basisUnit, masked, eq]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true, realWord]

def unitPowers := (powMonoidHom 5 : U →* U).range
abbrev Q := U ⧸ unitPowers
abbrev cls := QuotientGroup.mk' unitPowers

private theorem killed (u : U) : (cls u)^5 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

private def encode : (H → F) →+ Additive Q where
  toFun x := Additive.ofMul (cls (basisWord x))
  map_zero' := by change cls (basisWord 0) = 1; simp [basisWord]
  map_add' x y := by
    change cls (basisWord (x+y)) = cls (basisWord x) * cls (basisWord y)
    simp only [basisWord, map_prod, map_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro h _
    rw [Pi.add_apply, ZMod.val_add, ← pow_eq_pow_mod _ (killed _), pow_add]

private theorem encode_injective : Function.Injective encode := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x eq
  change cls (basisWord x) = 1 at eq
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp eq
  change w^5 = basisWord x at hw
  rw [split_word] at hw
  have zero := torsion_detected hw.symm
  have real : masked x = 0 := independent_units 0 (by simp [masked])
    ⟨w, by simpa [zero] using hw.symm⟩
  funext h
  by_cases e : h = 0
  · simpa [e] using zero
  · simpa [masked, e] using congrFun real h

theorem unit_rank : NumberField.Units.rank upper = 191 := by
  have real := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero upper (by decide : 2 < 485)
  have sig := InfinitePlace.card_add_two_mul_card_eq_rank upper
  rw [real, field_degree] at sig
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, real]
  omega

private theorem reduce_power {A : Type*} [CommGroup A] (v : A) (hv : v^5 = 1) (k : ℤ) :
    v^k = v^((k : F).val) := by
  have hk : v^(5 : ℤ) = 1 := by exact_mod_cast hv
  calc
    _ = v^(k%5 + 5*(k/5)) := congrArg (v^·) (Int.emod_add_mul_ediv k 5).symm
    _ = v^(k%5) := by rw [zpow_add, zpow_mul v 5 (k/5), hk, one_zpow, mul_one]
    _ = _ := by rw [← zpow_natCast, ZMod.val_intCast]; congr 1

private theorem reduce_zpow (u : U) (k : ℤ) : (cls u)^k = (cls u)^((k : F).val) :=
  reduce_power (A := Q) (cls u) (killed u) k

private abbrev DirichletCoordinates := F × (Fin (NumberField.Units.rank upper) → F)

private theorem bounded : ∃ f : DirichletCoordinates → Additive Q, Function.Surjective f := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := NumberField.Units.torsion upper)
  refine ⟨fun c => Additive.ofMul ((cls (g : U))^c.1.val *
    ∏ i, (cls (NumberField.Units.fundSystem upper i))^(c.2 i).val), ?_⟩
  intro q
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective unitPowers q.toMul
  obtain ⟨⟨t, m⟩, ht, _⟩ := NumberField.Units.exist_unique_eq_mul_prod upper u
  obtain ⟨k, hk⟩ := hg t
  refine ⟨((k : F), fun i => (m i : F)), ?_⟩
  apply Additive.toMul.injective
  rw [← hu, ht]
  change _ = cls ((t : U) * ∏ i, NumberField.Units.fundSystem upper i ^ m i)
  rw [← hk, Subgroup.coe_zpow, map_mul, map_zpow, map_prod]
  simp only [map_zpow, reduce_zpow, toMul_ofMul]

/-- A fifth-root-of-unity class (represented by the order-485 generator) and
191 real circular units give all integral unit classes modulo fifth powers. -/
theorem representatives (u : U) : ∃ (x : H → F) (w : U), u = basisWord x * w^5 := by
  classical
  obtain ⟨f, hf⟩ := bounded
  let : Finite (Additive Q) := Finite.of_surjective f hf
  let : Fintype (Additive Q) := Fintype.ofFinite _
  have size : Fintype.card DirichletCoordinates = Fintype.card (H → F) := by
    simp [DirichletCoordinates, H, F, unit_rank]
  have surj : Function.Surjective encode := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨encode_injective, ?_⟩).surjective
    exact le_antisymm (Fintype.card_le_of_injective _ encode_injective)
      ((Fintype.card_le_of_surjective f hf).trans_eq size)
  obtain ⟨x, hx⟩ := surj (Additive.ofMul (cls u))
  change cls (basisWord x) = cls u at hx
  have trivial : cls (u / basisWord x) = 1 := by rw [_root_.map_div, hx, div_self']
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp trivial
  change w^5 = u / basisWord x at hw
  exact ⟨x, w, (div_eq_iff_eq_mul.mp hw.symm).trans (mul_comm ..)⟩

end
end Proofs.Beal.NinetySevenCircularUnits
