module

public import Proofs.Beal.Variable161ClassNumber
public import Proofs.Beal.Variable161TwentyThreeMatrix
import all Proofs.Beal.Variable161OrbitUnits
import Mathlib.Tactic

/-! # The 23-part of the class number at conductor 161

Use the same orbit subgroup as `Variable161ClassNumber.class_number_formula`.
The new reduction at 1289 detects the real logarithms and the torsion direction
modulo 23rd powers. The index is already known to be finite.
-/

@[expose] public section
namespace Proofs.Beal.Variable161TwentyThree

open NumberField Polynomial
open Variable161OrbitUnits (E O U H Conductor generator generator_primitive gen factor factor_val
  place place_add exponents realFactor torsionGen basisUnit basis_mem unit_rank orbitUnits
  orbit_finite_index)
noncomputable section
set_option maxRecDepth 4000

abbrev P := ZMod 1289
abbrev F := ZMod 23

private instance : Fact (Nat.Prime 1289) := ⟨by norm_num⟩
local instance : IsCyclotomicExtension {161} ℚ E := CyclotomicField.isCyclotomicExtension 161 ℚ

theorem root_order : IsPrimitiveRoot (256 : P) 161 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 161) (by decide +kernel) ?_
  intro k hk hlt
  have checked : ∀ i : Fin 161, 0 < i.val → (256 : P)^i.val ≠ 1 := by decide +kernel
  exact checked ⟨k, hlt⟩ hk

set_option backward.isDefEq.respectTransparency false in
def specialize (a : Conductor) (ha : a.val.Coprime 161) : O →ₐ[ℤ] P :=
  generator_primitive.integralPowerBasis.lift ((256 : P)^a.val) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly.algebraMap_eq
      (show Function.Injective (algebraMap O E) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ generator) = 0
    rw [← show cyclotomic 161 ℤ = minpoly ℤ generator from cyclotomic_eq_minpoly
      generator_primitive (by decide), aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (root_order.pow_of_coprime a.val ha).isRoot_cyclotomic (by decide))

theorem specialize_gen (a : Conductor) (ha : a.val.Coprime 161) :
    specialize a ha gen = (256 : P)^a.val := by
  change specialize a ha generator_primitive.toInteger = _
  rw [← generator_primitive.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

def reduceUnit (a : Conductor) (ha : a.val.Coprime 161) : U →* Pˣ :=
  Units.map (specialize a ha).toRingHom.toMonoidHom

private theorem specialize_factor (a b : Conductor) (ha : a.val.Coprime 161)
    (hb : b.val.Coprime 161) :
    (reduceUnit a ha (factor b hb) : P) =
      (1 - 256^(a*b).val) := by
  change specialize a ha (factor b hb : O) = _
  simp only [factor_val, map_sub, map_one, map_pow, specialize_gen,
    ← pow_mul (256 : P) a.val b.val, ZMod.val_mul]
  rw [← pow_eq_pow_mod _ root_order.pow_eq_one]

def realUnit (a : Conductor) : P :=
  (1 - 256^a.val) * (1 - 256^(-a).val)

theorem specialize_real (a : Conductor) (ha : a.val.Coprime 161) (h : H) :
    (reduceUnit a ha (realFactor h) : P) = realUnit (a * place h) := by
  simp only [realFactor, map_mul, Units.val_mul, specialize_factor, mul_neg, realUnit]

private theorem inverse_value (a : Conductor) : (256 : P)^(-a).val = (256^a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, pow_eq_pow_mod _ root_order.pow_eq_one, ← ZMod.val_add, neg_add_cancel,
    ZMod.val_zero, pow_zero]

def realWord (x : H → F) : U := ∏ h : H, (realFactor h)^(x h).val

private def opposite : U →* Pˣ :=
  reduceUnit 1 (by decide) / reduceUnit (-1) (by decide)

private theorem opposite_real (h : H) : opposite (realFactor h) = 1 := by
  apply div_eq_one.mpr
  apply Units.ext
  rw [specialize_real, specialize_real, one_mul, neg_one_mul, realUnit, realUnit, neg_neg]
  exact mul_comm _ _

private theorem opposite_torsion :
    (opposite torsionGen : P) = (256 : P) / 256^160 := by
  change ((reduceUnit 1 _ torsionGen / reduceUnit (-1) _ torsionGen : Pˣ) : P) = _
  rw [Units.val_div_eq_div_val]
  change specialize 1 _ (torsionGen : O) / specialize (-1) _ (torsionGen : O) = _
  simp only [torsionGen, IsUnit.unit_spec, specialize_gen]
  rfl

theorem torsion_detected {t : F} {x : H → F} {w : U}
    (hw : torsionGen ^ t.val * realWord x = w^23) : t = 0 := by
  have realTrivial : opposite (realWord x) = 1 := by
    simp only [realWord, map_prod, map_pow, opposite_real, one_pow, Finset.prod_const_one]
  have hu := congrArg opposite hw
  simp only [map_mul, map_pow, realTrivial, mul_one] at hu
  have eq := congrArg (fun v : Pˣ => (v : P)^56) hu
  change ((opposite torsionGen : P)^t.val)^56 = ((opposite w : P)^23)^56 at eq
  rw [opposite_torsion, ← pow_mul (opposite w : P),
    ZMod.pow_card_sub_one_eq_one (opposite w).ne_zero] at eq
  have test : ∀ a : F, (((256 : P) / 256^160)^a.val)^56 = 1 → a = 0 := by decide +kernel
  exact test t eq

open Variable161TwentyThreeMatrix (residue log23 log_pow log_prod constant_of_kernel)

/-- The split-prime circulant comes from actual maps of the full integer ring. -/
theorem specialize_residue (i j : H) :
    (reduceUnit (place j) (exponents j).1 (realFactor i) : P) = residue (i+j) := by
  rw [specialize_real, mul_comm, ← place_add, realUnit, inverse_value]
  unfold residue Variable161OrbitMatrix.exponent Variable161OrbitUnits.place
  rfl

/-- A relation modulo 23rd powers has constant coefficients. -/
theorem relation {x : H → F} {w : U} (hw : realWord x = w^23) : ∀ i, x i = x 0 := by
  apply constant_of_kernel
  intro j
  let f := reduceUnit (place j) (exponents j).1
  have eq := congrArg (fun u : U => (f u : P)) hw
  simp only [realWord, map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val] at eq
  have h := congrArg log23 eq
  rw [log_prod _ (fun i => pow_ne_zero _ (f (realFactor i)).ne_zero),
    log_pow (f w).ne_zero] at h
  have term (i : H) :
      log23 ((f (realFactor i) : P) ^ (x i).val) = x i * log23 (residue (i+j)) := by
    rw [log_pow (f (realFactor i)).ne_zero, ZMod.natCast_zmod_val]
    exact congrArg (fun z => x i * log23 z) (specialize_residue i j)
  simp only [term, show (↑(23 : ℕ) : ZMod 23) = 0 by decide, zero_mul] at h
  exact h

theorem independent_units {x : H → F} (omitted : H) (absent : x omitted = 0)
    (power : ∃ w : U, realWord x = w^23) : x = 0 := by
  obtain ⟨_, hw⟩ := power
  funext i
  exact (relation hw i).trans ((relation hw omitted).symm.trans absent)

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

def unitPowers := (powMonoidHom 23 : U →* U).range
abbrev Q := U ⧸ unitPowers
abbrev cls := QuotientGroup.mk' unitPowers

private theorem killed (u : U) : (cls u)^23 = 1 := by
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
  change w^23 = basisWord x at hw
  rw [split_word] at hw
  have zero := torsion_detected hw.symm
  have real : masked x = 0 := independent_units 0 (by simp [masked])
    ⟨w, by simpa [zero] using hw.symm⟩
  funext h
  by_cases e : h = 0
  · simpa [e] using zero
  · simpa [masked, e] using congrFun real h

private theorem reduce_power {A : Type*} [CommGroup A] (v : A) (hv : v^23 = 1) (k : ℤ) :
    v^k = v^((k : F).val) := by
  have hk : v^(23 : ℤ) = 1 := by exact_mod_cast hv
  calc
    _ = v^(k%23 + 23*(k/23)) := congrArg (v^·) (Int.emod_add_mul_ediv k 23).symm
    _ = v^(k%23) := by rw [zpow_add, zpow_mul v 23 (k/23), hk, one_zpow, mul_one]
    _ = _ := by rw [← zpow_natCast, ZMod.val_intCast]; congr 1

private theorem reduce_zpow (u : U) (k : ℤ) : (cls u)^k = (cls u)^((k : F).val) :=
  reduce_power (A := Q) (cls u) (killed u) k

private abbrev DirichletCoordinates := F × (Fin (NumberField.Units.rank E) → F)

private theorem bounded : ∃ f : DirichletCoordinates → Additive Q, Function.Surjective f := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := NumberField.Units.torsion E)
  refine ⟨fun c => Additive.ofMul ((cls (g : U))^c.1.val *
    ∏ i, (cls (NumberField.Units.fundSystem E i))^(c.2 i).val), ?_⟩
  intro q
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective unitPowers q.toMul
  obtain ⟨⟨t, m⟩, ht, _⟩ := NumberField.Units.exist_unique_eq_mul_prod E u
  obtain ⟨k, hk⟩ := hg t
  refine ⟨((k : F), fun i => (m i : F)), ?_⟩
  apply Additive.toMul.injective
  rw [← hu, ht]
  change _ = cls ((t : U) * ∏ i, NumberField.Units.fundSystem E i ^ m i)
  rw [← hk, Subgroup.coe_zpow, map_mul, map_zpow, map_prod]
  simp only [map_zpow, reduce_zpow, toMul_ofMul]

/-- The order-161 generator and
65 real circular units give all integral unit classes modulo 23rd powers. -/
theorem representatives (u : U) : ∃ (x : H → F) (w : U), u = basisWord x * w^23 := by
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
  change w^23 = u / basisWord x at hw
  exact ⟨x, w, (div_eq_iff_eq_mul.mp hw.symm).trans (mul_comm ..)⟩

/-- The previous computation gives finiteness, so surjectivity alone
suffices to exclude 23-torsion in the quotient. -/
theorem index_prime_to_twenty_three : ¬ 23 ∣ orbitUnits.index := by
  let _ := orbit_finite_index
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  have surj : Function.Surjective (fun g : U ⧸ orbitUnits => g^23) := by
    intro q
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective orbitUnits q
    obtain ⟨e,w,hu⟩ := representatives u
    have mem : basisWord e ∈ orbitUnits :=
      orbitUnits.prod_mem fun i _ => orbitUnits.pow_mem (basis_mem i) _
    use QuotientGroup.mk' orbitUnits w
    have trivial : QuotientGroup.mk' orbitUnits (basisWord e) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr mem
    rw [hu, map_mul, map_pow, trivial]
    exact (_root_.one_mul ((QuotientGroup.mk' orbitUnits w)^23)).symm
  rw [Subgroup.index_eq_card]
  intro hd
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 23 hd
  have inj := Finite.injective_iff_surjective.mpr surj
  have g1 := inj (show g^23 = (1 : U ⧸ orbitUnits)^23 by rw [←hg,pow_orderOf_eq_one,one_pow])
  simp [g1] at hg

/-- The power of 23 in the class number is zero. -/
theorem class_number_twenty_threes : ¬ 23 ∣ classNumber (CyclotomicField 161 ℚ) := by
  rw [Variable161ClassNumber.class_number_formula]
  intro h
  exact index_prime_to_twenty_three (((by decide : Nat.Prime 23).dvd_mul.mp h).resolve_left (by decide))

#print axioms specialize_residue
#print axioms torsion_detected
#print axioms independent_units
#print axioms representatives
#print axioms index_prime_to_twenty_three
#print axioms class_number_twenty_threes

end
end Proofs.Beal.Variable161TwentyThree
