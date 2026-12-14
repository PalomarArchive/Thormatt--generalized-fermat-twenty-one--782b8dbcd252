module

public import Proofs.Beal.Variable497OrbitMatrix

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-! # The corrected orbit of cyclotomic units at conductor 497

The geometric factor corrects the even character directions at conductor 7.
We specialize the integral units at a prime above 23857 and test their
71st-power classes using its conjugates.
-/

@[expose] public section
namespace Proofs.Beal.Variable497OrbitUnits

open NumberField Polynomial
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 512
set_option maxHeartbeats 1600000

abbrev E := CyclotomicField 497 ℚ
abbrev O := 𝓞 E
abbrev U := Oˣ
abbrev P := ZMod 23857
abbrev H := ZMod 210
abbrev F := ZMod 71
abbrev Conductor := ZMod 497

private instance : Fact (Nat.Prime 23857) := ⟨by norm_num⟩
local instance : IsCyclotomicExtension {497} ℚ E := CyclotomicField.isCyclotomicExtension 497 ℚ

abbrev generator := IsCyclotomicExtension.zeta 497 ℚ E

theorem generator_primitive : IsPrimitiveRoot generator 497 :=
  IsCyclotomicExtension.zeta_spec 497 ℚ E

def gen : O := generator_primitive.toInteger

theorem primitive : IsPrimitiveRoot gen 497 :=
  (show IsPrimitiveRoot (algebraMap O E gen) 497 from generator_primitive).of_map_of_injective
    (RingOfIntegers.coe_injective (K := E))

private theorem conductor {p : ℕ} (hp : p.Prime) (k : ℕ) : p^k ≠ 497 := by
  intro eq
  have h7 : 7 ∣ p := (by decide : Nat.Prime 7).dvd_of_dvd_pow
    (eq ▸ (by decide : 7 ∣ 497))
  have h71 : 71 ∣ p := (by decide : Nat.Prime 71).dvd_of_dvd_pow
    (eq ▸ (by decide : 71 ∣ 497))
  have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h7
  omega

theorem first_unit {z : O} (hz : IsPrimitiveRoot z 497) : IsUnit (1 - z) := by
  apply isUnit_iff_dvd_one.mpr
  have root := (isRoot_cyclotomic_iff_charZero (by decide : 0 < 497)).mpr hz
  simpa only [eval_one_cyclotomic_not_prime_pow conductor, root.eq_zero, sub_zero]
    using sub_dvd_eval_sub (1 : O) z (cyclotomic 497 O)

theorem correction_seven {z : O} (hz : IsPrimitiveRoot z 497) :
    IsUnit (1 + z^71 + z^142) := by
  let ξ := z^71
  have ne : ξ ≠ 1 := mt (hz.pow_eq_one_iff_dvd 71).mp (by decide)
  have eq : ξ^7 = 1 := by rw [show ξ = z^71 from rfl, ← pow_mul]; exact hz.pow_eq_one
  have sq : z^142 = ξ^2 := by rw [show ξ = z^71 from rfl, ← pow_mul]
  rw [sq]
  refine isUnit_iff_dvd_one.mpr ⟨-(ξ + ξ^4), ?_⟩
  change 1 = (1 + ξ + ξ^2) * _
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne.symm)
  linear_combination -eq

/-- The corrected unit at any primitive exponent. -/
def factor (a : Conductor) (ha : a.val.Coprime 497) : U :=
  let h := primitive.pow_of_coprime a.val ha
  ((first_unit h).mul (correction_seven h)).unit

theorem factor_val (a : Conductor) (ha : a.val.Coprime 497) :
    (factor a ha : O) = (1-gen^a.val) * (1+(gen^a.val)^71+(gen^a.val)^142) := rfl

def place (i : H) : Conductor := 262^i.val

theorem exponents : ∀ i : H, (place i).val.Coprime 497 ∧ (-place i).val.Coprime 497 := by
  decide +kernel

theorem place_add (i j : H) : place (i+j) = place i * place j := by
  have order : (262 : Conductor)^210 = 1 := by decide
  rw [place, ZMod.val_add, ← pow_eq_pow_mod _ order, pow_add]
  rfl

def realFactor (i : H) : U :=
  factor (place i) (exponents i).1 * factor (-place i) (exponents i).2

theorem root_order : IsPrimitiveRoot (9 : P) 497 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 497) (by decide +kernel) ?_
  intro k hk hlt
  have checked : ∀ i : Fin 497, 0 < i.val → (9 : P)^i.val ≠ 1 := by decide +kernel
  exact checked ⟨k, hlt⟩ hk

set_option backward.isDefEq.respectTransparency false in
def specialize (a : Conductor) (ha : a.val.Coprime 497) : O →ₐ[ℤ] P :=
  generator_primitive.integralPowerBasis.lift ((9 : P)^a.val) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly.algebraMap_eq
      (show Function.Injective (algebraMap O E) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ generator) = 0
    rw [← show cyclotomic 497 ℤ = minpoly ℤ generator from cyclotomic_eq_minpoly
      generator_primitive (by decide), aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (root_order.pow_of_coprime a.val ha).isRoot_cyclotomic (by decide))

theorem specialize_gen (a : Conductor) (ha : a.val.Coprime 497) :
    specialize a ha gen = (9 : P)^a.val := by
  change specialize a ha generator_primitive.toInteger = _
  rw [← generator_primitive.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

def reduceUnit (a : Conductor) (ha : a.val.Coprime 497) : U →* Pˣ :=
  Units.map (specialize a ha).toRingHom.toMonoidHom

private theorem specialize_factor (a b : Conductor) (ha : a.val.Coprime 497)
    (hb : b.val.Coprime 497) :
    (reduceUnit a ha (factor b hb) : P) =
      (1 - 9^(a*b).val) * (1 + (9^(a*b).val)^71 + (9^(a*b).val)^142) := by
  change specialize a ha (factor b hb : O) = _
  simp only [factor_val, map_mul, map_add, map_sub, map_one, map_pow, specialize_gen,
    ← pow_mul (9 : P) a.val b.val, ZMod.val_mul]
  rw [← pow_eq_pow_mod _ root_order.pow_eq_one]

def realUnit (a : Conductor) : P :=
  (1 - 9^a.val) * (1 + (9^a.val)^71 + (9^a.val)^142) *
  ((1 - 9^(-a).val) * (1 + (9^(-a).val)^71 + (9^(-a).val)^142))

theorem specialize_real (a : Conductor) (ha : a.val.Coprime 497) (h : H) :
    (reduceUnit a ha (realFactor h) : P) = realUnit (a * place h) := by
  simp only [realFactor, map_mul, Units.val_mul, specialize_factor, mul_neg, realUnit]

private theorem inverse_value (a : Conductor) : (9 : P)^(-a).val = (9^a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, pow_eq_pow_mod _ root_order.pow_eq_one, ← ZMod.val_add, neg_add_cancel,
    ZMod.val_zero, pow_zero]

def realWord (x : H → F) : U := ∏ h : H, (realFactor h)^(x h).val

/-- The order-497 generator supplies the torsion direction. -/
def torsionGen : U := (primitive.isUnit (by decide)).unit

private def opposite : U →* Pˣ :=
  reduceUnit 1 (by decide) / reduceUnit (-1) (by decide)

private theorem opposite_real (h : H) : opposite (realFactor h) = 1 := by
  apply div_eq_one.mpr
  apply Units.ext
  rw [specialize_real, specialize_real, one_mul, neg_one_mul, realUnit, realUnit, neg_neg]
  exact mul_comm _ _

private theorem opposite_torsion :
    (opposite torsionGen : P) = (9 : P) / 9^496 := by
  change ((reduceUnit 1 _ torsionGen / reduceUnit (-1) _ torsionGen : Pˣ) : P) = _
  rw [Units.val_div_eq_div_val]
  change specialize 1 _ (torsionGen : O) / specialize (-1) _ (torsionGen : O) = _
  simp only [torsionGen, IsUnit.unit_spec, specialize_gen]
  rfl

theorem torsion_detected {t : F} {x : H → F} {w : U}
    (hw : torsionGen ^ t.val * realWord x = w^71) : t = 0 := by
  have realTrivial : opposite (realWord x) = 1 := by
    simp only [realWord, map_prod, map_pow, opposite_real, one_pow, Finset.prod_const_one]
  have hu := congrArg opposite hw
  simp only [map_mul, map_pow, realTrivial, mul_one] at hu
  have eq := congrArg (fun v : Pˣ => (v : P)^336) hu
  change ((opposite torsionGen : P)^t.val)^336 = ((opposite w : P)^71)^336 at eq
  rw [opposite_torsion, ← pow_mul (opposite w : P),
    ZMod.pow_card_sub_one_eq_one (opposite w).ne_zero] at eq
  have test : ∀ a : F, (((9 : P) / 9^496)^a.val)^336 = 1 → a = 0 := by decide +kernel
  exact test t eq

open Variable497OrbitMatrix (residue log71 log_pow log_prod constant_of_kernel)

/-- The split-prime matrix comes from actual maps of the full integer ring. -/
theorem specialize_residue (i j : H) :
    (reduceUnit (place j) (exponents j).1 (realFactor i) : P) = residue (i+j) := by
  rw [specialize_real, mul_comm, ← place_add, realUnit, inverse_value]
  unfold residue Variable497OrbitMatrix.exponent place
  rfl

/-- A relation modulo 71st powers has constant coefficients. -/
theorem relation {x : H → F} {w : U} (hw : realWord x = w^71) : ∀ i, x i = x 0 := by
  apply constant_of_kernel
  intro j
  let f := reduceUnit (place j) (exponents j).1
  have eq := congrArg (fun u : U => (f u : P)) hw
  simp only [realWord, map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val] at eq
  have h := congrArg log71 eq
  rw [log_prod _ (fun i => pow_ne_zero _ (f (realFactor i)).ne_zero),
    log_pow (f w).ne_zero] at h
  have term (i : H) :
      log71 ((f (realFactor i) : P) ^ (x i).val) = x i * log71 (residue (i+j)) := by
    rw [log_pow (f (realFactor i)).ne_zero, ZMod.natCast_zmod_val]
    exact congrArg (fun z => x i * log71 z) (specialize_residue i j)
  simp only [term, show (↑(71 : ℕ) : ZMod 71) = 0 by decide, zero_mul] at h
  exact h

theorem independent_units {x : H → F} (omitted : H) (absent : x omitted = 0)
    (rootPower : ∃ w : U, realWord x = w^71) : x = 0 := by
  obtain ⟨_, hw⟩ := rootPower
  funext i
  exact (relation hw i).trans ((relation hw omitted).symm.trans absent)

/-- A 71st root of an integral unit in the field is an integral unit. -/
theorem lift_seventy_first {u : U} {y : E} (hy : y^71 = ((u : O) : E)) :
    ∃ w : U, u = w^71 := by
  have hi : IsIntegral ℤ y := IsIntegral.of_pow (by decide : 0 < 71) (hy ▸ (u : O).property)
  let v : O := ⟨y, hi⟩
  have hv : v^71 = (u : O) := Subtype.ext hy
  have unit : IsUnit v := (isUnit_pow_iff (by decide : 71 ≠ 0)).mp (hv ▸ u.isUnit)
  exact ⟨unit.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hv])⟩

theorem independent_field {x : H → F} (omitted : H) (absent : x omitted = 0)
    (rootPower : ∃ y : E, y^71 = ((realWord x : O) : E)) : x = 0 := by
  obtain ⟨y, hy⟩ := rootPower
  exact independent_units omitted absent (lift_seventy_first hy)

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

def unitPowers := (powMonoidHom 71 : U →* U).range
abbrev Q := U ⧸ unitPowers
abbrev cls := QuotientGroup.mk' unitPowers

private theorem killed (u : U) : (cls u)^71 = 1 := by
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
  change w^71 = basisWord x at hw
  rw [split_word] at hw
  have zero := torsion_detected hw.symm
  have real : masked x = 0 := independent_units 0 (by simp [masked])
    ⟨w, by simpa [zero] using hw.symm⟩
  funext h
  by_cases e : h = 0
  · simpa [e] using zero
  · simpa [masked, e] using congrFun real h

theorem field_degree : Module.finrank ℚ E = 420 :=
  (IsCyclotomicExtension.Rat.finrank 497 E).trans (by decide +kernel)

theorem unit_rank : NumberField.Units.rank E = 209 := by
  have real := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 497)
  have sig := InfinitePlace.card_add_two_mul_card_eq_rank E
  rw [real, field_degree] at sig
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, real]
  omega

private theorem reduce_power {A : Type*} [CommGroup A] (v : A) (hv : v^71 = 1) (k : ℤ) :
    v^k = v^((k : F).val) := by
  have hk : v^(71 : ℤ) = 1 := by exact_mod_cast hv
  calc
    _ = v^(k%71 + 71*(k/71)) := congrArg (v^·) (Int.emod_add_mul_ediv k 71).symm
    _ = v^(k%71) := by rw [zpow_add, zpow_mul v 71 (k/71), hk, one_zpow, mul_one]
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

/-- The order-497 generator and
209 real circular units give all integral unit classes modulo 71st powers. -/
theorem representatives (u : U) : ∃ (x : H → F) (w : U), u = basisWord x * w^71 := by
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
  change w^71 = u / basisWord x at hw
  exact ⟨x, w, (div_eq_iff_eq_mul.mp hw.symm).trans (mul_comm ..)⟩

/-- All primitive full-conductor factors and the torsion units. -/
def orbitUnits : Subgroup U :=
  Subgroup.closure (Set.range fun a : {a : ZMod 497 // a.val.Coprime 497} => factor a a.property) ⊔
    NumberField.Units.torsion E

private theorem factor_mem (a : ZMod 497) (ha : a.val.Coprime 497) : factor a ha ∈ orbitUnits :=
  (le_sup_left : _ ≤ orbitUnits) (Subgroup.subset_closure ⟨⟨a,ha⟩, rfl⟩)

private theorem basis_mem (h : H) : basisUnit h ∈ orbitUnits := by
  rw [basisUnit]
  split
  · apply (le_sup_right : NumberField.Units.torsion E ≤ orbitUnits)
    apply (CommGroup.mem_torsion _).mpr
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨497, by decide, Units.ext ?_⟩
    simp only [torsionGen, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one]
    exact primitive.pow_eq_one
  · exact orbitUnits.mul_mem (factor_mem _ _) (factor_mem _ _)

/-- In a finitely generated abelian group on which 71st powers are
surjective, the group order is finite and prime to 71. -/
private theorem card_prime_to_seventy_one (G : Type*) [CommGroup G] [Group.FG G]
    (surj : Function.Surjective fun g : G => g^71) : ¬71 ∣ Nat.card G := by
  let A := Additive G
  let : Module ℤ A := AddCommGroup.toIntModule A
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let I := Ideal.span ({(71:ℤ)} : Set ℤ)
  have top : (⊤ : Submodule ℤ A) ≤ I • (⊤ : Submodule ℤ A) := by
    intro x _
    obtain ⟨y,hy⟩ := surj x.toMul
    have eq : (71:ℤ) • (Additive.ofMul y : A) = x := by
      change Additive.ofMul (y^(71:ℤ)) = x
      simpa using congrArg Additive.ofMul hy
    rw [←eq]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  obtain ⟨r,hr,ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (⊤ : Submodule ℤ A) Module.Finite.fg_top top
  have nr : r ≠ 0 := by
    have h : (71:ℤ) ∣ r-1 := Ideal.mem_span_singleton.mp hr
    omega
  let : Finite A := Module.finite_of_fg_torsion A fun {x} =>
    ⟨⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr nr⟩,ann x Submodule.mem_top⟩
  let : Finite G := Finite.of_equiv A Additive.toMul
  let : Fact (Nat.Prime 71) := ⟨by decide⟩
  intro hd
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 71 hd
  have inj := Finite.injective_iff_surjective.mpr surj
  have g1 := inj (show g^71 = (1:G)^71 by rw [←hg,pow_orderOf_eq_one,one_pow])
  simp [g1] at hg

theorem index_prime_to_seventy_one : ¬ 71 ∣ orbitUnits.index := by
  rw [Subgroup.index_eq_card]
  apply card_prime_to_seventy_one
  intro q
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective orbitUnits q
  obtain ⟨e,w,hu⟩ := representatives u
  have mem : basisWord e ∈ orbitUnits := orbitUnits.prod_mem fun i _ => orbitUnits.pow_mem (basis_mem i) _
  use QuotientGroup.mk' orbitUnits w
  have trivial : QuotientGroup.mk' orbitUnits (basisWord e) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
  rw [hu, map_mul, map_pow, trivial]
  exact (_root_.one_mul ((QuotientGroup.mk' orbitUnits w)^71)).symm

theorem orbit_finite_index : orbitUnits.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr (fun h => index_prime_to_seventy_one (h ▸ dvd_zero _))

#print axioms specialize_residue
#print axioms independent_field
#print axioms representatives
#print axioms index_prime_to_seventy_one

end
end Proofs.Beal.Variable497OrbitUnits
