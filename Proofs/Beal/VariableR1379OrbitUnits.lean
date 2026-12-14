module

public import Proofs.Beal.VariableR1379OrbitMatrix

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-! # The corrected orbit of cyclotomic units at conductor 1379

Two geometric factors correct the even character directions at conductors 7 and 197.
We specialize the integral units at a prime above 44129 and test their
197th-power classes using its conjugates.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379OrbitUnits

open NumberField Polynomial
noncomputable section
set_option maxRecDepth 24000
set_option exponentiation.threshold 2000
set_option maxHeartbeats 3600000

abbrev E := CyclotomicField 1379 ℚ
abbrev O := 𝓞 E
abbrev U := Oˣ
abbrev P := ZMod 44129
abbrev H := ZMod 588
abbrev F := ZMod 197
abbrev Conductor := ZMod 1379

private instance : Fact (Nat.Prime 44129) := ⟨by norm_num⟩
local instance : IsCyclotomicExtension {1379} ℚ E := CyclotomicField.isCyclotomicExtension 1379 ℚ

abbrev generator := IsCyclotomicExtension.zeta 1379 ℚ E

theorem generator_primitive : IsPrimitiveRoot generator 1379 :=
  IsCyclotomicExtension.zeta_spec 1379 ℚ E

def gen : O := generator_primitive.toInteger

theorem primitive : IsPrimitiveRoot gen 1379 :=
  (show IsPrimitiveRoot (algebraMap O E gen) 1379 from generator_primitive).of_map_of_injective
    (RingOfIntegers.coe_injective (K := E))

private theorem conductor {p : ℕ} (hp : p.Prime) (k : ℕ) : p^k ≠ 1379 := by
  intro eq
  have h7 : 7 ∣ p := (by decide : Nat.Prime 7).dvd_of_dvd_pow
    (eq ▸ (by decide : 7 ∣ 1379))
  have h197 : 197 ∣ p := (by decide : Nat.Prime 197).dvd_of_dvd_pow
    (eq ▸ (by decide : 197 ∣ 1379))
  have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h7
  omega

theorem first_unit {z : O} (hz : IsPrimitiveRoot z 1379) : IsUnit (1 - z) := by
  apply isUnit_iff_dvd_one.mpr
  have root := (isRoot_cyclotomic_iff_charZero (by decide : 0 < 1379)).mpr hz
  simpa only [eval_one_cyclotomic_not_prime_pow conductor, root.eq_zero, sub_zero]
    using sub_dvd_eval_sub (1 : O) z (cyclotomic 1379 O)

theorem correction_197 {z : O} (hz : IsPrimitiveRoot z 1379) :
    IsUnit (1 + z^7) := by
  let ξ := z^7
  have ne : ξ ≠ 1 := mt (hz.pow_eq_one_iff_dvd 7).mp (by decide)
  have eq : ξ^197 = 1 := by rw [show ξ = z^7 from rfl,←pow_mul]; exact hz.pow_eq_one
  have sq : (ξ^2)^99 = ξ := by
    rw [←pow_mul,show 2*99=197+1 by decide,pow_succ,eq,one_mul]
  refine isUnit_iff_dvd_one.mpr ⟨∑ i ∈ Finset.range 99, (ξ^2)^i, ?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  change (ξ-1)*1 = (ξ-1)*((1+ξ)*_)
  rw [mul_one,←mul_assoc,show (ξ-1)*(1+ξ) = ξ^2-1 by ring,mul_geom_sum,sq]

theorem correction_seven {z : O} (hz : IsPrimitiveRoot z 1379) :
    IsUnit (1 + z^197 + z^394) := by
  let ξ := z^197
  have ne : ξ ≠ 1 := mt (hz.pow_eq_one_iff_dvd 197).mp (by decide)
  have eq : ξ^7 = 1 := by rw [show ξ = z^197 from rfl, ← pow_mul]; exact hz.pow_eq_one
  have sq : z^394 = ξ^2 := by rw [show ξ = z^197 from rfl, ← pow_mul]
  rw [sq]
  refine isUnit_iff_dvd_one.mpr ⟨-(ξ + ξ^4), ?_⟩
  change 1 = (1 + ξ + ξ^2) * _
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne.symm)
  linear_combination -eq

/-- The corrected unit at any primitive exponent. -/
def factor (a : Conductor) (ha : a.val.Coprime 1379) : U :=
  let h := primitive.pow_of_coprime a.val ha
  (((first_unit h).mul (correction_197 h)).mul (correction_seven h)).unit

theorem factor_val (a : Conductor) (ha : a.val.Coprime 1379) :
    (factor a ha : O) = (1-gen^a.val) * (1+(gen^a.val)^7) * (1+(gen^a.val)^197+(gen^a.val)^394) := rfl

def place (i : H) : Conductor := 199^i.val

theorem exponents : ∀ i : H, (place i).val.Coprime 1379 ∧ (-place i).val.Coprime 1379 := by
  decide +kernel

theorem place_add (i j : H) : place (i+j) = place i * place j := by
  have order : (199 : Conductor)^588 = 1 := by decide
  rw [place, ZMod.val_add, ← pow_eq_pow_mod _ order, pow_add]
  rfl

def realFactor (i : H) : U :=
  factor (place i) (exponents i).1 * factor (-place i) (exponents i).2

theorem root_order : IsPrimitiveRoot (38 : P) 1379 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 1379) (by decide +kernel) ?_
  intro k hk hlt
  have checked : ∀ i : Fin 1379, 0 < i.val → (38 : P)^i.val ≠ 1 := by decide +kernel
  exact checked ⟨k, hlt⟩ hk

set_option backward.isDefEq.respectTransparency false in
def specialize (a : Conductor) (ha : a.val.Coprime 1379) : O →ₐ[ℤ] P :=
  generator_primitive.integralPowerBasis.lift ((38 : P)^a.val) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly.algebraMap_eq
      (show Function.Injective (algebraMap O E) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ generator) = 0
    rw [← show cyclotomic 1379 ℤ = minpoly ℤ generator from cyclotomic_eq_minpoly
      generator_primitive (by decide), aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (root_order.pow_of_coprime a.val ha).isRoot_cyclotomic (by decide))

theorem specialize_gen (a : Conductor) (ha : a.val.Coprime 1379) :
    specialize a ha gen = (38 : P)^a.val := by
  change specialize a ha generator_primitive.toInteger = _
  rw [← generator_primitive.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

def reduceUnit (a : Conductor) (ha : a.val.Coprime 1379) : U →* Pˣ :=
  Units.map (specialize a ha).toRingHom.toMonoidHom

private theorem specialize_factor (a b : Conductor) (ha : a.val.Coprime 1379)
    (hb : b.val.Coprime 1379) :
    (reduceUnit a ha (factor b hb) : P) =
      (1 - 38^(a*b).val) * (1 + (38^(a*b).val)^7) * (1 + (38^(a*b).val)^197 + (38^(a*b).val)^394) := by
  change specialize a ha (factor b hb : O) = _
  simp only [factor_val, map_mul, map_add, map_sub, map_one, map_pow, specialize_gen,
    ← pow_mul (38 : P) a.val b.val, ZMod.val_mul]
  rw [← pow_eq_pow_mod _ root_order.pow_eq_one]

def realUnit (a : Conductor) : P :=
  (1 - 38^a.val) * (1 + (38^a.val)^7) * (1 + (38^a.val)^197 + (38^a.val)^394) *
  ((1 - 38^(-a).val) * (1 + (38^(-a).val)^7) * (1 + (38^(-a).val)^197 + (38^(-a).val)^394))

theorem specialize_real (a : Conductor) (ha : a.val.Coprime 1379) (h : H) :
    (reduceUnit a ha (realFactor h) : P) = realUnit (a * place h) := by
  simp only [realFactor, map_mul, Units.val_mul, specialize_factor, mul_neg, realUnit]

private theorem inverse_value (a : Conductor) : (38 : P)^(-a).val = (38^a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, pow_eq_pow_mod _ root_order.pow_eq_one, ← ZMod.val_add, neg_add_cancel,
    ZMod.val_zero, pow_zero]

def realWord (x : H → F) : U := ∏ h : H, (realFactor h)^(x h).val

/-- The order-1379 generator supplies the torsion direction. -/
def torsionGen : U := (primitive.isUnit (by decide)).unit

private def opposite : U →* Pˣ :=
  reduceUnit 1 (by decide) / reduceUnit (-1) (by decide)

private theorem opposite_real (h : H) : opposite (realFactor h) = 1 := by
  apply div_eq_one.mpr
  apply Units.ext
  rw [specialize_real, specialize_real, one_mul, neg_one_mul, realUnit, realUnit, neg_neg]
  exact mul_comm _ _

private theorem opposite_torsion :
    (opposite torsionGen : P) = (38 : P) / 38^1378 := by
  change ((reduceUnit 1 _ torsionGen / reduceUnit (-1) _ torsionGen : Pˣ) : P) = _
  rw [Units.val_div_eq_div_val]
  change specialize 1 _ (torsionGen : O) / specialize (-1) _ (torsionGen : O) = _
  simp only [torsionGen, IsUnit.unit_spec, specialize_gen]
  rfl

theorem torsion_detected {t : F} {x : H → F} {w : U}
    (hw : torsionGen ^ t.val * realWord x = w^197) : t = 0 := by
  have realTrivial : opposite (realWord x) = 1 := by
    simp only [realWord, map_prod, map_pow, opposite_real, one_pow, Finset.prod_const_one]
  have hu := congrArg opposite hw
  simp only [map_mul, map_pow, realTrivial, mul_one] at hu
  have eq := congrArg (fun v : Pˣ => (v : P)^224) hu
  change ((opposite torsionGen : P)^t.val)^224 = ((opposite w : P)^197)^224 at eq
  rw [opposite_torsion, ← pow_mul (opposite w : P),
    ZMod.pow_card_sub_one_eq_one (opposite w).ne_zero] at eq
  have test : ∀ a : F, (((38 : P) / 38^1378)^a.val)^224 = 1 → a = 0 := by decide +kernel
  exact test t eq

open VariableR1379OrbitMatrix (residue log197 log_pow log_prod constant_of_kernel)

/-- The split-prime matrix comes from actual maps of the full integer ring. -/
theorem specialize_residue (i j : H) :
    (reduceUnit (place j) (exponents j).1 (realFactor i) : P) = residue (i+j) := by
  rw [specialize_real, mul_comm, ← place_add, realUnit, inverse_value]
  unfold residue VariableR1379OrbitMatrix.exponent place
  rfl

/-- A relation modulo 197th powers has constant coefficients. -/
theorem relation {x : H → F} {w : U} (hw : realWord x = w^197) : ∀ i, x i = x 0 := by
  apply constant_of_kernel
  intro j
  let f := reduceUnit (place j) (exponents j).1
  have eq := congrArg (fun u : U => (f u : P)) hw
  simp only [realWord, map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val] at eq
  have h := congrArg log197 eq
  rw [log_prod _ (fun i => pow_ne_zero _ (f (realFactor i)).ne_zero),
    log_pow (f w).ne_zero] at h
  have term (i : H) :
      log197 ((f (realFactor i) : P) ^ (x i).val) = x i * log197 (residue (i+j)) := by
    rw [log_pow (f (realFactor i)).ne_zero, ZMod.natCast_zmod_val]
    exact congrArg (fun z => x i * log197 z) (specialize_residue i j)
  simp only [term, show (↑(197 : ℕ) : ZMod 197) = 0 by decide, zero_mul] at h
  exact h

theorem independent_units {x : H → F} (omitted : H) (absent : x omitted = 0)
    (rootPower : ∃ w : U, realWord x = w^197) : x = 0 := by
  obtain ⟨_, hw⟩ := rootPower
  funext i
  exact (relation hw i).trans ((relation hw omitted).symm.trans absent)

/-- A 197th root of an integral unit in the field is an integral unit. -/
theorem lift_197th {u : U} {y : E} (hy : y^197 = ((u : O) : E)) :
    ∃ w : U, u = w^197 := by
  have hi : IsIntegral ℤ y := IsIntegral.of_pow (by decide : 0 < 197) (hy ▸ (u : O).property)
  let v : O := ⟨y, hi⟩
  have hv : v^197 = (u : O) := Subtype.ext hy
  have unit : IsUnit v := (isUnit_pow_iff (by decide : 197 ≠ 0)).mp (hv ▸ u.isUnit)
  exact ⟨unit.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hv])⟩

theorem independent_field {x : H → F} (omitted : H) (absent : x omitted = 0)
    (rootPower : ∃ y : E, y^197 = ((realWord x : O) : E)) : x = 0 := by
  obtain ⟨y, hy⟩ := rootPower
  exact independent_units omitted absent (lift_197th hy)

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

def unitPowers := (powMonoidHom 197 : U →* U).range
abbrev Q := U ⧸ unitPowers
abbrev cls := QuotientGroup.mk' unitPowers

private theorem killed (u : U) : (cls u)^197 = 1 := by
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
  change w^197 = basisWord x at hw
  rw [split_word] at hw
  have zero := torsion_detected hw.symm
  have real : masked x = 0 := independent_units 0 (by simp [masked])
    ⟨w, by simpa [zero] using hw.symm⟩
  funext h
  by_cases e : h = 0
  · simpa [e] using zero
  · simpa [masked, e] using congrFun real h

theorem field_degree : Module.finrank ℚ E = 1176 :=
  (IsCyclotomicExtension.Rat.finrank 1379 E).trans (by decide +kernel)

theorem unit_rank : NumberField.Units.rank E = 587 := by
  have real := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 1379)
  have sig := InfinitePlace.card_add_two_mul_card_eq_rank E
  rw [real, field_degree] at sig
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, real]
  omega

private theorem reduce_power {A : Type*} [CommGroup A] (v : A) (hv : v^197 = 1) (k : ℤ) :
    v^k = v^((k : F).val) := by
  have hk : v^(197 : ℤ) = 1 := by exact_mod_cast hv
  calc
    _ = v^(k%197 + 197*(k/197)) := congrArg (v^·) (Int.emod_add_mul_ediv k 197).symm
    _ = v^(k%197) := by rw [zpow_add, zpow_mul v 197 (k/197), hk, one_zpow, mul_one]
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

/-- The order-1379 generator and
587 real circular units give all integral unit classes modulo 197th powers. -/
theorem representatives (u : U) : ∃ (x : H → F) (w : U), u = basisWord x * w^197 := by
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
  change w^197 = u / basisWord x at hw
  exact ⟨x, w, (div_eq_iff_eq_mul.mp hw.symm).trans (mul_comm ..)⟩

/-- All primitive full-conductor factors and the torsion units. -/
def orbitUnits : Subgroup U :=
  Subgroup.closure (Set.range fun a : {a : ZMod 1379 // a.val.Coprime 1379} => factor a a.property) ⊔
    NumberField.Units.torsion E

private theorem factor_mem (a : ZMod 1379) (ha : a.val.Coprime 1379) : factor a ha ∈ orbitUnits :=
  (le_sup_left : _ ≤ orbitUnits) (Subgroup.subset_closure ⟨⟨a,ha⟩, rfl⟩)

private theorem basis_mem (h : H) : basisUnit h ∈ orbitUnits := by
  rw [basisUnit]
  split
  · apply (le_sup_right : NumberField.Units.torsion E ≤ orbitUnits)
    apply (CommGroup.mem_torsion _).mpr
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨1379, by decide, Units.ext ?_⟩
    simp only [torsionGen, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one]
    exact primitive.pow_eq_one
  · exact orbitUnits.mul_mem (factor_mem _ _) (factor_mem _ _)

/-- In a finitely generated abelian group on which 197th powers are
surjective, the group order is finite and prime to 197. -/
private theorem card_prime_to_197 (G : Type*) [CommGroup G] [Group.FG G]
    (surj : Function.Surjective fun g : G => g^197) : ¬197 ∣ Nat.card G := by
  let A := Additive G
  let : Module ℤ A := AddCommGroup.toIntModule A
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let I := Ideal.span ({(197:ℤ)} : Set ℤ)
  have top : (⊤ : Submodule ℤ A) ≤ I • (⊤ : Submodule ℤ A) := by
    intro x _
    obtain ⟨y,hy⟩ := surj x.toMul
    have eq : (197:ℤ) • (Additive.ofMul y : A) = x := by
      change Additive.ofMul (y^(197:ℤ)) = x
      simpa using congrArg Additive.ofMul hy
    rw [←eq]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  obtain ⟨r,hr,ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (⊤ : Submodule ℤ A) Module.Finite.fg_top top
  have nr : r ≠ 0 := by
    have h : (197:ℤ) ∣ r-1 := Ideal.mem_span_singleton.mp hr
    omega
  let : Finite A := Module.finite_of_fg_torsion A fun {x} =>
    ⟨⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr nr⟩,ann x Submodule.mem_top⟩
  let : Finite G := Finite.of_equiv A Additive.toMul
  let : Fact (Nat.Prime 197) := ⟨by decide⟩
  intro hd
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 197 hd
  have inj := Finite.injective_iff_surjective.mpr surj
  have g1 := inj (show g^197 = (1:G)^197 by rw [←hg,pow_orderOf_eq_one,one_pow])
  simp [g1] at hg

theorem index_prime_to_197 : ¬ 197 ∣ orbitUnits.index := by
  rw [Subgroup.index_eq_card]
  apply card_prime_to_197
  intro q
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective orbitUnits q
  obtain ⟨e,w,hu⟩ := representatives u
  have mem : basisWord e ∈ orbitUnits := orbitUnits.prod_mem fun i _ => orbitUnits.pow_mem (basis_mem i) _
  use QuotientGroup.mk' orbitUnits w
  have trivial : QuotientGroup.mk' orbitUnits (basisWord e) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
  rw [hu, map_mul, map_pow, trivial]
  exact (_root_.one_mul ((QuotientGroup.mk' orbitUnits w)^197)).symm

theorem orbit_finite_index : orbitUnits.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr (fun h => index_prime_to_197 (h ▸ dvd_zero _))

#print axioms specialize_residue
#print axioms independent_field
#print axioms representatives
#print axioms index_prime_to_197

end
end Proofs.Beal.VariableR1379OrbitUnits
