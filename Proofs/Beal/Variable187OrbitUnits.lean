module

public import Proofs.Beal.Variable187OrbitMatrix

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-! # The orbit of cyclotomic units at conductor 187

The ordinary factors 1 − wᵃ have full rank here. The split prime 1871
certifies independence modulo eleventh powers.
-/

@[expose] public section
namespace Proofs.Beal.Variable187OrbitUnits

open NumberField Polynomial
noncomputable section
set_option maxRecDepth 4000

abbrev E := CyclotomicField 187 ℚ
abbrev O := 𝓞 E
abbrev U := Oˣ
abbrev P := ZMod 1871
abbrev H := ZMod 80
abbrev F := ZMod 11
abbrev Conductor := ZMod 187

private instance : Fact (Nat.Prime 1871) := ⟨by norm_num⟩
local instance : IsCyclotomicExtension {187} ℚ E := CyclotomicField.isCyclotomicExtension 187 ℚ

abbrev generator := IsCyclotomicExtension.zeta 187 ℚ E

theorem generator_primitive : IsPrimitiveRoot generator 187 :=
  IsCyclotomicExtension.zeta_spec 187 ℚ E

def gen : O := generator_primitive.toInteger

theorem primitive : IsPrimitiveRoot gen 187 :=
  (show IsPrimitiveRoot (algebraMap O E gen) 187 from generator_primitive).of_map_of_injective
    (RingOfIntegers.coe_injective (K := E))

private theorem conductor {p : ℕ} (hp : p.Prime) (k : ℕ) : p^k ≠ 187 := by
  intro eq
  have h11 : 11 ∣ p := (by decide : Nat.Prime 11).dvd_of_dvd_pow
    (eq ▸ (by decide : 11 ∣ 187))
  have h17 : 17 ∣ p := (by decide : Nat.Prime 17).dvd_of_dvd_pow
    (eq ▸ (by decide : 17 ∣ 187))
  have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h11
  omega

theorem first_unit {z : O} (hz : IsPrimitiveRoot z 187) : IsUnit (1 - z) := by
  apply isUnit_iff_dvd_one.mpr
  have root := (isRoot_cyclotomic_iff_charZero (by decide : 0 < 187)).mpr hz
  simpa only [eval_one_cyclotomic_not_prime_pow conductor, root.eq_zero, sub_zero]
    using sub_dvd_eval_sub (1 : O) z (cyclotomic 187 O)

/-- The circular unit. -/
def factor (a : Conductor) (ha : a.val.Coprime 187) : U :=
  let h := primitive.pow_of_coprime a.val ha
  (first_unit h).unit

theorem factor_val (a : Conductor) (ha : a.val.Coprime 187) :
    (factor a ha : O) = (1-gen^a.val) := rfl

def place (i : H) : Conductor := 3^i.val

theorem exponents : ∀ i : H, (place i).val.Coprime 187 ∧ (-place i).val.Coprime 187 := by
  decide +kernel

theorem place_add (i j : H) : place (i+j) = place i * place j := by
  have order : (3 : Conductor)^80 = 1 := by decide
  rw [place, ZMod.val_add, ← pow_eq_pow_mod _ order, pow_add]
  rfl

def realFactor (i : H) : U :=
  factor (place i) (exponents i).1 * factor (-place i) (exponents i).2

theorem root_order : IsPrimitiveRoot (1024 : P) 187 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 187) (by decide +kernel) ?_
  intro k hk hlt
  have checked : ∀ i : Fin 187, 0 < i.val → (1024 : P)^i.val ≠ 1 := by decide +kernel
  exact checked ⟨k, hlt⟩ hk

set_option backward.isDefEq.respectTransparency false in
def specialize (a : Conductor) (ha : a.val.Coprime 187) : O →ₐ[ℤ] P :=
  generator_primitive.integralPowerBasis.lift ((1024 : P)^a.val) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly.algebraMap_eq
      (show Function.Injective (algebraMap O E) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ generator) = 0
    rw [← show cyclotomic 187 ℤ = minpoly ℤ generator from cyclotomic_eq_minpoly
      generator_primitive (by decide), aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (root_order.pow_of_coprime a.val ha).isRoot_cyclotomic (by decide))

theorem specialize_gen (a : Conductor) (ha : a.val.Coprime 187) :
    specialize a ha gen = (1024 : P)^a.val := by
  change specialize a ha generator_primitive.toInteger = _
  rw [← generator_primitive.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

def reduceUnit (a : Conductor) (ha : a.val.Coprime 187) : U →* Pˣ :=
  Units.map (specialize a ha).toRingHom.toMonoidHom

private theorem specialize_factor (a b : Conductor) (ha : a.val.Coprime 187)
    (hb : b.val.Coprime 187) :
    (reduceUnit a ha (factor b hb) : P) =
      (1 - 1024^(a*b).val) := by
  change specialize a ha (factor b hb : O) = _
  simp only [factor_val, map_sub, map_one, map_pow, specialize_gen,
    ← pow_mul (1024 : P) a.val b.val, ZMod.val_mul]
  rw [← pow_eq_pow_mod _ root_order.pow_eq_one]

def realUnit (a : Conductor) : P :=
  (1 - 1024^a.val) * (1 - 1024^(-a).val)

theorem specialize_real (a : Conductor) (ha : a.val.Coprime 187) (h : H) :
    (reduceUnit a ha (realFactor h) : P) = realUnit (a * place h) := by
  simp only [realFactor, map_mul, Units.val_mul, specialize_factor, mul_neg, realUnit]

private theorem inverse_value (a : Conductor) : (1024 : P)^(-a).val = (1024^a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, pow_eq_pow_mod _ root_order.pow_eq_one, ← ZMod.val_add, neg_add_cancel,
    ZMod.val_zero, pow_zero]

def realWord (x : H → F) : U := ∏ h : H, (realFactor h)^(x h).val

/-- The order-187 generator supplies the torsion direction. -/
def torsionGen : U := (primitive.isUnit (by decide)).unit

private def opposite : U →* Pˣ :=
  reduceUnit 1 (by decide) / reduceUnit (-1) (by decide)

private theorem opposite_real (h : H) : opposite (realFactor h) = 1 := by
  apply div_eq_one.mpr
  apply Units.ext
  rw [specialize_real, specialize_real, one_mul, neg_one_mul, realUnit, realUnit, neg_neg]
  exact mul_comm _ _

private theorem opposite_torsion :
    (opposite torsionGen : P) = (1024 : P) / 1024^186 := by
  change ((reduceUnit 1 _ torsionGen / reduceUnit (-1) _ torsionGen : Pˣ) : P) = _
  rw [Units.val_div_eq_div_val]
  change specialize 1 _ (torsionGen : O) / specialize (-1) _ (torsionGen : O) = _
  simp only [torsionGen, IsUnit.unit_spec, specialize_gen]
  rfl

theorem torsion_detected {t : F} {x : H → F} {w : U}
    (hw : torsionGen ^ t.val * realWord x = w^11) : t = 0 := by
  have realTrivial : opposite (realWord x) = 1 := by
    simp only [realWord, map_prod, map_pow, opposite_real, one_pow, Finset.prod_const_one]
  have hu := congrArg opposite hw
  simp only [map_mul, map_pow, realTrivial, mul_one] at hu
  have eq := congrArg (fun v : Pˣ => (v : P)^170) hu
  change ((opposite torsionGen : P)^t.val)^170 = ((opposite w : P)^11)^170 at eq
  rw [opposite_torsion, ← pow_mul (opposite w : P),
    ZMod.pow_card_sub_one_eq_one (opposite w).ne_zero] at eq
  have test : ∀ a : F, (((1024 : P) / 1024^186)^a.val)^170 = 1 → a = 0 := by decide +kernel
  exact test t eq

open Variable187OrbitMatrix (residue log11 log_pow log_prod constant_of_kernel)

/-- The split-prime circulant comes from actual maps of the full integer ring. -/
theorem specialize_residue (i j : H) :
    (reduceUnit (place j) (exponents j).1 (realFactor i) : P) = residue (i+j) := by
  rw [specialize_real, mul_comm, ← place_add, realUnit, inverse_value]
  unfold residue Variable187OrbitMatrix.exponent place
  rfl

/-- A relation modulo eleventh powers has constant coefficients. -/
theorem relation {x : H → F} {w : U} (hw : realWord x = w^11) : ∀ i, x i = x 0 := by
  apply constant_of_kernel
  intro j
  let f := reduceUnit (place j) (exponents j).1
  have eq := congrArg (fun u : U => (f u : P)) hw
  simp only [realWord, map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val] at eq
  have h := congrArg log11 eq
  rw [log_prod _ (fun i => pow_ne_zero _ (f (realFactor i)).ne_zero),
    log_pow (f w).ne_zero] at h
  have term (i : H) :
      log11 ((f (realFactor i) : P) ^ (x i).val) = x i * log11 (residue (i+j)) := by
    rw [log_pow (f (realFactor i)).ne_zero, ZMod.natCast_zmod_val]
    exact congrArg (fun z => x i * log11 z) (specialize_residue i j)
  simp only [term, show (↑(11 : ℕ) : ZMod 11) = 0 by decide, zero_mul] at h
  exact h

theorem independent_units {x : H → F} (omitted : H) (absent : x omitted = 0)
    (eleventh : ∃ w : U, realWord x = w^11) : x = 0 := by
  obtain ⟨_, hw⟩ := eleventh
  funext i
  exact (relation hw i).trans ((relation hw omitted).symm.trans absent)

/-- A eleventh root of an integral unit in the field is an integral unit. -/
theorem lift_eleventh {u : U} {y : E} (hy : y^11 = ((u : O) : E)) :
    ∃ w : U, u = w^11 := by
  have hi : IsIntegral ℤ y := IsIntegral.of_pow (by decide : 0 < 11) (hy ▸ (u : O).property)
  let v : O := ⟨y, hi⟩
  have hv : v^11 = (u : O) := Subtype.ext hy
  have unit : IsUnit v := (isUnit_pow_iff (by decide : 11 ≠ 0)).mp (hv ▸ u.isUnit)
  exact ⟨unit.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hv])⟩

theorem independent_field {x : H → F} (omitted : H) (absent : x omitted = 0)
    (eleventh : ∃ y : E, y^11 = ((realWord x : O) : E)) : x = 0 := by
  obtain ⟨y, hy⟩ := eleventh
  exact independent_units omitted absent (lift_eleventh hy)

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

def unitPowers := (powMonoidHom 11 : U →* U).range
abbrev Q := U ⧸ unitPowers
abbrev cls := QuotientGroup.mk' unitPowers

private theorem killed (u : U) : (cls u)^11 = 1 := by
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
  change w^11 = basisWord x at hw
  rw [split_word] at hw
  have zero := torsion_detected hw.symm
  have real : masked x = 0 := independent_units 0 (by simp [masked])
    ⟨w, by simpa [zero] using hw.symm⟩
  funext h
  by_cases e : h = 0
  · simpa [e] using zero
  · simpa [masked, e] using congrFun real h

theorem field_degree : Module.finrank ℚ E = 160 :=
  (IsCyclotomicExtension.Rat.finrank 187 E).trans (by decide +kernel)

theorem unit_rank : NumberField.Units.rank E = 79 := by
  have real := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 187)
  have sig := InfinitePlace.card_add_two_mul_card_eq_rank E
  rw [real, field_degree] at sig
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, real]
  omega

private theorem reduce_power {A : Type*} [CommGroup A] (v : A) (hv : v^11 = 1) (k : ℤ) :
    v^k = v^((k : F).val) := by
  have hk : v^(11 : ℤ) = 1 := by exact_mod_cast hv
  calc
    _ = v^(k%11 + 11*(k/11)) := congrArg (v^·) (Int.emod_add_mul_ediv k 11).symm
    _ = v^(k%11) := by rw [zpow_add, zpow_mul v 11 (k/11), hk, one_zpow, mul_one]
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

/-- The order-187 generator and
79 real circular units give all integral unit classes modulo eleventh powers. -/
theorem representatives (u : U) : ∃ (x : H → F) (w : U), u = basisWord x * w^11 := by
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
  change w^11 = u / basisWord x at hw
  exact ⟨x, w, (div_eq_iff_eq_mul.mp hw.symm).trans (mul_comm ..)⟩

/-- All primitive full-conductor factors and the torsion units. -/
def orbitUnits : Subgroup U :=
  Subgroup.closure (Set.range fun a : {a : ZMod 187 // a.val.Coprime 187} => factor a a.property) ⊔
    NumberField.Units.torsion E

private theorem factor_mem (a : ZMod 187) (ha : a.val.Coprime 187) : factor a ha ∈ orbitUnits :=
  (le_sup_left : _ ≤ orbitUnits) (Subgroup.subset_closure ⟨⟨a,ha⟩, rfl⟩)

private theorem basis_mem (h : H) : basisUnit h ∈ orbitUnits := by
  rw [basisUnit]
  split
  · apply (le_sup_right : NumberField.Units.torsion E ≤ orbitUnits)
    apply (CommGroup.mem_torsion _).mpr
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨187, by decide, Units.ext ?_⟩
    simp only [torsionGen, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one]
    exact primitive.pow_eq_one
  · exact orbitUnits.mul_mem (factor_mem _ _) (factor_mem _ _)

/-- In a finitely generated abelian group on which eleventh powers are
surjective, the group order is finite and prime to eleven. -/
private theorem card_prime_to_eleven (G : Type*) [CommGroup G] [Group.FG G]
    (surj : Function.Surjective fun g : G => g^11) : ¬11 ∣ Nat.card G := by
  let A := Additive G
  let : Module ℤ A := AddCommGroup.toIntModule A
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let I := Ideal.span ({(11:ℤ)} : Set ℤ)
  have top : (⊤ : Submodule ℤ A) ≤ I • (⊤ : Submodule ℤ A) := by
    intro x _
    obtain ⟨y,hy⟩ := surj x.toMul
    have eq : (11:ℤ) • (Additive.ofMul y : A) = x := by
      change Additive.ofMul (y^(11:ℤ)) = x
      simpa using congrArg Additive.ofMul hy
    rw [←eq]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  obtain ⟨r,hr,ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (⊤ : Submodule ℤ A) Module.Finite.fg_top top
  have nr : r ≠ 0 := by
    have h : (11:ℤ) ∣ r-1 := Ideal.mem_span_singleton.mp hr
    omega
  let : Finite A := Module.finite_of_fg_torsion A fun {x} =>
    ⟨⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr nr⟩,ann x Submodule.mem_top⟩
  let : Finite G := Finite.of_equiv A Additive.toMul
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro hd
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 11 hd
  have inj := Finite.injective_iff_surjective.mpr surj
  have g1 := inj (show g^11 = (1:G)^11 by rw [←hg,pow_orderOf_eq_one,one_pow])
  simp [g1] at hg

theorem index_prime_to_eleven : ¬ 11 ∣ orbitUnits.index := by
  rw [Subgroup.index_eq_card]
  apply card_prime_to_eleven
  intro q
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective orbitUnits q
  obtain ⟨e,w,hu⟩ := representatives u
  have mem : basisWord e ∈ orbitUnits := orbitUnits.prod_mem fun i _ => orbitUnits.pow_mem (basis_mem i) _
  use QuotientGroup.mk' orbitUnits w
  have trivial : QuotientGroup.mk' orbitUnits (basisWord e) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
  rw [hu, map_mul, map_pow, trivial]
  exact (_root_.one_mul ((QuotientGroup.mk' orbitUnits w)^11)).symm

theorem orbit_finite_index : orbitUnits.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr (fun h => index_prime_to_eleven (h ▸ dvd_zero _))

#print axioms specialize_residue
#print axioms independent_field
#print axioms representatives
#print axioms index_prime_to_eleven

end
end Proofs.Beal.Variable187OrbitUnits
