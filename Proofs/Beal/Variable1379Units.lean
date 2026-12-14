module

public import Proofs.Beal.Variable1379Norm
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-! # The index and inverted unit norms in the tame field at 1379

The real orbit has rank 11 modulo seventh powers. Together with the
seventh roots of unity this accounts for all unit classes. The same
representatives give the norm hypothesis for cyclic descent.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Units
open Polynomial hiding factor
open NumberField Variable1379Field Variable1379Orbit Variable1379Norm
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def realFactor (i : H) : U := factor (place i) * factor ((-1)*place i)

theorem root_order : IsPrimitiveRoot (38 : P) 1379 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 1379) (by decide +kernel) ?_
  intro k hk hlt
  have checked : ∀ i : Fin 1379, 0 < i.val → (38 : P)^i.val ≠ 1 := by decide +kernel
  exact checked ⟨k, hlt⟩ hk

set_option backward.isDefEq.respectTransparency false in
def specialize (a : G) : OE →ₐ[ℤ] P :=
  prim.integralPowerBasis.lift ((38 : P)^a.val.val) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly.algebraMap_eq
      (show Function.Injective (algebraMap OE E) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ ζ) = 0
    rw [← show cyclotomic 1379 ℤ = minpoly ℤ ζ from cyclotomic_eq_minpoly
      prim (by decide), aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (root_order.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)).isRoot_cyclotomic (by decide))

theorem specialize_gen (a : G) :
    specialize a prim.toInteger = (38 : P)^a.val.val := by
  rw [← prim.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

def reduceUnit (a : G) : U →* Pˣ :=
  (Units.map (specialize a).toRingHom.toMonoidHom).comp liftUnit

private theorem specialize_factor (a b : G) :
    (reduceUnit a (factor b) : P) = value (38:P) (a*b) := by
  change (specialize a).toRingHom (liftUnit (factor b) : OE) = _
  rw [factor_integer, map_value]
  change value (specialize a prim.toInteger) b = _
  rw [specialize_gen,value_pow root_order.pow_eq_one]

theorem specialize_real (a : G) (i : H) :
    (reduceUnit a (realFactor i) : P) = realUnit (a * place i) := by
  rw [realFactor, map_mul, Units.val_mul, specialize_factor, specialize_factor,
    mul_left_comm a (-1), realUnit]

def realWord (x : H → F) : U := ∏ i : H, (realFactor i)^(x i).val

private def opposite : U →* Pˣ := reduceUnit 1 / reduceUnit (-1)

private theorem opposite_real (i : H) : opposite (realFactor i) = 1 := by
  apply div_eq_one.mpr
  apply Units.ext
  rw [specialize_real, specialize_real, one_mul, realUnit, realUnit,
    ←mul_assoc (-1:G), show (-1:G)*(-1) = 1 by decide, one_mul]
  exact mul_comm _ _

private theorem opposite_torsion :
    (opposite torsionGen : P) = (38 : P)^197 / (38^1378)^197 := by
  change ((reduceUnit 1 torsionGen / reduceUnit (-1) torsionGen : Pˣ) : P) = _
  rw [Units.val_div_eq_div_val]
  change specialize 1 (liftUnit torsionGen : OE) / specialize (-1) (liftUnit torsionGen : OE) = _
  rw [torsion_integer,map_pow,map_pow,specialize_gen,specialize_gen]
  rfl

theorem torsion_detected {t : F} {x : H → F} {w : U}
    (hw : torsionGen ^ t.val * realWord x = w^7) : t = 0 := by
  have realTrivial : opposite (realWord x) = 1 := by
    simp only [realWord, map_prod, map_pow, opposite_real, one_pow, Finset.prod_const_one]
  have hu := congrArg opposite hw
  simp only [map_mul, map_pow, realTrivial, mul_one] at hu
  have eq := congrArg (fun v : Pˣ => (v : P)^6304) hu
  change ((opposite torsionGen : P)^t.val)^6304 = ((opposite w : P)^7)^6304 at eq
  rw [opposite_torsion, ← pow_mul (opposite w : P),
    ZMod.pow_card_sub_one_eq_one (opposite w).ne_zero] at eq
  have test : ∀ a : F, (((38 : P)^197 / (38^1378)^197)^a.val)^6304 = 1 → a = 0 := by decide +kernel
  exact test t eq

/-- The cyclic matrix is the specialization of the actual real orbit. -/
theorem specialize_residue (i j : H) :
    (reduceUnit (place j) (realFactor i) : P) = residue (i+j) := by
  rw [specialize_real, mul_comm, ←place_add, residue]

/-- A relation modulo seventh powers has constant coefficients. -/
theorem relation {x : H → F} {w : U} (hw : realWord x = w^7) : ∀ i, x i = x 0 := by
  apply constant_of_kernel
  intro j
  let f := reduceUnit (place j)
  have eq := congrArg (fun u : U => (f u : P)) hw
  simp only [realWord, map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val] at eq
  have h := congrArg log7 eq
  rw [log_prod _ (fun i => pow_ne_zero _ (f (realFactor i)).ne_zero),
    log_pow (f w).ne_zero] at h
  have term (i : H) :
      log7 ((f (realFactor i) : P) ^ (x i).val) = x i * log7 (residue (i+j)) := by
    rw [log_pow (f (realFactor i)).ne_zero, ZMod.natCast_zmod_val]
    exact congrArg (fun z => x i * log7 z) (specialize_residue i j)
  simp only [term, show (↑(7 : ℕ) : ZMod 7) = 0 by decide, zero_mul] at h
  exact h

theorem independent_units {x : H → F} (omitted : H) (absent : x omitted = 0)
    (seventh : ∃ w : U, realWord x = w^7) : x = 0 := by
  obtain ⟨_, hw⟩ := seventh
  funext i
  exact (relation hw i).trans ((relation hw omitted).symm.trans absent)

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

def unitPowers := (powMonoidHom 7 : U →* U).range
abbrev Q := U ⧸ unitPowers
abbrev cls := QuotientGroup.mk' unitPowers

private theorem killed (u : U) : (cls u)^7 = 1 := by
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
  change w^7 = basisWord x at hw
  rw [split_word] at hw
  have zero := torsion_detected hw.symm
  have real : masked x = 0 := independent_units 0 (by simp [masked])
    ⟨w, by simpa [zero] using hw.symm⟩
  funext h
  by_cases e : h = 0
  · simpa [e] using zero
  · simpa [masked, e] using congrFun real h

theorem real_places : InfinitePlace.nrRealPlaces K = 0 :=
  InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by decide) smallPrimitive

theorem complex_places : InfinitePlace.nrComplexPlaces K = 12 := by
  have sig := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [real_places, degree] at sig
  omega

theorem unit_rank : NumberField.Units.rank K = 11 := by
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    real_places, complex_places]

private theorem reduce_power {A : Type*} [CommGroup A] (v : A) (hv : v^7 = 1) (k : ℤ) :
    v^k = v^((k : F).val) := by
  have hk : v^(7 : ℤ) = 1 := by exact_mod_cast hv
  calc
    _ = v^(k%7 + 7*(k/7)) := congrArg (v^·) (Int.emod_add_mul_ediv k 7).symm
    _ = v^(k%7) := by rw [zpow_add, zpow_mul v 7 (k/7), hk, one_zpow, mul_one]
    _ = _ := by rw [← zpow_natCast, ZMod.val_intCast]; congr 1

private theorem reduce_zpow (u : U) (k : ℤ) : (cls u)^k = (cls u)^((k : F).val) :=
  reduce_power (A := Q) (cls u) (killed u) k

private abbrev DirichletCoordinates := F × (Fin (NumberField.Units.rank K) → F)

private theorem bounded : ∃ f : DirichletCoordinates → Additive Q, Function.Surjective f := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := NumberField.Units.torsion K)
  refine ⟨fun c => Additive.ofMul ((cls (g : U))^c.1.val *
    ∏ i, (cls (NumberField.Units.fundSystem K i))^(c.2 i).val), ?_⟩
  intro q
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective unitPowers q.toMul
  obtain ⟨⟨t, m⟩, ht, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  obtain ⟨k, hk⟩ := hg t
  refine ⟨((k : F), fun i => (m i : F)), ?_⟩
  apply Additive.toMul.injective
  rw [← hu, ht]
  change _ = cls ((t : U) * ∏ i, NumberField.Units.fundSystem K i ^ m i)
  rw [← hk, Subgroup.coe_zpow, map_mul, map_zpow, map_prod]
  simp only [map_zpow, reduce_zpow, toMul_ofMul]

/-- The order-7 generator and
11 real circular units give all integral unit classes modulo seventh powers. -/
theorem representatives (u : U) : ∃ (x : H → F) (w : U), u = basisWord x * w^7 := by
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
  change w^7 = u / basisWord x at hw
  exact ⟨x, w, (div_eq_iff_eq_mul.mp hw.symm).trans (mul_comm ..)⟩

def orbitUnits : Subgroup U :=
  Subgroup.closure (Set.range factor) ⊔ NumberField.Units.torsion K

theorem factor_mem (a : G) : factor a ∈ orbitUnits :=
  (le_sup_left : _ ≤ orbitUnits) (Subgroup.subset_closure ⟨a,rfl⟩)

private theorem basis_mem (i : H) : basisUnit i ∈ orbitUnits := by
  rw [basisUnit]
  split
  · apply (le_sup_right : NumberField.Units.torsion K ≤ orbitUnits)
    apply (CommGroup.mem_torsion _).mpr
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨7, by decide, Units.ext ?_⟩
    simp only [torsionGen, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one]
    exact small_integer.pow_eq_one
  · exact orbitUnits.mul_mem (factor_mem _) (factor_mem _)

/-- In a finitely generated abelian group on which seventh powers are
surjective, the group order is finite and prime to seven. -/
private theorem card_prime_to_seven (G : Type*) [CommGroup G] [Group.FG G]
    (surj : Function.Surjective fun g : G => g^7) : ¬7 ∣ Nat.card G := by
  let A := Additive G
  let : Module ℤ A := AddCommGroup.toIntModule A
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let I := Ideal.span ({(7:ℤ)} : Set ℤ)
  have top : (⊤ : Submodule ℤ A) ≤ I • (⊤ : Submodule ℤ A) := by
    intro x _
    obtain ⟨y,hy⟩ := surj x.toMul
    have eq : (7:ℤ) • (Additive.ofMul y : A) = x := by
      change Additive.ofMul (y^(7:ℤ)) = x
      simpa using congrArg Additive.ofMul hy
    rw [←eq]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  obtain ⟨r,hr,ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (⊤ : Submodule ℤ A) Module.Finite.fg_top top
  have nr : r ≠ 0 := by
    have h : (7:ℤ) ∣ r-1 := Ideal.mem_span_singleton.mp hr
    omega
  let : Finite A := Module.finite_of_fg_torsion A fun {x} =>
    ⟨⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr nr⟩,ann x Submodule.mem_top⟩
  let : Finite G := Finite.of_equiv A Additive.toMul
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro hd
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 7 hd
  have inj := Finite.injective_iff_surjective.mpr surj
  have g1 := inj (show g^7 = (1:G)^7 by rw [←hg,pow_orderOf_eq_one,one_pow])
  simp [g1] at hg

theorem index_prime_to_seven : ¬ 7 ∣ orbitUnits.index := by
  rw [Subgroup.index_eq_card]
  apply card_prime_to_seven
  intro q
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective orbitUnits q
  obtain ⟨e,w,hu⟩ := representatives u
  have mem : basisWord e ∈ orbitUnits := orbitUnits.prod_mem fun i _ => orbitUnits.pow_mem (basis_mem i) _
  use QuotientGroup.mk' orbitUnits w
  have trivial : QuotientGroup.mk' orbitUnits (basisWord e) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
  rw [hu, map_mul, map_pow, trivial]
  exact (_root_.one_mul ((QuotientGroup.mk' orbitUnits w)^7)).symm

theorem orbit_finite_index : orbitUnits.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr (fun h => index_prime_to_seven (h ▸ dvd_zero _))

private theorem basis_split (i : H) : Split (basisUnit i) := by
  rw [basisUnit]
  split
  · exact split_torsion
  · exact (split_factor _).mul (split_factor _)

private theorem word_split (e : H → F) : Split (basisWord e) := by
  classical
  suffices ∀ s : Finset H, Split (∏ i ∈ s, (basisUnit i)^(e i).val) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact split_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact ((basis_split i).pow _).mul ih

/-- Two iterations of the representatives handle the full degree 49. -/
theorem all_split (u : U) : Split u := by
  obtain ⟨e,w,hu⟩ := representatives u
  obtain ⟨f,z,hw⟩ := representatives w
  rw [hu,hw,mul_pow,←pow_mul]
  exact (word_split e).mul (((word_split f).pow _).mul (split_forty_ninth z))

theorem unitNorms : VariableConductorAmbiguous.UnitNorms K E J :=
  fun u inv _ => norm_of_split u (all_split u) inv

#print axioms representatives
#print axioms index_prime_to_seven
#print axioms unitNorms
end
end Proofs.Beal.Variable1379Units
