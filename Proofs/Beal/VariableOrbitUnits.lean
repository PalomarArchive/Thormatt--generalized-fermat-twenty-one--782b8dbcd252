module

public import Proofs.Beal.VariableOrbitMatrix
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Orbit subgroup and split-prime index test for a corrected cyclotomic unit

The defining polynomial takes unit values on all primitive roots.
Its values at opposite exponents agree modulo torsion. For independence
we use their products, and retain the entire original orbit for the index.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUnits
open NumberField Polynomial VariableOrbitBasis VariableOrbitMatrix
open scoped ComplexConjugate
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

abbrev E (N : ℕ) [NeZero N] := CyclotomicField N ℚ
abbrev O (N : ℕ) [NeZero N] := 𝓞 (E N)
abbrev U (N : ℕ) [NeZero N] := (O N)ˣ
abbrev G (N : ℕ) := (ZMod N)ˣ
scoped instance cyclo (N : ℕ) [NeZero N] : IsCyclotomicExtension {N} ℚ (E N) :=
  CyclotomicField.isCyclotomicExtension N ℚ

abbrev generator (N : ℕ) [NeZero N] := IsCyclotomicExtension.zeta N ℚ (E N)

theorem generator_primitive (N : ℕ) [NeZero N] : IsPrimitiveRoot (generator N) N :=
  IsCyclotomicExtension.zeta_spec N ℚ (E N)

def gen (N : ℕ) [NeZero N] : O N := (generator_primitive N).toInteger

theorem primitive (N : ℕ) [NeZero N] : IsPrimitiveRoot (gen N) N :=
  (generator_primitive N).toInteger_isPrimitiveRoot

def Valid (N : ℕ) [NeZero N] (F : ℤ[X]) : Prop :=
  ∀ a : G N, IsUnit (aeval (gen N ^ (a:ZMod N).val) F)

variable {N : ℕ} [NeZero N] {F : ℤ[X]} (hF : Valid N F)

def factor (a : G N) : U N := (hF a).unit

def orbitUnits : Subgroup (U N) :=
  Subgroup.closure (Set.range (factor hF)) ⊔ NumberField.Units.torsion (E N)

theorem factor_mem (a : G N) : factor hF a ∈ orbitUnits hF :=
  (le_sup_left : _ ≤ orbitUnits hF) (Subgroup.subset_closure ⟨a,rfl⟩)

theorem factor_val (a : G N) : (factor hF a : O N) = aeval (gen N^(a:ZMod N).val) F :=
  (hF a).unit_spec

theorem symmetry (P : ℤ[X]) {z : ℂ} (hz : ‖z‖=1) :
    ‖aeval z⁻¹ P‖ = ‖aeval z P‖ := by
  rw [Complex.inv_eq_conj hz]
  have e : aeval (conj z) P = conj (aeval z P) :=
    aeval_algHom_apply (starRingEnd ℂ).toIntAlgHom z P
  rw [e,RCLike.norm_conj]

theorem inverse {R : Type*} [Field R] {z : R} (hz : z^N=1) (a : ZMod N) :
    z^(-a).val = (z^a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_add,pow_eq_pow_mod _ hz,←ZMod.val_add,neg_add_cancel,ZMod.val_zero,pow_zero]

theorem map_factor {R : Type*} [CommRing R] (f : O N →+* R) (a : G N) :
    f (factor hF a : O N) = aeval (f (gen N) ^ (a:ZMod N).val) F := by
  rw [factor_val,←map_pow]
  exact (aeval_algHom_apply f.toIntAlgHom _ F).symm

theorem opposite (a : G N) :
    factor hF (-a) / factor hF a ∈ NumberField.Units.torsion (E N) := by
  apply (NumberField.Units.mem_torsion (E N)).mpr
  intro v
  let f := v.embedding.comp (algebraMap (O N) (E N))
  have k : f (gen N)^N=1 := by rw [←map_pow,(primitive N).pow_eq_one,map_one]
  have u : ‖f (gen N) ^ (a:ZMod N).val‖ = 1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one k (NeZero.ne N),one_pow]
  have eq : v (factor hF (-a) : E N) = v (factor hF a : E N) := by
    rw [←InfinitePlace.mk_embedding v]
    change ‖f (factor hF (-a) : O N)‖ = ‖f (factor hF a : O N)‖
    rw [map_factor,map_factor,Units.val_neg,inverse k,symmetry F u]
  apply mul_right_cancel₀ (InfinitePlace.pos_iff.mpr (NumberField.Units.coe_ne_zero
      (factor hF a))).ne'
  rw [←map_mul,←NumberField.Units.coe_mul,div_mul_cancel,one_mul,eq]

def realFactor (a : G N) := factor hF a * factor hF (-a)

def torsionGen (N : ℕ) [NeZero N] : U N := ((primitive N).isUnit (NeZero.ne _)).unit

theorem torsion_mem : torsionGen N ∈ orbitUnits hF := by
  apply (le_sup_right : NumberField.Units.torsion (E N) ≤ orbitUnits hF)
  apply (CommGroup.mem_torsion _).mpr
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨N,NeZero.pos _,Units.ext ?_⟩
  simp only [torsionGen,Units.val_pow_eq_pow_val,IsUnit.unit_spec,Units.val_one]
  exact (primitive N).pow_eq_one

section Residue

variable {l : ℕ} [Fact l.Prime] {z : ZMod l} (hz : IsPrimitiveRoot z N)
  (hl : ¬l∣N)

set_option backward.isDefEq.respectTransparency false in
def specialize (a : G N) : O N →ₐ[ℤ] ZMod l :=
  (generator_primitive N).integralPowerBasis.lift (z^(a:ZMod N).val) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (O N) (E N)) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ (generator N)) = 0
    rw [←show cyclotomic N ℤ = minpoly ℤ (generator N) from cyclotomic_eq_minpoly
      (generator_primitive N) (NeZero.pos _),aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    have n : NeZero (N : ZMod l) := ⟨fun e => hl ((ZMod.natCast_eq_zero_iff N l).mp e)⟩
    exact (hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)).isRoot_cyclotomic (NeZero.pos _))

theorem specialize_gen (a : G N) :
    specialize hz hl a (gen N) = z ^ (a:ZMod N).val := by
  change specialize hz hl a (generator_primitive N).toInteger = _
  rw [←(generator_primitive N).integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

def reduceUnit (a : G N) : U N →* (ZMod l)ˣ :=
  Units.map (specialize hz hl a).toRingHom.toMonoidHom

theorem reduce_factor (a b : G N) :
    (reduceUnit hz hl a (factor hF b) : ZMod l) =
      aeval (z ^ ((a:ZMod N)*(b:ZMod N)).val) F := by
  change (specialize hz hl a).toRingHom (factor hF b : O N) = _
  rw [map_factor]
  change aeval ((specialize hz hl a) (gen N) ^ (b:ZMod N).val) F = _
  rw [specialize_gen,←pow_mul,ZMod.val_mul,
    ←pow_eq_pow_mod _ hz.pow_eq_one]

def realValue (P : ℤ[X]) (x : ZMod l) (a : ZMod N) :=
  aeval (x^a.val) P * aeval (x^(-a).val) P

theorem reduce_real (a b : G N) :
    (reduceUnit hz hl a (realFactor hF b) : ZMod l) =
      realValue F z ((a:ZMod N)*(b:ZMod N)) := by
  simp only [realFactor,map_mul,Units.val_mul,reduce_factor,Units.val_neg,mul_neg,realValue]

def ratio : U N →* (ZMod l)ˣ := reduceUnit hz hl 1 / reduceUnit hz hl (-1)

theorem ratio_real (b : G N) : ratio hz hl (realFactor hF b)=1 := by
  apply div_eq_one.mpr
  apply Units.ext
  rw [reduce_real,reduce_real,Units.val_one,Units.val_neg,Units.val_one,one_mul,neg_one_mul,
    realValue,realValue,neg_neg]
  exact mul_comm ..

theorem ratio_gen : (ratio hz hl (torsionGen N) : ZMod l) =
    z^(1:ZMod N).val / z^(-1:ZMod N).val := by
  change ((reduceUnit hz hl 1 (torsionGen N) / reduceUnit hz hl (-1) (torsionGen N) :
    (ZMod l)ˣ) : ZMod l) = _
  rw [Units.val_div_eq_div_val]
  change specialize hz hl 1 (torsionGen N : O N) /
    specialize hz hl (-1) (torsionGen N : O N) = _
  simp only [torsionGen,IsUnit.unit_spec,specialize_gen,Units.val_neg,Units.val_one]

def symbol (t : ℕ) (f : U N →* (ZMod l)ˣ) : U N →* ZMod l where
  toFun a := (f a : ZMod l)^t
  map_one' := by simp
  map_mul' := by simp [mul_pow]

variable {q t : ℕ}

theorem symbol_zero (ht : q*t=l-1) (f : U N →* (ZMod l)ˣ) (w : U N) :
    symbol t f (w^q)=1 := by
  change (f (w^q) : ZMod l)^t = _
  rw [map_pow,Units.val_pow_eq_pow_val,←pow_mul,ht,ZMod.pow_card_sub_one_eq_one (f w).ne_zero]

end Residue

theorem count (hN : 2 < N) : Nat.totient N / 2 = NumberField.Units.rank (E N) + 1 := by
  have real := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (E N) hN
  have sig := InfinitePlace.card_add_two_mul_card_eq_rank (E N)
  have pos := Module.finrank_pos (R := ℚ) (M := E N)
  rw [real] at sig
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,real,
    ←IsCyclotomicExtension.Rat.finrank N (E N)]
  omega

variable {l q t : ℕ} [Fact l.Prime] [Fact q.Prime] {z μ : ZMod l}
  {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
  {row dual : H → ZMod q} {c : ZMod q} {e : H → G N}

def family (a : H → G N) := basis (torsionGen N) (fun i => realFactor hF (a i))

theorem independent (hz : IsPrimitiveRoot z N) (hl : ¬l∣N) (ht : q*t=l-1)
    (hμ : IsPrimitiveRoot μ q)
    (htor : IsPrimitiveRoot ((z^(1:ZMod N).val/z^(-1:ZMod N).val)^t) q)
    (hd : Dual row dual c) (add : ∀ i j, e (i+j) = e i * e j)
    (atRow : ∀ i, realValue F z (e i : ZMod N)^t = μ^(row i).val) :
    Independent q (family hF e) := by
  refine hd.independent hμ (fun j => symbol t (reduceUnit hz hl (e j)))
    (fun _ => symbol_zero ht _) ?_ (symbol t (ratio hz hl)) (symbol_zero ht _) ?_ ?_
  · intro i j
    change (reduceUnit hz hl (e j) (realFactor hF (e i)) : ZMod l)^t = _
    rw [reduce_real,mul_comm,←Units.val_mul,←add,atRow]
  · intro i
    change (ratio hz hl (realFactor hF (e i)) : ZMod l)^t=1
    rw [ratio_real,Units.val_one,one_pow]
  · change IsPrimitiveRoot ((ratio hz hl (torsionGen N) : ZMod l)^t) q
    rw [ratio_gen]
    exact htor

theorem index (hN : 2 < N) (size : Fintype.card H = Nat.totient N / 2)
    (ind : Independent q (family hF e)) : ¬ q ∣ (orbitUnits hF).index := by
  apply VariableOrbitBasis.index ind (size.trans (count hN))
  intro i
  unfold family basis
  split
  · exact torsion_mem hF
  · exact (orbitUnits hF).mul_mem (factor_mem hF _) (factor_mem hF _)

#print axioms opposite
#print axioms independent
#print axioms index
end
end Proofs.Beal.VariableOrbitUnits
