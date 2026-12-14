module

public import Proofs.Beal.FortyOneFields
public import Proofs.Beal.FortyOneUnits
import Mathlib.Tactic

/-! # Fixed fields and the conductor-41 embedding

The real conductor-41 field enters the global fixed field via ζ ↦ z⁷.
Its integer ring maps to the Witt ring at the corresponding Teichmüller
root. This map agrees with the field embedding and lands in the fixed
ring of the twentieth power of Frobenius.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneBases

open NumberField Polynomial FortyOneFields
open FortyOneIntegral (Unramified Ambient phi liftRoot)
open FortyOneWitt (W)
open FortyOneRealFactor (C41 K O primitive zeta realTrace integralTrace traceRelation)
noncomputable section
set_option maxRecDepth 5000

def globalBase : Subfield E := j.toRingHom.eqLocusField (RingHom.id E)
def localBase : Subfield Ambient := J.eqLocusField (RingHom.id Ambient)

theorem mem_globalBase {a : E} : a ∈ globalBase ↔ j a = a := Iff.rfl
theorem mem_localBase {a : Ambient} : a ∈ localBase ↔ J a = a := Iff.rfl

theorem global_fixed (a : globalBase) : j (a:E) = (a:E) := a.property
theorem local_fixed (a : localBase) : J (a:Ambient) = (a:Ambient) := a.property

def baseMap : globalBase →+* localBase :=
  (embedding.comp globalBase.subtype).codRestrict localBase (by
    intro a
    change J (embedding (a:E)) = embedding (a:E)
    rw [← j_embeds, global_fixed])

@[simp] theorem baseMap_apply (a : globalBase) :
    (baseMap a : Ambient) = embedding (a : E) := rfl

def root : globalBase := ⟨xi, j_xi⟩

@[simp] theorem root_coe : (root : E) = xi := rfl

theorem root_primitive : IsPrimitiveRoot root 7 :=
  (show IsPrimitiveRoot (globalBase.subtype root) 7 from xi_primitive).of_map_of_injective
    globalBase.subtype.injective

theorem baseMap_root : (baseMap root : Ambient) = FortyOneIntegral.xi := embedding_xi

theorem degree : (Module.finrank globalBase E).Coprime 7 := by
  apply Nat.Coprime.of_dvd_left _ (by decide : Nat.Coprime 240 7)
  refine ⟨Module.finrank ℚ globalBase, ?_⟩
  rw [mul_comm, Module.finrank_mul_finrank, FortyOneOrbitUnits.field_degree]

/-- The chosen exponent matches the Witt coordinates of the three branches. -/
def conductorMap : C41 →ₐ[ℚ] E :=
  (primitive.powerBasis ℚ).lift (z^7) (by
    rw [IsPrimitiveRoot.powerBasis_gen,
      ← primitive.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (by decide)),
      aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (z_primitive.pow_of_coprime 7 (by decide)).isRoot_cyclotomic (by decide))

theorem conductorMap_zeta : conductorMap zeta = z^7 := PowerBasis.lift_gen ..

def intoE : K →+* E := conductorMap.toRingHom.comp (algebraMap K C41)

private theorem intoE_trace : intoE realTrace = z^7 + (z^7)⁻¹ := by
  change conductorMap (zeta + zeta⁻¹) = _
  rw [map_add, map_inv₀, conductorMap_zeta]

private theorem trace_ext {R : Type*} [CommRing R] {f g : O →+* R}
    (same : f integralTrace = g integralTrace) : f = g := by
  have eq := FortyOneUnits.traceBasis.algHom_ext (f := f.toIntAlgHom) (g := g.toIntAlgHom)
    (by rw [FortyOneUnits.traceBasis_gen]; exact same)
  exact congrArg AlgHom.toRingHom eq

theorem intoE_fixed : j.toRingHom.comp intoE = intoE := by
  apply IsFractionRing.ringHom_ext (A := O)
  have eq : (j.toRingHom.comp intoE).comp (algebraMap O K) =
      intoE.comp (algebraMap O K) := by
    apply trace_ext
    change j (intoE realTrace) = intoE realTrace
    rw [intoE_trace, map_add, map_inv₀, map_pow, j_z, inv_pow, inv_inv, add_comm]
  exact DFunLike.congr_fun eq

def realMap : K →+* globalBase := intoE.codRestrict globalBase (DFunLike.congr_fun intoE_fixed)

theorem realMap_trace : (realMap realTrace : E) = z^7 + (z^7)⁻¹ := intoE_trace

theorem realMap_apply (a : K) :
    (realMap a : E) = conductorMap (algebraMap K C41 a) := rfl

theorem baseMap_realTrace :
    (baseMap (realMap realTrace) : Ambient) =
      FortyOneIntegral.z^7 + (FortyOneIntegral.z^7)⁻¹ := by
  rw [baseMap_apply, realMap_trace, map_add, map_inv₀, map_pow, embedding_z]

theorem ambient_liftRoot : algebraMap W Ambient liftRoot = FortyOneIntegral.z := rfl

theorem frob_ambient (a : W) :
    J (algebraMap W Ambient a) = algebraMap W Ambient (integerFrob a) := by
  change J (AdjoinRoot.of phi (algebraMap W Unramified a)) = _
  rw [J_of, fieldFrob_apply]
  rfl

def wittTrace : W := liftRoot^7 + liftRoot^34

private theorem wittTrace_image :
    algebraMap W Ambient wittTrace = embedding (intoE realTrace) := by
  rw [wittTrace, map_add, map_pow, map_pow, ambient_liftRoot, intoE_trace,
    map_add, map_inv₀, map_pow, embedding_z]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add]
  exact FortyOneIntegral.z_primitive.pow_eq_one

theorem wittTrace_relation : traceRelation wittTrace = 0 := by
  apply FaithfulSMul.algebraMap_injective W Ambient
  let f := (embedding.comp intoE).comp (algebraMap O K)
  have eq : algebraMap W Ambient wittTrace = f integralTrace := wittTrace_image
  have h := congrArg f FortyOneRealFactor.trace_is_root
  simp only [traceRelation, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, eq]
  simpa only [traceRelation, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] using h

def wittMap : O →+* W := (FortyOneUnits.specialize wittTrace wittTrace_relation).toRingHom

theorem wittMap_trace : wittMap integralTrace = liftRoot^7 + liftRoot^34 :=
  FortyOneUnits.specialize_trace wittTrace wittTrace_relation

theorem wittMap_compatible (a : O) :
    algebraMap W Ambient (wittMap a) = embedding (realMap (a : K) : E) := by
  have eq : (algebraMap W Ambient).comp wittMap =
      (embedding.comp intoE).comp (algebraMap O K) := by
    apply trace_ext
    rw [RingHom.comp_apply, wittMap_trace]
    exact wittTrace_image
  exact DFunLike.congr_fun eq a

theorem wittMap_fixed (a : O) : integerFrob (wittMap a) = wittMap a := by
  apply FaithfulSMul.algebraMap_injective W Ambient
  rw [← frob_ambient, wittMap_compatible, ← j_embeds, global_fixed]

theorem wittMap_injective : Function.Injective wittMap := by
  intro a b h
  have eq := congrArg (algebraMap W Ambient) h
  rw [wittMap_compatible, wittMap_compatible] at eq
  exact RingOfIntegers.coe_injective (realMap.injective (Subtype.ext (embedding.injective eq)))

theorem wittMap_trace_reduced :
    FortyOneWitt.reduce (wittMap integralTrace) = FortyOneWitt.w^7 + FortyOneWitt.w^34 := by
  rw [wittMap_trace, map_add, map_pow, map_pow]
  rfl

#print axioms degree
#print axioms realMap_trace
#print axioms wittMap_compatible
#print axioms wittMap_fixed

end
end Proofs.Beal.FortyOneBases
