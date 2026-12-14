module

public import Proofs.Beal.Variable755SieveRows
public import Proofs.Beal.Variable755SieveReduction
import Mathlib.Tactic

/-! # Auxiliary embeddings for the conductor 151 sieve

Evaluating ζ at each of ten powers of 3 in the residue field gives a
homomorphism on the full ring of integers. Restriction to the real ring
detects every circular unit through its defining ratio. The sieve on
an axis also tests linear independence modulo fifth powers.
-/

@[expose] public section
namespace Proofs.Beal.Variable755SievePlaces

open NumberField Polynomial VariableRealFactor VariableUnits
open Variable755Sieve Variable755SieveRows Variable755KernelData

noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

local instance : Fact (Nat.Prime 151) := ⟨by norm_num⟩
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {151} ℚ K] {z : K} (hz : IsPrimitiveRoot z 151)
    {k i j t : V} {a b u : ℤ} {w : O K}

set_option backward.isDefEq.respectTransparency false in
include hz in
omit [IsCMField K] in
private theorem place (l : I) : ∃ f : 𝓞 K →+* L, f hz.toInteger = root l := by
  have hr : IsPrimitiveRoot (root l) 151 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (traces l).1 (traces l).2.1)
  let f : 𝓞 K →ₐ[ℤ] L := hz.integralPowerBasis.lift (root l) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 K) K) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ z) = 0
    rw [←show cyclotomic 151 ℤ = minpoly ℤ z from cyclotomic_eq_minpoly hz (by decide),
      aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact hr.isRoot_cyclotomic (by decide))
  refine ⟨f.toRingHom,?_⟩
  rw [←hz.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

theorem word_place (l : I) :
    ∃ φ : O K →+* L, φ (delta hz) = D l ∧ ∀ k i j t : V,
       φ (unitWord hz (comb k i j t) : O K) ^ 302 = sym k i j t l := by
  obtain ⟨f,hf⟩ := place hz l
  let φ := f.comp (algebraMap (O K) (𝓞 K))
  obtain ⟨_,_,hd,nz⟩ := traces l
  have e : algebraMap (O K) (𝓞 K) (delta hz) = 2-(hz.toInteger+hz.toInteger^150) := by
    apply (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [←IsScalarTower.algebraMap_apply,map_sub,map_ofNat,map_add,map_pow]
    change algebraMap (O K) K (delta hz) = 2-(z+z^150)
    rw [map_delta hz]
    have inv : z^150 = z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_succ]; exact hz.pow_eq_one)
    rw [inv]
  refine ⟨φ,?_,?_⟩
  · rw [RingHom.comp_apply,e,map_sub,map_ofNat,map_add,map_pow,hf,hd]
  intro k i j t
  simp only [unitWord,Units.coe_prod,Units.val_pow_eq_pow_val,map_prod,map_pow]
  apply symbol k i j t l (fun d => φ (circular hz d : O K))
  intro d
  have h := congrArg f (circular_embed hz d)
  simp only [map_mul,map_sub,map_ofNat,map_add,map_pow,hf] at h
  change (2-(root l + root l ^ 150)) * φ (circular hz d : O K) =
    2-(root l ^ (d.val+2) + (root l^150)^(d.val+2)) at h
  apply mul_left_cancel₀ (pow_ne_zero 302 nz)
  rw [←mul_pow,←ratios l d,←hd,h]

private theorem apply_sieve {d : Disk} (hab : IsCoprime a b)
    (hs : d = .axis → ∃ u : ℤ, a+b = u^5)
    (hQ : quadratic hz a b = H d (delta hz) * (unitWord hz (comb k i j t) : O K) * w^5) :
    Outcome d k i j t := by
  apply Variable755SieveReduction.reduce (a:=(a:L)) (d:=(b:L)) hab.intCast
  · intro hd
    obtain ⟨u,hu⟩ := hs hd
    exact ⟨u,by rw [←Int.cast_add,hu,Int.cast_pow]⟩
  intro l
  obtain ⟨φ,hφ,hu⟩ := word_place hz l
  refine ⟨φ (unitWord hz (comb k i j t) : O K),φ w,?_,hu k i j t⟩
  have hd : φ (H d (delta hz)) = H d (D l) := by
    cases d <;> simp [H,hφ,map_ofNat]
  simpa only [quadratic,map_sub,map_pow,map_add,map_mul,map_intCast,hφ,hd] using congrArg φ hQ

theorem axis (hab : IsCoprime a b) (hs : a+b = u^5)
    (hQ : quadratic hz a b = (unitWord hz (comb k i j t) : O K) * w^5) :
    k = 0 ∧ i = 0 ∧ j = 0 ∧ t = 0 := by
  have h := apply_sieve hz (d:=.axis) (k:=k) (i:=i) (j:=j) (t:=t) (w:=w) hab
    (fun _ => ⟨u,hs⟩) (by simpa only [H,one_mul] using hQ)
  exact ⟨h.1 rfl,h.2⟩

theorem positive (hab : IsCoprime a b)
    (hQ : quadratic hz a b = (4-delta hz) * (unitWord hz (comb k i j t) : O K) * w^5) :
    i = 0 ∧ j = 0 ∧ t = 0 :=
  (apply_sieve hz (d:=.positive) hab (by simp) hQ).2

theorem negative (hab : IsCoprime a b)
    (hQ : quadratic hz a b = delta hz * (unitWord hz (comb k i j t) : O K) * w^5) :
    i = 0 ∧ j = 0 ∧ t = 0 :=
  (apply_sieve hz (d:=.negative) hab (by simp) hQ).2

theorem independent {v : (O K)ˣ} (h : unitWord hz (comb k i j t) = v^5) :
    k = 0 ∧ i = 0 ∧ j = 0 ∧ t = 0 := by
  apply axis hz (a:=1) (b:=0) (u:=1) (w:=(v⁻¹ : (O K)ˣ)) ⟨1,0,by simp⟩ (by simp)
  rw [h, Units.val_pow_eq_pow_val, ←mul_pow, Units.mul_inv]
  simp [quadratic]

#print axioms axis
#print axioms positive
#print axioms negative
#print axioms independent

end
end Proofs.Beal.Variable755SievePlaces
