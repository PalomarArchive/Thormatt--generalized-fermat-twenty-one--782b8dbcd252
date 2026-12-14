module

public import Proofs.Beal.Variable1379Witness
public import Proofs.Beal.Variable1379Torsion
import Mathlib.Tactic

/-! # Two seventh-power symbols at 44129

Two residue maps agree on the seventh roots of unity but distinguish
the conjugate ratios for the adjusted witness α(cα)⁶. A unit contributes
the same ratio symbol to both rows, forcing the exponent to vanish
modulo seven.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Symbols
open NumberField Polynomial Variable1379Field Variable1379Witness
open Variable1379Quadratic (H period map_period integral_u integral_w)
open Variable1379Torsion (c c_prim ratio)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 7000

local instance : Fact (Nat.Prime 44129) := ⟨by norm_num⟩
private abbrev P := ZMod 44129
private abbrev inc := algebraMap (𝓞 K) (𝓞 E)

private def av (r : P) := value (period (r^7) H) (r^197)
private def aa (r : P) := av r * av (r^1378)^6

private abbrev Valid (r s : P) : Prop :=
  r^1379 = 1 ∧ (∀ i : Fin 1379, 0 < i.val → r^i.val ≠ 1) ∧
  r^197 = 11328 ∧ aa r ≠ 0 ∧ aa (r^1378) ≠ 0 ∧ aa r ^ 6304 = s * aa (r^1378) ^ 6304

private theorem first : Valid 38 1 := by decide +kernel
private theorem second : Valid 20967 40581 := by decide +kernel

set_option backward.isDefEq.respectTransparency false in
private theorem place {r s : P} (ok : Valid r s) :
    ∃ f : 𝓞 E →+* P, f prim.toInteger = r := by
  have root : IsPrimitiveRoot r 1379 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 1379) ok.1 ?_
    intro i hi hi'
    exact ok.2.1 ⟨i,hi'⟩ hi
  let f : 𝓞 E →ₐ[ℤ] P := prim.integralPowerBasis.lift r (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 E) E) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ ζ) = 0
    rw [←show cyclotomic 1379 ℤ = minpoly ℤ ζ from cyclotomic_eq_minpoly prim (by decide),
      aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact root.isRoot_cyclotomic (by decide))
  refine ⟨f.toRingHom,?_⟩
  rw [←prim.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

private def bar (f : 𝓞 E →+* P) := f.comp c.toRingHom

private theorem bar_apply (f : 𝓞 E →+* P) :
    bar f prim.toInteger = (f prim.toInteger)^1378 := by
  change f (c prim.toInteger) = _
  rw [c_prim,map_pow]

private theorem image_a (f : 𝓞 E →+* P) :
    f (inc α) = av (f prim.toInteger) := by
  simp only [α,map_value,inc,integral_u,integral_w,map_period,map_pow,av]

variable {a : 𝓞 K} (ha : algebraMap (𝓞 K) (𝓞 E) a = c (algebraMap (𝓞 K) (𝓞 E) α))
    {m : ℕ} {x : 𝓞 K} {e : (𝓞 K)ˣ}
    (eq : (α*a^6)^m = (e : 𝓞 K) * x^7)

include ha eq in
private theorem test (f : 𝓞 E →+* P) {r : P} (hr : f prim.toInteger = r)
    (nz : aa r ≠ 0) : (aa r ^ 6304)^m = f (inc (e:𝓞 K)) ^ 6304 := by
  have ma : f (inc (α*a^6)) = aa r := by
    simp only [map_mul,map_pow,image_a,hr]
    rw [ha]
    change av r * bar f (inc α)^6 = _
    rw [image_a,bar_apply,hr,aa]
  have h := congrArg (fun y => f (inc y)) eq
  change f (inc ((α*a^6)^m)) = f (inc ((e:𝓞 K) * x^7)) at h
  rw [map_pow,map_pow,ma] at h
  simp only [map_mul,map_pow] at h
  have nonzero : f (inc x) ≠ 0 := by
    intro zero
    rw [zero,zero_pow (by decide : (7:ℕ)≠0),mul_zero] at h
    exact pow_ne_zero m nz h
  rw [pow_right_comm (aa r) 6304,h,mul_pow,←pow_mul (f (inc x)),
    ZMod.pow_card_sub_one_eq_one nonzero,mul_one]

include ha eq in
private theorem row {k : ℕ} (hk : inc (e:𝓞 K) ^ 6304 =
    (prim.toInteger ^ 197)^k * (c (inc (e:𝓞 K))) ^ 6304)
    {r s : P} (ok : Valid r s) : s^m = (11328:P)^k := by
  obtain ⟨f,hf⟩ := place ok
  obtain ⟨_,_,hr,na,ca,sa⟩ := ok
  have eq₁ := test ha eq f hf na
  have eq₂ := test ha eq (bar f) ((bar_apply f).trans (congrArg (·^1378) hf)) ca
  have units := congrArg f hk
  simp only [map_pow,map_mul,hf,hr] at units
  change _ = (11328:P)^k * (bar f (inc (e:𝓞 K)))^6304 at units
  rw [sa,mul_pow,eq₂,units] at eq₁
  have nz : bar f (inc (e:𝓞 K)) ≠ 0 := ((e.isUnit.map inc).map (bar f)).ne_zero
  exact mul_right_cancel₀ (pow_ne_zero _ nz) eq₁

/-- A principal relation on the adjusted witness has exponent divisible by seven. -/
theorem independent (a : 𝓞 K)
    (ha : algebraMap (𝓞 K) (𝓞 E) a = c (algebraMap (𝓞 K) (𝓞 E) α))
    {m : ℕ} {x : 𝓞 K} {e : (𝓞 K)ˣ}
    (eq : (α*a^6)^m = (e : 𝓞 K) * x^7) : 7 ∣ m := by
  obtain ⟨k,hk⟩ := ratio e
  have r := row ha eq hk first
  have s := row ha eq hk second
  rw [one_pow] at r
  have ord : orderOf (40581 : P) = 7 := orderOf_eq_prime (by decide) (by decide)
  rw [←ord,orderOf_dvd_iff_pow_eq_one]
  exact s.trans r.symm

#print axioms independent

end
end Proofs.Beal.Variable1379Symbols
