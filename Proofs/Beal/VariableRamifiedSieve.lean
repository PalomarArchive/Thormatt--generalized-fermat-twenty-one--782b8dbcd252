module

public import Proofs.Beal.VariableSlopeSieve
import all Proofs.Beal.VariableRealFactor
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-! # A real auxiliary prime for either ramified exception

A certificate specifies some traces of primitive p-th roots in the prime
field. For each finite slope it gives a failed power test at some trace.
Two incompatible characters at infinity handle the case when the sum of
the bases vanishes. In particular the certificate never divides by this sum.
-/

@[expose] public section
namespace Proofs.Beal.VariableRamifiedSieve
open NumberField Polynomial VariableRealFactor VariableSlopeSieve
noncomputable section
set_option maxHeartbeats 1100000

variable {p q k m ℓ n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hl : Fact ℓ.Prime]

/-- The coefficients of T^n modulo T²−sT+1, in ascending order. -/
def coeffs (s : ZMod ℓ) : ℕ → ZMod ℓ × ZMod ℓ
  | 0 => (1,0)
  | r+1 =>
    let (x,y) := coeffs s r
    (-y,x+s*y)

/-- The two normalizations are 1 on an axis and 4−δ on the equal slope. -/
def twist {R : Type*} [CommRing R] (equal : Bool) (d : R) : R :=
  if equal then 4-d else 1

/-- The power test uses χ(v) = v^((ℓ−1)/q). Zero is always a q-th power.
For a nonzero sum S, test x = a/S. The product ab/S² is then x(1−x).
The last condition compares two characters at the infinite slope. -/
abbrev Checks (p q k ℓ : ℕ) [Fact ℓ.Prime] (equal : Bool) {n : ℕ} (s : Fin n → ZMod ℓ) : Prop :=
  let h := (ℓ-1)/q
  let d := fun i => 2 - s i
  let D := fun i => twist equal (d i)
  (p : ZMod ℓ) ≠ 0 ∧ (p ∣ ℓ-1 ∨ p ∣ ℓ+1) ∧ q*h = ℓ-1 ∧
    (∀ i, s i ≠ 2 ∧ coeffs (s i) p = (1,0)) ∧
    (∀ x : ZMod ℓ, ∃ i, let N := (p : ZMod ℓ)^(2*k)*(1-d i*(x*(1-x)))
      N ≠ 0 ∧ N^h ≠ ((p : ZMod ℓ)^2*D i)^h) ∧
    ∃ i j, (d i*D j)^h ≠ (d j*D i)^h

private abbrev L (ℓ : ℕ) [Fact ℓ.Prime] := AlgebraicClosure (ZMod ℓ)
private abbrev base (ℓ : ℕ) [Fact ℓ.Prime] := ZMod.castHom (dvd_refl ℓ) (L ℓ)

private theorem coeffs_spec (s : ZMod ℓ) {t : L ℓ} (ht : t^2-base ℓ s*t+1 = 0) (r : ℕ) :
    base ℓ (coeffs s r).1 + base ℓ (coeffs s r).2 * t = t^r := by
  induction r with
  | zero => simp [coeffs]
  | succ r ih =>
    rw [pow_succ, ← ih]
    simp only [coeffs, map_neg, map_add, map_mul]
    linear_combination -base ℓ (coeffs s r).2 * ht

private theorem root (s : ZMod ℓ) (ne : s ≠ 2) (hs : coeffs s p = (1,0)) :
    ∃ t : L ℓ, IsPrimitiveRoot t p ∧ base ℓ s = t+t⁻¹ := by
  let P := (X : (L ℓ)[X])^2-C (base ℓ s)*X+1
  have dn : P.degree ≠ 0 := by
    have deg : P.natDegree = 2 := by dsimp [P]; compute_degree <;> norm_num
    intro zero
    have dz : P.natDegree = 0 := natDegree_eq_of_degree_eq_some zero
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P dn
  change P.eval t = 0 at ht
  simp only [P,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C,eval_one] at ht
  have nt : t ≠ 0 := by rintro rfl; simp at ht
  have trace : base ℓ s = t+t⁻¹ := by field_simp; linear_combination -ht
  have period : t^p = 1 := by
    rw [← coeffs_spec s ht, hs, map_one, map_zero, zero_mul, add_zero]
  refine ⟨t,IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime period ?_),trace⟩
  rintro rfl
  apply ne
  apply (base ℓ).injective
  rw [trace,map_ofNat]
  norm_num

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)

set_option backward.isDefEq.respectTransparency false in
private def reduce [NeZero (p : L ℓ)] {t : L ℓ} (ht : IsPrimitiveRoot t p) : 𝓞 K →ₐ[ℤ] L ℓ :=
  hz.integralPowerBasis.lift t (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 K) K) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ z) = 0
    rw [← show cyclotomic p ℤ = minpoly ℤ z from cyclotomic_eq_minpoly hz hp.out.pos,
      aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact ht.isRoot_cyclotomic hp.out.pos)

private theorem inv_power {M : Type*} [Field M] {u : M} (hu : IsPrimitiveRoot u p) :
    u^(p-1) = u⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ,Nat.sub_add_cancel hp.out.one_le,hu.pow_eq_one]

include hz in
/-- The prime may fix or invert the cyclotomic root. In either case it
fixes every specialized integer of the maximal real subfield. -/
theorem place (away : (p : ZMod ℓ) ≠ 0) (split : p ∣ ℓ-1 ∨ p ∣ ℓ+1)
    (s : ZMod ℓ) (ne : s ≠ 2) (hs : coeffs s p = (1,0)) :
    ∃ φ : O K →+* ZMod ℓ, φ (delta hz) = 2-s := by
  let : NeZero (p : L ℓ) := ⟨by
    rw [← map_natCast (base ℓ)]
    exact fun h => away ((base ℓ).injective (h.trans (map_zero (base ℓ)).symm))⟩
  obtain ⟨t,ht,trace⟩ := root s ne hs
  let f := reduce hz ht
  have gen : f hz.toInteger = t := by
    rw [← hz.integralPowerBasis_gen]
    exact PowerBasis.lift_gen ..
  let r := f.toRingHom.comp (algebraMap (O K) (𝓞 K))
  have field (v : O K) : r v ∈ (base ℓ).fieldRange := by
    rw [ZMod.fieldRange_castHom_eq_bot,Subfield.mem_bot_iff_pow_eq_self _ ℓ]
    rcases split with ⟨j,hj⟩ | ⟨j,hj⟩
    · have fix : t^ℓ = t := by
        calc
          t^ℓ = t^(ℓ-1)*t := by rw [← pow_succ,Nat.sub_add_cancel hl.out.one_le]
          _ = t := by rw [hj,pow_mul,ht.pow_eq_one,one_pow,one_mul]
      have same : (frobenius (L ℓ) ℓ).toIntAlgHom.comp f = f := by
        apply hz.integralPowerBasis.algHom_ext
        rw [hz.integralPowerBasis_gen]
        change (f hz.toInteger)^ℓ = f hz.toInteger
        rw [gen,fix]
      exact DFunLike.congr_fun same (algebraMap (O K) (𝓞 K) v)
    · let σ := (IsCMField.ringOfIntegersComplexConj K).toRingEquiv.toRingHom.toIntAlgHom
      have conj : IsCMField.ringOfIntegersComplexConj K hz.toInteger = hz.toInteger^(p-1) := by
        apply RingOfIntegers.ext
        change IsCMField.complexConj K z = z^(p-1)
        rw [VariableRealFactor.conj_root hz,inv_power hz]
      have inv : t^ℓ = t⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ,hj,pow_mul,ht.pow_eq_one,one_pow]
      have same : (frobenius (L ℓ) ℓ).toIntAlgHom.comp f = f.comp σ := by
        apply hz.integralPowerBasis.algHom_ext
        rw [hz.integralPowerBasis_gen]
        change (f hz.toInteger)^ℓ = f (IsCMField.ringOfIntegersComplexConj K hz.toInteger)
        rw [conj,map_pow,gen,inv,inv_power ht]
      have h := DFunLike.congr_fun same (algebraMap (O K) (𝓞 K) v)
      change _ = f (IsCMField.ringOfIntegersComplexConj K (algebraMap (O K) (𝓞 K) v)) at h
      rwa [AlgEquiv.commutes] at h
  let φ := (base ℓ).rangeRestrictFieldEquiv.symm.toRingHom.comp (r.codRestrict (base ℓ).fieldRange field)
  refine ⟨φ,(base ℓ).injective ?_⟩
  have hd : algebraMap (O K) (𝓞 K) (delta hz) = 2-(hz.toInteger+hz.toInteger^(p-1)) := by
    apply (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [← IsScalarTower.algebraMap_apply,map_sub,map_ofNat,map_add,map_pow]
    change algebraMap (O K) K (delta hz) = 2-(z+z^(p-1))
    rw [map_delta,inv_power hz]
  have spec : base ℓ (φ (delta hz)) = f (algebraMap (O K) (𝓞 K) (delta hz)) :=
    RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ _
  rw [spec, hd, map_sub, map_ofNat, map_add, map_pow, gen, inv_power ht, map_sub, map_ofNat, trace]

private theorem character {a b x : ZMod ℓ} {h : ℕ} (hh : q*h = ℓ-1)
    (ha : a ≠ 0) (he : a = b*x^q) : a^h = b^h := by
  have hx : x ≠ 0 := by
    intro hx
    exact ha (by rw [he,hx,zero_pow hq.out.ne_zero,mul_zero])
  rw [he,mul_pow,← pow_mul,hh,ZMod.pow_card_sub_one_eq_one hx,mul_one]

omit hp in
private theorem impossible {equal : Bool} {s : Fin n → ZMod ℓ} (ok : Checks p q k ℓ equal s)
    {a b z' : ZMod ℓ} (hab : IsCoprime a b) (hs : (p : ZMod ℓ)^2*(a+b)^2 = z'^q)
    (power : ∀ i, ∃ y : ZMod ℓ, (p : ZMod ℓ)^(2*k)*((a+b)^2-(2-s i)*(a*b)) =
      twist equal (2-s i)*y^q) : False := by
  obtain ⟨away,_,hh,traces,finite,infty⟩ := ok
  let h := (ℓ-1)/q
  let d := fun i => 2 - s i
  let D := fun i => twist equal (d i)
  let P := (p : ZMod ℓ)^(2*k)
  by_cases zero : a+b = 0
  · have nab : a*b ≠ 0 := by
      intro h
      rcases mul_eq_zero.mp h with ha | hb
      · simp [ha] at zero
        exact hab.ne_zero_or_ne_zero.elim (· ha) (· zero)
      · simp [hb] at zero
        exact hab.ne_zero_or_ne_zero.elim (· zero) (· hb)
    let A := -(P*(a*b))
    have nA : A ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ away) nab)
    have same (i : Fin n) : (A*d i)^h = (D i)^h := by
      obtain ⟨y,hy⟩ := power i
      rw [zero,zero_pow (by decide : 2 ≠ 0)] at hy
      have nd : d i ≠ 0 := sub_ne_zero.mpr (traces i).1.symm
      apply character hh (mul_ne_zero nA nd) (x := y)
      rw [← show P*(0-d i*(a*b)) = D i*y^q from hy]
      dsimp [A]
      ring
    obtain ⟨i,j,hij⟩ := infty
    apply hij
    change (d i*D j)^h = (d j*D i)^h
    rw [mul_pow,mul_pow,←same j,←same i,mul_pow,mul_pow]
    ring
  · let x := a/(a+b)
    let t := x*(1-x)
    obtain ⟨i,nz,bad⟩ := finite x
    obtain ⟨y,hy⟩ := power i
    let N := P*(1-d i*t)
    have ns : (p : ZMod ℓ)^2*(a+b)^2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ away) (pow_ne_zero _ zero)
    have hn : N*z'^q ≠ 0 := mul_ne_zero nz (hs ▸ ns)
    have eq : N*z'^q = ((p : ZMod ℓ)^2*D i)*y^q := by
      have ht : t*(a+b)^2 = a*b := by
        dsimp [t,x]
        field_simp
        ring
      rw [← hs,mul_assoc ((p : ZMod ℓ)^2) (D i),
        ← show P*((a+b)^2-d i*(a*b)) = D i*y^q from hy]
      dsimp [N]
      linear_combination -(p : ZMod ℓ)^2 * P * d i * ht
    exact bad ((character hh hn rfl).symm.trans (character hh hn eq))

include hz in
/-- A finite certificate proves the obstruction demanded by the ramified
slope theorem. The number of real specializations is arbitrary. -/
theorem ramified {equal : Bool} {s : Fin n → ZMod ℓ}
    (hk : (p-1)*k+1 = q*m) (ok : Checks p q k ℓ equal s) :
    RamifiedSieve hz q (twist equal (delta hz)) := by
  refine ⟨k,m,hk,?_⟩
  rintro a b u hab hs ⟨y,hy⟩
  apply impossible ok (a := (a : ZMod ℓ)) (b := (b : ZMod ℓ))
    (z' := ((p : ZMod ℓ)*u)^2) hab.intCast
  · have e : (p:ℤ)*(a+b) = ((p:ℤ)*u)^q := by
      rw [hs,← mul_assoc,← pow_succ',Nat.sub_add_cancel hq.out.one_le,mul_pow]
    have e' := congrArg (Int.castRingHom (ZMod ℓ)) e
    simp only [map_mul,map_add,map_pow,Int.coe_castRingHom,Int.cast_natCast] at e'
    rw [← mul_pow,e',← pow_mul,← pow_mul,Nat.mul_comm q]
  · intro i
    obtain ⟨φ,hφ⟩ := place hz ok.1 ok.2.1 (s i) (ok.2.2.2.1 i).1 (ok.2.2.2.1 i).2
    refine ⟨φ y,?_⟩
    have h := congrArg φ hy
    cases equal <;> simpa only [quadratic,twist,Bool.false_eq_true,ite_false,ite_true,
      map_pow,map_add,map_sub,map_mul,map_natCast,map_intCast,map_ofNat,map_one,hφ] using h

include hz in
theorem axis {s : Fin n → ZMod ℓ} (hk : (p-1)*k+1 = q*m) (ok : Checks p q k ℓ false s) :
    RamifiedSieve hz q 1 :=
  ramified hz hk ok

include hz in
theorem equal {s : Fin n → ZMod ℓ} (hk : (p-1)*k+1 = q*m) (ok : Checks p q k ℓ true s) :
    RamifiedSieve hz q (4-delta hz) :=
  ramified hz hk ok

#print axioms ramified
#print axioms axis
#print axioms equal

end
end Proofs.Beal.VariableRamifiedSieve
