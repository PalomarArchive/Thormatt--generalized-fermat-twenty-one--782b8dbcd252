module

public import Proofs.Beal.FortyOneStable
import Mathlib.Tactic

/-! # No nontrivial rotation-fixed classes on the nonsplit cyclic cover

If a class is fixed by rotation, integral multipliers compare an ideal
with its rotate. Their norms differ by a constant. Cancelling common
branch factors and reducing at the quadratic branch shows that a constant
rescaling makes their residues equal. The cyclic sum then supplies a nonzero
multiplier turning the original ideal into a stable ideal.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneFixed

open Polynomial FortyOneCover FortyOneCyclic FortyOneStable
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] (d r : k) (hr : IsPrimitiveRoot r 7)
local notation "ι" => algebraMap k[X] (Cover d)
local notation "rot" => scaleHom d r hr.pow_eq_one
local notation "turn" => turnIdeal d r hr
local notation "D" => AdjoinRoot (branchPoly d)
local notation "F" => algebraMap k D
local notation "N" => Algebra.norm k[X] (S := Cover d)
local notation "res" => residue d

variable [Fact (Irreducible (branchPoly d))]

include hr in
/-- The quadratic branch field contains no new seventh roots of constants. -/
theorem root_constant {z : D} {c : k} (nc : c ≠ 0) (hz : z^7 = F c) :
    ∃ t : k, t^7 = c ∧ F t = z := by
  have dim : Module.finrank k D = 2 := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis (Fact.out : Irreducible (branchPoly d)).ne_zero),
      AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C _
  let b := Algebra.norm k z
  have hb : b^7 = c^2 := by
    have eq := congrArg (Algebra.norm k) hz
    rw [map_pow, Algebra.norm_algebraMap, dim] at eq
    exact eq
  let u := b^4 / c
  have hu : u^7 = c := by
    rw [show u = b^4 / c from rfl, div_pow, pow_right_comm, hb, ← pow_mul]
    exact div_eq_iff (pow_ne_zero _ nc) |>.mpr (pow_succ' c 7)
  have hq : (z / F u)^7 = 1 := by
    rw [div_pow, hz, ← map_pow, hu, div_self (map_ne_zero F |>.mpr nc)]
  obtain ⟨n, _, hn⟩ := (hr.map_of_injective (F).injective).eq_pow_of_pow_eq_one hq
  have un : F u ≠ 0 := fun h => (map_ne_zero F |>.mpr nc)
    (by rw [← hu, map_pow, h, zero_pow (by decide)])
  refine ⟨r^n*u, ?_, ?_⟩
  · rw [mul_pow, pow_right_comm, hr.pow_eq_one, hu, one_pow, one_mul]
  · rw [map_mul, map_pow, hn, div_mul_cancel₀ _ un]

local instance : Module.Free k[X] (Cover d) := Module.Free.of_basis (basis d).basis
local instance : Module.Finite k[X] (Cover d) := (basis d).finite
variable [IsDedekindDomain (Cover d)]

omit [Fact (Irreducible (branchPoly d))] in
private theorem norm_ratio (I : Ideal (Cover d)) (ni : I ≠ ⊥)
    {a b : Cover d} (eq : Ideal.span {a} * turn I = Ideal.span {b} * I) :
    ∃ c : k, c ≠ 0 ∧ N a = C c * N b := by
  have h := congrArg (Ideal.relNorm k[X]) eq
  change Ideal.relNorm k[X] (Ideal.span {a} * I.map (rotation d r hr.pow_eq_one)) = _ at h
  rw [map_mul, map_mul, Ideal.relNorm_map_algEquiv, Ideal.relNorm_singleton,
    Ideal.relNorm_singleton, Algebra.intNorm_eq_norm] at h
  have nz : Ideal.relNorm k[X] I ≠ ⊥ := Ideal.relNorm_eq_bot_iff.not.mpr ni
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (mul_right_cancel₀ nz h.symm)
  obtain ⟨c, hc, eu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨c, hc.ne_zero, ?_⟩
  rw [mul_comm, eu]
  exact hu.symm

/-- Remove a common branch factor as often as necessary. Normalization
then gives equal norms and the same nonzero branch value. -/
private theorem normalized (I : Ideal (Cover d)) (ni : I ≠ ⊥)
    (a b : Cover d) (na : a ≠ 0) (nb : b ≠ 0)
    (eq : Ideal.span {a} * turn I = Ideal.span {b} * I) :
    ∃ u v : Cover d, Ideal.span {u} * turn I = Ideal.span {v} * I ∧
      N u = N v ∧ res u = res v ∧ res u ≠ 0 := by
  generalize hn : (N a).natDegree = n
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    obtain ⟨c, nc, h⟩ := norm_ratio d r hr I ni eq
    have residue_norm (z : Cover d) :
        AdjoinRoot.mk (branchPoly d) (N z) = res z ^ 7 :=
      specialize_norm _ AdjoinRoot.mk_self z
    have hres : res a ^ 7 = F c * res b ^ 7 := by
      rw [← residue_norm, ← residue_norm, h, map_mul, AdjoinRoot.mk_C]
      rfl
    have nfc := (map_ne_zero F).mpr nc
    by_cases az : res a = 0
    · have bz : res b = 0 := by
        rw [az, zero_pow (by decide), eq_comm, mul_eq_zero, or_iff_right nfc,
          pow_eq_zero_iff (by decide : 7 ≠ 0)] at hres
        exact hres
      obtain ⟨a', ha⟩ := (residue_eq_zero d a).mp az
      obtain ⟨b', hb⟩ := (residue_eq_zero d b).mp bz
      have nz : a' ≠ 0 := fun e => na (by rw [ha, e, mul_zero])
      have nw : b' ≠ 0 := fun e => nb (by rw [hb, e, mul_zero])
      rw [ha, hb, ← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_mul_span_singleton, mul_assoc, mul_assoc] at eq
      have nx : Ideal.span {x d} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (x_ne_zero d)
      rw [ha, map_mul, norm_x, natDegree_mul (Fact.out : Irreducible (branchPoly d)).ne_zero
        (Algebra.norm_ne_zero_iff.mpr nz), show (branchPoly d).natDegree = 2 from
          natDegree_X_pow_sub_C _] at hn
      exact ih _ (by omega) a' b' nz nw (mul_left_cancel₀ nx eq) rfl
    · have bz : res b ≠ 0 := fun e => (pow_ne_zero 7 az)
        (by rw [hres, e, zero_pow (by decide), mul_zero])
      have quotient : (res a / res b)^7 = F c := by
        rw [div_pow, hres, mul_div_cancel_right₀ _ (pow_ne_zero 7 bz)]
      obtain ⟨t, ht, tv⟩ := root_constant d r hr nc quotient
      have nt : t ≠ 0 := fun e => nc (by rw [← ht, e, zero_pow (by decide)])
      have unit : IsUnit (constMap d t) := (isUnit_iff_ne_zero.mpr nt).map (constMap d)
      refine ⟨a, constMap d t * b, ?_, ?_, ?_, az⟩
      · rw [Ideal.span_singleton_mul_left_unit unit, eq]
      · have dim : Module.finrank k[X] (Cover d) = 7 := (basis d).finrank.trans (cover_degree d)
        rw [h, map_mul, constMap, RingHom.comp_apply, Algebra.norm_algebraMap,
          dim, ← map_pow, ht]
      · rw [map_mul, residue_const, tv, div_mul_cancel₀ _ bz]

private theorem cyclic_sum {u v : Cover d} (h : N u = N v) (e : res u = res v)
    (n : res u ≠ 0) : ∃ m : Cover d, m ≠ 0 ∧ v * rot m = u * m := by
  let f := (rot).toRingHom
  let m := mixed f v u
  have orbit_eq : orbit f v = orbit f u := by
    change orbit rot v = orbit rot u
    rw [← element_orbit d r hr, ← element_orbit d r hr, h]
  have period : f (f (f (f (f (f (f u)))))) = u := by
    change (rot^7) u = u
    rw [order_seven d r hr]
    rfl
  refine ⟨m, ?_, mixed_identity f v u orbit_eq period⟩
  have same (z : Cover d) : res (f z) = res z := residue_turn d r hr z
  have value : res m = 7 * (res u)^7 := by
    simp only [m, mixed, orbit, map_add, map_mul, same, ← e]
    ring
  intro zero
  have seven : (7 : D) ≠ 0 := (hr.map_of_injective (F).injective).neZero'.out
  exact (mul_ne_zero seven (pow_ne_zero _ n))
    (by rw [← value, zero, map_zero])

/-- A fixed class has a representative fixed as an integral ideal. -/
theorem stable_representative (P : ClassGroup (Cover d))
    (fixed : rotateClass r hr.pow_eq_one P = P) :
    ∃ I : (Ideal (Cover d))⁰, ClassGroup.mk0 I = P ∧ turn I.val = I.val := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective P
  rw [rotateClass, ClassGroup.map_mk0 (rotation d r hr.pow_eq_one).toRingHom
    (rotation d r hr.pow_eq_one).injective I] at fixed
  obtain ⟨a,b,na,nb,eq⟩ := ClassGroup.mk0_eq_mk0_iff.mp fixed
  obtain ⟨u,v,uv,h,e,n⟩ := normalized d r hr I.val (nonZeroDivisors.coe_ne_zero I) a b na nb eq
  obtain ⟨m,nm,hm⟩ := cyclic_sum d r hr h e n
  let M := ElevenKummerHom.principalIdeal m nm
  have pm : ClassGroup.mk0 M = 1 := (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨m,rfl⟩⟩
  refine ⟨M*I, by rw [map_mul, pm, one_mul], ?_⟩
  have nv : v ≠ 0 := fun h => n (by rw [e, h, map_zero])
  have pv : Ideal.span {v} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr nv
  change turn (Ideal.span {m} * I.val) = Ideal.span {m} * I.val
  apply mul_left_cancel₀ pv
  rw [map_mul, ideal_principal, ← mul_assoc, Ideal.span_singleton_mul_span_singleton,
    hm, ← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {u}), mul_assoc, uv]
  ac_rfl

/-- There is no nontrivial fixed class on the nonsplit curve. -/
theorem fixed_eq_one (P : ClassGroup (Cover d)) (h : rotateClass r hr.pow_eq_one P = P) :
    P = 1 := by
  obtain ⟨I, eq, stable⟩ := stable_representative d r hr P h
  rw [← eq]
  exact (ClassGroup.mk0_eq_one_iff _).mpr (stable_principal d r hr I.val stable)

theorem isogeny_injective :
    Function.Injective (fun P : ClassGroup (Cover d) => P / rotateClass r hr.pow_eq_one P) := by
  intro P Q eq
  apply div_eq_one.mp
  apply fixed_eq_one d r hr
  rw [_root_.map_div, div_eq_div_iff_mul_eq_mul]
  change P / rotateClass r hr.pow_eq_one P = Q / rotateClass r hr.pow_eq_one Q at eq
  rw [div_eq_div_iff_mul_eq_mul] at eq
  rw [mul_comm, eq]

#print axioms stable_representative
#print axioms fixed_eq_one
#print axioms isogeny_injective

end
end Proofs.Beal.FortyOneFixed
