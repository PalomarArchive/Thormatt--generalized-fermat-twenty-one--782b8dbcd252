module

public import Proofs.Beal.VariableOrbitJacobiLog
import Mathlib.Tactic

/-! # A local obstruction to representing a virtual number by a unit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiClass
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableOrbitUnits VariableOrbitJacobi VariableOrbitJacobiLog
open VariableOrbitLocalMap TrivSqZeroExt
variable {N q : ℕ} [NeZero N] [IsCMField (E N)] [Fact q.Prime]

theorem ratio (u : U N) : ∃ k : ℕ, (u:O N)^2 = gen N^k * (starO N u)^2 := by
  let v := IsCMField.unitsComplexConj (E N) u
  let w := IsCMField.unitsMulComplexConjInv (E N) u
  have hw : w ^ NumberField.Units.torsionOrder (E N) = 1 := pow_card_eq_one'
  have h : w ^ (2*N) = 1 := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n:=N)] at hw
    split at hw
    · rw [mul_comm,pow_mul,hw,one_pow]
    · exact hw
  have pow : ((u * v⁻¹)^2 : U N)^N = 1 := by
    rw [←pow_mul]
    exact congrArg Subtype.val h
  obtain ⟨k, _, hk⟩ := (primitive N).eq_pow_of_pow_eq_one
    (show (((u * v⁻¹)^2 : U N) : O N)^N = 1 by rw [← Units.val_pow_eq_pow_val,pow,Units.val_one])
  refine ⟨k,?_⟩
  rw [hk]
  change ((u:O N)^2) = _ * (v:O N)^2
  rw [←Units.val_pow_eq_pow_val,←Units.val_pow_eq_pow_val,←Units.val_mul,←mul_pow,
    mul_assoc,inv_mul_cancel,mul_one]

theorem power_log (z : D q) : Log (z^q) 0 := by
  rw [Log,snd_pow,nsmul_eq_mul,mul_zero]
  rw [←map_natCast (algebraMap (ZMod q) (B q)),ZMod.natCast_self,map_zero,zero_mul]

theorem unique {x z : D q} {k l : B q} (inv : x*z=1) (h : Log x k) (g : Log x l) :
    k = l := by
  have hh : x.fst*z.fst=1 := by rw [←fst_mul,inv,fst_one]
  rw [←one_mul k,←one_mul l,←hh,mul_comm x.fst,mul_assoc,mul_assoc,← h,← g]

theorem cast (n : ℕ) (c : ZMod q) (h : (n:ZMod q)=c) :
    ((n:D q).fst = algebraMap (ZMod q) (B q) c) := by rw [fst_natCast,←h,map_natCast]

omit [IsCMField (E N)] in
theorem modq (f : O N →+* D q) {x : O N} (h : (q:O N) ∣ x) : f x = 0 := by
  obtain ⟨z,rfl⟩ := h
  have hz : (q:D q)=0 := by
    apply TrivSqZeroExt.ext
    · rw [cast q 0 (ZMod.natCast_self q),map_zero,fst_zero]
    · rw [snd_natCast,snd_zero]
  rw [map_mul,map_natCast,hz,zero_mul]

variable {z : ZMod q} (f : O N →+* D q) (hf : f (gen N) = y z) {r : O N}
  (anti_local : f r * f (starO N r) = 1)
  (test : B q →ₗ[ZMod q] ZMod q) (ht : test (T q-1) = 0)
  (detect : ∃ l : B q, Log (f r) l ∧ (2:ℕ) • ((2:ℕ) • test l) ≠ 0)

include hf anti_local ht detect

theorem local_nonunit (u : U N) (x : O N) : ¬ (q:O N) ∣ r - (u:O N)*x^q := by
  intro h
  have e1 := modq f h
  rw [map_sub,map_mul,map_pow,sub_eq_zero] at e1
  have h2 : (q:O N) ∣ starO N (r - (u:O N)*x^q) := by
    simpa only [map_natCast] using map_dvd (starO N) h
  have e2 := modq f h2
  rw [map_sub,map_mul,map_pow,map_sub,map_mul,map_pow,sub_eq_zero] at e2
  obtain ⟨k,hk⟩ := ratio u
  apply_fun f at hk
  rw [map_pow,map_mul,map_pow,hf,map_pow] at hk
  let b := f (starO N x)^q
  let v := f (starO N u)
  have unit : f r * (v * b) = 1 := by rw [← show f (starO N r) = v*b from e2,anti_local]
  have eq : (f r ^ 2 * b)^2 = (y z)^k * ((f x)^q)^2 := by
    calc
      _ = (f (u:O N))^2 * ((f x)^q)^2 * (f r * b)^2 := by
        conv_lhs => rw [sq (f r),e1]
        rw [e1]
        ring
      _ = (y z)^k * ((f x)^q)^2 * (f r * (v*b))^2 := by
        rw [hk]; unfold v; ring
      _ = _ := by rw [unit,one_pow,mul_one]
  have inv : (f r ^ 2 * b)^2 * (v * f (starO N r))^2 = 1 := by
    rw [←mul_pow,show f r ^ 2 * b * (v * f (starO N r)) =
      (f r * (v*b)) * (f r * f (starO N r)) by ring, unit,anti_local,one_mul,one_pow]
  obtain ⟨l,hl,he⟩ := detect
  have hy : Log (y z) (T q-1) := y_snd z
  have left := ((hl.pow 2).mul (power_log (f (starO N x)))).pow 2
  have right := (hy.pow k).mul ((power_log (f x)).pow 2)
  rw [←eq] at right
  have bad := congrArg test (unique inv left right)
  simp only [←nsmul_eq_mul,map_nsmul,ht,smul_zero,add_zero] at bad
  exact he bad

theorem nonprincipal {I : Ideal (O N)} (h : Ideal.span {r} = I^q) : ¬ I.IsPrincipal := by
  rintro ⟨x,hx⟩
  rw [hx,Ideal.span_singleton_pow] at h
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
  exact local_nonunit f hf anti_local test ht detect u x
    (by rw [mul_comm,hu,sub_self]; exact dvd_zero _)

#print axioms local_nonunit
#print axioms nonprincipal

end
end Proofs.Beal.VariableOrbitJacobiClass
