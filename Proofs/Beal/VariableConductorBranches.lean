module

public import Proofs.Beal.VariableConductorLine
public import Proofs.Beal.VariableCoefficientSieve
import all Proofs.Beal.VariableAwaySlope
import Mathlib.Tactic

/-! # Three branches when q divides the conductor degree

On an unramified axis the sum already supplies the needed local power.
On the positive diagonal 4ab is a local power, so clearing the scalar 1/4
specifies the conductor twist. On the ramified negative diagonal the
conductor line gives an exponent in the range from zero through q−1.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorBranches
open NumberField VariableRealFactor VariableConductorMatrix
open VariableConductorLine (at_power clear_at)
open VariableRamifiedSieve (Checks)
noncomputable section
set_option maxHeartbeats 900000

variable {p q k : ℕ} [hq : Fact q.Prime] {a b c u : ℤ}

/-- The positive diagonal always has a prescribed twist in the indicated
range. No nonvanishing assumption on the Fermat quotient of 2 is needed. -/
theorem equal_scale (hl : 2 < q) (hd : q ∣ p-1) (hnd : ¬ q^2 ∣ p-1) :
    ∃ k < q, (p:ZMod (q^2))^(2*k)*4^(q-1) = 1 := by
  have h2 : Nat.Coprime 2 q :=
    (hq.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hl)).symm
  have h4 : Nat.Coprime 4 q := h2.pow_left 2
  have hr : ¬ (q:ℤ) ∣ (4:ℤ)^(q-1) := by
    intro h
    have h' := (Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h
    exact hq.out.coprime_iff_not_dvd.mp h4.symm (by exact_mod_cast h')
  obtain ⟨k,lt,hk⟩ := VariableConductorLine.scalar hl hd hnd _ hr
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_pow,Int.cast_pow,Int.cast_pow,
    Int.cast_ofNat] at hk
  have hu := congrArg Units.val (ZMod.pow_totient (ZMod.unitOfCoprime 4 (h4.pow_right 2)))
  rw [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Nat.cast_ofNat,Units.val_one,
    Nat.totient_prime_pow hq.out (by decide),show 2-1=1 by decide,pow_one,
    Nat.mul_comm q (q-1),pow_mul] at hu
  exact ⟨k,lt,hk.trans hu⟩

/-- Clearing 1/4 suffices because 4ab equals the square of the sum
modulo q², and the square of the sum is a q-th power. -/
theorem equal_scalar (hl : 2 < q) (hk : (p:ZMod (q^2))^(2*k)*4^(q-1) = 1)
    (hs : a+b=u^q) (ha : (q:ℤ) ∣ a-b) :
    (q:ℤ)^2 ∣ (p:ℤ)^(2*k)*(a*b) - (a*b)^q := by
  have eq : (q:ℤ)^2 ∣ 4*(a*b) - (u^2)^q := by
    rw [pow_right_comm,←hs,show 4*(a*b)-(a+b)^2 = -(a-b)^2 by ring]
    exact dvd_neg.mpr (pow_dvd_pow_of_dvd ha 2)
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,
    Int.cast_mul,Int.cast_ofNat,Int.cast_pow] at eq
  let x := ((a*b:ℤ):ZMod (q^2))
  have stable : (4*x)^q = 4*x := by
    rw [show 4*x = _ from eq,VariableAwaySlope.stable]
  have h2 : IsUnit (2:ZMod (q^2)) := by
    rw [←Nat.cast_two]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hq.out (by decide : 0 < 2)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hl)
  have h4 : IsUnit (4:ZMod (q^2)) := by
    convert h2.mul h2 using 1
    norm_num
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_pow]
  change (p:ZMod (q^2))^(2*k)*x=x^q
  apply h4.mul_right_inj.mp
  calc
    4*((p:ZMod (q^2))^(2*k)*x) = (p:ZMod (q^2))^(2*k)*(4*x) := by ring
    _ = (p:ZMod (q^2))^(2*k)*(4*x)^q := by rw [stable]
    _ = 4*x^q := by
      rw [mul_pow,show (4:ZMod (q^2))^q=4^(q-1)*4 by
        rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le],←mul_assoc,←mul_assoc,hk,one_mul]

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] [hp : Fact p.Prime]
variable {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem axis_root (hpo : Odd p) (classes : NormClasses q K) (detect : Detection q K)
    (hab : IsCoprime a b) (he : a^p+b^p=c^q)
    (ram : ¬ (p:ℤ) ∣ a+b) (hs : a+b=u^q) (ha : (q:ℤ)^2 ∣ a*b) :
    ∃ y : O K, quadratic hz a b = y^q := by
  have hcop : IsCoprime (a+b) (a*b) := IsCoprime.mul_right
    (by simpa using hab.symm.mul_add_left_left 1) (by simpa using hab.add_mul_left_left 1)
  have hr : ¬ (q:ℤ) ∣ u^2 := by
    have prime := Nat.prime_iff_prime_int.mp hq.out
    intro h
    have hu : (q:ℤ) ∣ a+b := hs ▸ (prime.dvd_of_dvd_pow h).pow hq.out.ne_zero
    exact prime.not_isUnit (hcop.isUnit_of_dvd' hu ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha))
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=0) (.inl rfl) (by simp [ram])
  rw [pow_zero,one_mul] at hQ
  have congr : (q:O K)^2 ∣ (ε:O K)*w^q - ((u^2:ℤ):O K)^q := by
    rw [←hQ,←Int.cast_pow,pow_right_comm,←hs,quadratic,Int.cast_pow,Int.cast_add,
      sub_right_comm,sub_self,zero_sub]
    have ha' := map_dvd (Int.castRingHom (O K)) ha
    simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_mul,Int.cast_natCast] at ha'
    exact dvd_neg.mpr (dvd_mul_of_dvd_right ha' _)
  obtain ⟨v,rfl⟩ := at_power detect ε w (u^2) hr congr
  exact ⟨v*w,by rw [hQ,mul_pow,Units.val_pow_eq_pow_val]⟩

theorem equal_root (hpo : Odd p) (hl : 2 < q) (hd : q ∣ p-1)
    (classes : NormClasses q K) (detect : Detection q K)
    (hk : (p:ZMod (q^2))^(2*k)*4^(q-1) = 1)
    (hab : IsCoprime a b) (he : a^p+b^p=c^q)
    (ram : ¬ (p:ℤ) ∣ a+b) (hs : a+b=u^q) (ha : (q:ℤ) ∣ a-b) :
    ∃ y : O K, (p:O K)^(2*k)*quadratic hz a b = (4-delta hz)*y^q := by
  have hr : ¬ (q:ℤ) ∣ a*b := by
    intro h
    have prime := Nat.prime_iff_prime_int.mp hq.out
    apply prime.not_isUnit
    rcases prime.dvd_or_dvd h with ha'|hb'
    · exact hab.isUnit_of_dvd' ha' ((dvd_sub_right ha').mp ha)
    · exact hab.isUnit_of_dvd' ((dvd_sub_left hb').mp ha) hb'
  have congr : (q:O K)^2 ∣ quadratic hz a b - (4-delta hz)*((a*b:ℤ):O K) := by
    have ha' := map_dvd (Int.castRingHom (O K)) ha
    simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_natCast] at ha'
    rw [quadratic,Int.cast_mul]
    convert pow_dvd_pow_of_dvd ha' 2 using 1
    ring
  obtain ⟨v,hv⟩ := VariableSlopeSieve.equal_unit hz hpo
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=0) (.inl rfl) (by simp [ram])
  rw [pow_zero,one_mul] at hQ
  rw [← hv] at congr ⊢
  have h : (q:O K)^2 ∣ ((v⁻¹*ε : (O K)ˣ) : O K)*w^q - ((a*b:ℤ):O K) := by
    convert dvd_mul_of_dvd_right congr ((v⁻¹ : (O K)ˣ) : O K) using 1
    rw [Units.val_mul,mul_assoc,←hQ,mul_sub,← mul_assoc _ (v : O K),Units.inv_mul,one_mul]
  obtain ⟨y,hy⟩ := clear_at hz hd detect _ w (a*b) hr h (equal_scalar hl hk hs ha)
  refine ⟨y,?_⟩
  rw [←hy,hQ,Units.val_mul,mul_left_comm (v:O K),←mul_assoc (v:O K),←mul_assoc (v:O K),
    Units.mul_inv,one_mul]

/-- Pair the prescribed scale with the finite trace test at k+1. -/
theorem rule_out_equal [IsCyclotomicExtension {p} ℚ K] {ℓ n : ℕ} [Fact ℓ.Prime]
    {s : Fin n → ZMod ℓ} (hpo : Odd p) (hl : 2 < q) (hd : q ∣ p-1)
    (classes : NormClasses q K) (detect : Detection q K)
    (hk : (p:ZMod (q^2))^(2*k)*4^(q-1) = 1)
    (ok : Checks p q (k+1) ℓ true s)
    (hab : IsCoprime a b) (he : a^p+b^p=c^q)
    (ram : ¬ (p:ℤ) ∣ a+b) (hs : a+b=u^q) (ha : (q:ℤ) ∣ a-b) : False :=
  VariableCoefficientSieve.exclude hz ok hab hs
    (equal_root hz hpo hl hd classes detect hk hab he ram hs ha)

theorem ramified_root (hpo : Odd p) (cop : q.Coprime p) (hl : 2 < q)
    (hd : q ∣ p-1) (hnd : ¬ q^2 ∣ p-1) (classes : NormClasses q K) (detect : Detection q K)
    (hab : IsCoprime a b) (he : a^p+b^p=c^q)
    (ram : (p:ℤ) ∣ a+b) (ha : (q:ℤ) ∣ a+b) (hu : ¬ (q:ℤ) ∣ a*b) :
    ∃ k < q, ∃ y : O K, (p:O K)^(2*k)*quadratic hz a b = delta hz*y^q := by
  obtain ⟨ε,w,hQ⟩ := unit_representation hz hpo classes hab he (e:=1) (.inr rfl) (by simp [ram])
  rw [pow_one] at hQ
  have hcop : IsCoprime ((q:O K)^2) (delta hz) := by
    have h : IsCoprime (q:O K) (p:O K) := by
      simpa using cop.isCoprime.intCast (R := O K)
    exact h.pow.of_isCoprime_of_dvd_right (delta_dvd hz)
  have congr : (q:O K)^2 ∣ (ε:O K)*w^q - ((-(a*b):ℤ):O K) := by
    apply hcop.dvd_of_dvd_mul_left
    rw [mul_sub,←hQ,quadratic,Int.cast_neg,Int.cast_mul]
    have ha' := map_dvd (Int.castRingHom (O K)) ha
    simp only [Int.coe_castRingHom,Int.cast_add,Int.cast_natCast] at ha'
    convert pow_dvd_pow_of_dvd ha' 2 using 1
    ring
  obtain ⟨k,lt,_,y,hy⟩ := VariableConductorLine.clear hz hl hd hnd detect ε w (-(a*b))
    (by rwa [dvd_neg]) congr
  exact ⟨k,lt,y,by rw [hQ,mul_left_comm,hy]⟩

#print axioms equal_scale
#print axioms equal_scalar
#print axioms axis_root
#print axioms equal_root
#print axioms rule_out_equal
#print axioms ramified_root

end
end Proofs.Beal.VariableConductorBranches
