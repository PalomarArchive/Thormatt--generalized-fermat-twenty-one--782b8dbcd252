module

public import Proofs.Beal.Variable755Disk
public import Proofs.Beal.VariableConductorRoots
import Mathlib.Tactic

/-! # The three real disks when 25 divides the conductor degree

The scalar tests alone allow both conductor exponents on all disks.
Use the real digit to recover the exponent before applying the sieve.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Slope
open NumberField VariableUnits VariableRealFactor VariableSlope Variable755KernelData
open Variable755Disk (Basis recognize)
open scoped Variable755Field
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {151} ℚ K] {z : K} (hz : IsPrimitiveRoot z 151)

/-- Q is the chosen factor, times an exceptional word and a fifth power. -/
def Model (a b : ℤ) (H : O K) : Prop :=
  ∃ (k i j t : ZMod 5) (y : O K),
    quadratic hz a b = H * (unitWord hz (comb k i j t):O K)*y^5

variable {a b u c : ℤ} {e : ℕ}

private theorem not_both (hab : IsCoprime a b) (h : (5:ℤ)^2 ∣ a-b) : ¬(5:ℤ) ∣ a*b := by
  have hd := (dvd_pow_self (5:ℤ) (by decide : 2 ≠ 0)).trans h
  have prime : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  intro hd'
  apply prime.not_isUnit
  rcases prime.dvd_or_dvd hd' with ha|hb
  · exact hab.isUnit_of_dvd' ha ((dvd_sub_right ha).mp hd)
  · exact hab.isUnit_of_dvd' ((dvd_sub_left hb).mp hd) hb

private theorem axis (basis : Basis hz) (hab : IsCoprime a b) (he : e=0 ∨ e=1)
    (hs : a+b=(151:ℤ)^(4*e)*u^5)
    (ε : (O K)ˣ) (w : O K) (rep : quadratic hz a b = delta hz^e*((ε:O K)*w^5))
    (ha : (5:ℤ)^2 ∣ a*b) :
    e=0 ∧ ¬(5:ℤ) ∣ u ∧ Model hz a b 1 := by
  have hcop : IsCoprime (a+b) (a*b) := IsCoprime.mul_right
    (by simpa using hab.symm.mul_add_left_left 1) (by simpa using hab.add_mul_left_left 1)
  have hr : ¬(5:ℤ) ∣ a+b := by
    intro h
    exact (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).not_isUnit
      (hcop.isUnit_of_dvd' h ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha))
  have hu : ¬(5:ℤ) ∣ u := fun h => hr (by rw [hs]; exact dvd_mul_of_dvd_right (h.pow (by decide)) _)
  have hd : (5:O K)^2 ∣ delta hz^e*((ε:O K)*w^5) - delta hz^0*(((a+b)^2:ℤ):O K) := by
    rw [←rep,pow_zero,one_mul,quadratic,Int.cast_pow,Int.cast_add,sub_right_comm,sub_self,zero_sub]
    have ha' := map_dvd (Int.castRingHom (O K)) ha
    simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] at ha'
    exact dvd_neg.mpr (dvd_mul_of_dvd_right ha' _)
  have hr2 : ¬(5:ℤ) ∣ (a+b)^2 :=
    fun d => hr ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).dvd_of_dvd_pow d)
  obtain ⟨rfl,k,i,j,t,y,eq⟩ := recognize hz basis e 0 he (.inl rfl) ε w _ hr2 hd
  exact ⟨rfl,hu,k,i,j,t,y,by rw [rep,pow_zero,eq,one_mul,one_mul]⟩

private theorem positive (basis : Basis hz) (hab : IsCoprime a b) (he : e=0 ∨ e=1)
    (ε : (O K)ˣ) (w : O K) (rep : quadratic hz a b = delta hz^e*((ε:O K)*w^5))
    (ha : (5:ℤ)^2 ∣ a-b) :
    e=0 ∧ Model hz a b (4-delta hz) := by
  have hr := not_both hab ha
  have congr : (5:O K)^2 ∣ quadratic hz a b - (4-delta hz)*((a*b:ℤ):O K) := by
    have ha' := map_dvd (Int.castRingHom (O K)) ((dvd_pow_self (5:ℤ) (by decide : 2 ≠ 0)).trans ha)
    simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_ofNat] at ha'
    rw [quadratic,Int.cast_mul]
    convert pow_dvd_pow_of_dvd ha' 2 using 1
    ring
  obtain ⟨v,hv⟩ := VariableSlopeSieve.equal_unit hz (by decide)
  rw [←hv] at congr ⊢
  have scaled : (5:O K)^2 ∣ delta hz^e * (((v⁻¹*ε : (O K)ˣ):O K)*w^5) -
      delta hz^0*((a*b:ℤ):O K) := by
    convert dvd_mul_of_dvd_right congr ((v⁻¹ : (O K)ˣ):O K) using 1
    rw [rep,pow_zero,one_mul,Units.val_mul,mul_sub,←mul_assoc _ (v:O K),Units.inv_mul,one_mul]
    ring
  obtain ⟨h,k,i,j,t,y,eq⟩ := recognize hz basis e 0 he (.inl rfl) _ w _ hr scaled
  refine ⟨h,k,i,j,t,y,?_⟩
  rw [rep,h,pow_zero,one_mul,mul_assoc (v:O K),←eq,Units.val_mul,←mul_assoc,
    ←mul_assoc,Units.mul_inv,one_mul]

private theorem negative (basis : Basis hz) (he : e=0 ∨ e=1)
    (ε : (O K)ˣ) (w : O K) (rep : quadratic hz a b = delta hz^e*((ε:O K)*w^5))
    (ha : (5:ℤ)^2 ∣ a+b) (hn : ¬(5:ℤ) ∣ a*b) :
    e=1 ∧ Model hz a b (delta hz) := by
  have hd : (5:O K)^2 ∣ delta hz^e*((ε:O K)*w^5) - delta hz^1*((-(a*b):ℤ):O K) := by
    rw [←rep,pow_one,quadratic,Int.cast_neg,Int.cast_mul]
    have ha' := map_dvd (Int.castRingHom (O K)) ((dvd_pow_self (5:ℤ) (by decide : 2 ≠ 0)).trans ha)
    simp only [Int.coe_castRingHom,Int.cast_add,Int.cast_ofNat] at ha'
    convert pow_dvd_pow_of_dvd ha' 2 using 1
    ring
  obtain ⟨h,k,i,j,t,y,eq⟩ := recognize hz basis e 1 he (.inr rfl) ε w _ (by rwa [dvd_neg]) hd
  exact ⟨h,k,i,j,t,y,by rw [rep,h,pow_one,eq,mul_assoc]⟩

theorem trichotomy (basis : Basis hz) (classes : NormClasses 5 K) (hab : IsCoprime a b)
    (he : e=0 ∨ e=1) (heq : a^151+b^151=c^5) (hs : a+b=(151:ℤ)^(4*e)*u^5)
    (ram : e=1 ↔ (151:ℤ) ∣ a+b) (hf : crossDifference 5 (a:ZMod (5^2)) b = 0) :
    (e=0 ∧ (5:ℤ)^2 ∣ a*b ∧ ¬(5:ℤ) ∣ u ∧ Model hz a b 1) ∨
    (e=0 ∧ (5:ℤ)^2 ∣ a-b ∧ Model hz a b (4-delta hz)) ∨
    (e=1 ∧ (5:ℤ)^2 ∣ a+b ∧ (5:ℤ) ∣ u ∧ ¬(5:ℤ) ∣ a*b ∧ Model hz a b (delta hz)) := by
  obtain ⟨ε,w,rep⟩ := unit_representation hz (by decide) classes hab heq he ram
  rcases VariableScalarLift.integer_branches (by decide : 2<5) (by decide : ¬5 ∣ 151)
    hab he heq hs hf with ⟨_,d,_⟩|⟨d,_⟩|⟨_,d,_⟩|⟨d,u0,hn⟩
  · obtain ⟨h,rest⟩ := axis hz basis hab he hs ε w rep d
    exact .inl ⟨h,d,rest⟩
  · obtain ⟨h,rest⟩ := positive hz basis hab he ε w rep d
    exact .inr (.inl ⟨h,d,rest⟩)
  · obtain ⟨h,rest⟩ := axis hz basis hab he hs ε w rep d
    exact .inl ⟨h,d,rest⟩
  · obtain ⟨h,rest⟩ := negative hz basis he ε w rep d hn
    exact .inr (.inr ⟨h,d,u0,hn,rest⟩)

#print axioms trichotomy
end
end Proofs.Beal.Variable755Slope
