module

public import Proofs.Beal.VariableWildConstant
public import Proofs.Beal.VariableCoefficientSieve
import all Proofs.Beal.VariableFrobenius
import all Proofs.Beal.VariableSlope
import Proofs.Beal.VariableSlopeSieve
import Mathlib.Tactic

/-! # A scalar or a finite residue obstruction on the positive diagonal

First clear a constant word by p^(2r). If p is 1 modulo q² this
does not affect the logarithm. The rational units ab and 4ab are then
both qth powers modulo q². Alternatively, one may exclude every possible
r separately using the equal-slope sieve with index r+1.
-/

@[expose] public section
namespace Proofs.Beal.VariableWildPositive
open NumberField VariableRealFactor VariableUnits
open VariableFrobenius (sigma frobenius_mod)
open VariableSlope (red quotient)
open VariableRamifiedSieve (Checks)

set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

def Test (p q : ℕ) : Prop :=
  (q^2 ∣ p-1 ∧ (4:ZMod (q^2))^(q-1) ≠ 1) ∨
    ∀ k < q, ∃ (ℓ n : ℕ) (hℓ : Fact ℓ.Prime) (s : Fin n → ZMod ℓ),
      @Checks p q (k+1) ℓ hℓ true n s

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z p)
variable {a b u : ℤ}

private theorem incompatible (hl : 2 < q) (test : (4:ZMod (q^2))^(q-1) ≠ 1)
    (hab : IsCoprime a b) (hs : a+b=u^q) (ha : (q:ℤ) ∣ a-b)
    (hr : (q:ℤ)^2 ∣ (a*b)^q - a*b) : False := by
  have hs' : (q:ℤ)^2 ∣ (u^2)^q - 4*(a*b) := by
    rw [pow_right_comm,←hs,show (a+b)^2-4*(a*b) = (a-b)^2 by ring]
    exact pow_dvd_pow_of_dvd ha 2
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,
    sub_eq_zero] at hr
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,
    Int.cast_mul,Int.cast_ofNat,sub_eq_zero] at hs'
  have h4 : red q (4:ZMod (q^2)) ≠ 0 := by
    rw [show (4:ZMod (q^2)) = 2*2 by norm_num,map_mul]
    exact mul_ne_zero (VariableSlope.two_red hl) (VariableSlope.two_red hl)
  have hab' : red q ((a*b : ℤ) : ZMod (q^2)) ≠ 0 := by
    rw [map_intCast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have prime := Nat.prime_iff_prime_int.mp hq.out
    apply prime.not_isUnit
    rcases prime.dvd_or_dvd h with hx|hy
    · exact hab.isUnit_of_dvd' hx ((dvd_sub_right hx).mp ha)
    · exact hab.isUnit_of_dvd' ((dvd_sub_left hy).mp ha) hy
  exact test (quotient hab' h4 hr.symm hs'.symm)

include hz in
omit hq in
private theorem descend {r : ℤ} (hd : (q:𝓞 K)^2 ∣ (r:𝓞 K)) : (q:ℤ)^2 ∣ r := by
  let B := hz.integralPowerBasis
  have dim : 0 < B.dim := by
    rw [show B.dim = Nat.totient p from hz.integralPowerBasis_dim]
    exact Nat.totient_pos.mpr hp.out.pos
  let i : Fin B.dim := ⟨0,dim⟩
  have one : B.basis i = 1 := by rw [B.basis_eq_pow,show i.val=0 from rfl,pow_zero]
  obtain ⟨x,hx⟩ := hd
  have eq : r • B.basis i = ((q:ℤ)^2) • x := by
    simpa only [one,zsmul_eq_mul,mul_one,Int.cast_pow,Int.cast_natCast] using hx
  have h := congrArg B.basis.repr eq
  rw [map_smul,map_smul,B.basis.repr_self] at h
  have hi := DFunLike.congr_fun h i
  simp at hi
  exact ⟨_,hi⟩

include hz in
theorem fixed (lt : q < p) {r : ℤ} {y : 𝓞 K}
    (h : (q:𝓞 K)^2 ∣ y^q - (r:𝓞 K)) : (q:ℤ)^2 ∣ r^q - r := by
  let σ := sigma hz lt
  have hf : (q:𝓞 K) ∣ y^q - σ y := frobenius_mod hz lt y
  have hσ : (q:𝓞 K)^2 ∣ (σ y)^q - (r:𝓞 K) := by
    simpa only [map_pow,map_natCast,map_sub,map_intCast] using map_dvd σ h
  have hq' : (q:𝓞 K) ∣ σ y - (r:𝓞 K) := by
    convert dvd_sub ((dvd_pow_self _ (by decide : 2≠0)).trans h) hf using 1
    ring
  have hq2 := VariableSlope.lift_power (q:=q) hq'
  apply descend hz
  rw [Int.cast_sub,Int.cast_pow]
  convert dvd_sub hσ hq2 using 1
  ring

variable [IsCMField K] {k : ZMod q} {w : O K}

theorem positive (hl : 2 < q) (hd : q ∣ p-1) (test : Test p q)
    (hab : IsCoprime a b) (hs : a+b=u^q) (ha : (q:ℤ)^2 ∣ a-b)
    (eq : quadratic hz a b = (4-delta hz) * (unitWord hz (fun _ => k):O K) * w^q) :
    False := by
  obtain ⟨r,hr,v,hv⟩ := VariableWildConstant.clear hz hl hd k
  rcases test with ⟨hd2,scalarTest⟩|sieve
  · have hq' := (dvd_pow_self _ (by decide : 2≠0)).trans ha
    apply incompatible hl scalarTest hab hs hq'
    let U := (unitWord hz (fun _ => k):O K)
    have scalar : (q:O K)^2 ∣ U*w^q - ((a*b:ℤ):O K) := by
      apply (VariableSlopeSieve.equal_unit hz (VariableWildConstant.odd_conductor hl hd)).dvd_mul_left.mp
      have hq'' := map_dvd (Int.castRingHom (O K)) hq'
      simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_natCast] at hq''
      rw [mul_sub,←mul_assoc,←show quadratic hz a b = (4-delta hz)*U*w^q from eq,
        quadratic,Int.cast_mul]
      convert pow_dvd_pow_of_dvd hq'' 2 using 1
      ring
    have hscale : (q:O K)^2 ∣ (p:O K)^(2*r)-1 := by
      refine Dvd.dvd.trans ?_ (sub_one_dvd_pow_sub_one _ _)
      have h := map_dvd (Nat.castRingHom (O K)) hd2
      simpa only [Nat.coe_castRingHom,Nat.cast_pow,Nat.cast_sub hp.out.one_le,Nat.cast_one] using h
    have hg : (q:O K)^2 ∣ (v*w)^q - ((a*b:ℤ):O K) := by
      rw [mul_pow,←hv]
      change (q:O K)^2 ∣ (p:O K)^(2*r)*U*w^q - _
      convert dvd_add (dvd_mul_of_dvd_left hscale (U*w^q)) scalar using 1
      ring
    have lt : q < p := by
      have ho := hp.out.one_lt
      have le := Nat.le_of_dvd (show 0 < p-1 by omega) hd
      omega
    apply fixed hz lt (y:=embed K (v*w))
    simpa only [map_pow,map_natCast,map_sub,map_intCast] using map_dvd (embed K) hg
  · obtain ⟨ℓ,n,hℓ,s,ok⟩ := sieve r hr
    apply VariableCoefficientSieve.exclude hz ok hab hs
    refine ⟨v*w,?_⟩
    rw [eq,mul_pow,←hv]
    ring

#print axioms fixed
#print axioms positive
end Proofs.Beal.VariableWildPositive
