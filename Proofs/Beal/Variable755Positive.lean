module

public import Proofs.Beal.Variable755Constant
import all Proofs.Beal.VariableFrobenius
import Proofs.Beal.VariableSlopeSieve
import Mathlib.Tactic

/-! # The positive diagonal is impossible at conductor 151

The constant word becomes a fifth power after multiplication by a power
of 151. This multiplier is 1 modulo 25. A rational scalar congruent to
a fifth power in the cyclotomic ring modulo 25 is fixed by fifth powering
modulo 25, by the cyclotomic Frobenius congruence. On the positive
diagonal this applies to ab and to 4ab, although 4 is not fixed.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Positive
open NumberField VariableRealFactor VariableUnits Variable755KernelData
open VariableFrobenius (sigma frobenius_mod)
open scoped Variable755Constant

set_option maxHeartbeats 700000
set_option maxRecDepth 9000

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {151} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z 151)
variable {a b u : ℤ}

private theorem incompatible (hab : IsCoprime a b) (hs : a+b=u^5) (ha : (5:ℤ) ∣ a-b)
    (hr : (5:ℤ)^2 ∣ (a*b)^5 - a*b) : False := by
  have hs' : (5:ℤ)^2 ∣ (u^2)^5 - 4*(a*b) := by
    rw [pow_right_comm,←hs,show (a+b)^2-4*(a*b) = (a-b)^2 by ring]
    exact pow_dvd_pow_of_dvd ha 2
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr
    (show (25:ℤ) ∣ (a*b)^5-a*b from hr)
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr
    (show (25:ℤ) ∣ (u^2)^5-4*(a*b) from hs')
  rw [Int.cast_sub,Int.cast_pow,sub_eq_zero] at h1
  rw [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,sub_eq_zero] at h2
  have tab : ∀ x y : ZMod 25, x^5=x → y^5=4*x →
      ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) x = 0 := by decide +kernel
  have test := tab _ _ h1 h2
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at test
  have prime : Prime (5:ℤ) := by norm_num
  apply prime.not_isUnit
  rcases prime.dvd_or_dvd test with hx|hy
  · exact hab.isUnit_of_dvd' hx ((dvd_sub_right hx).mp ha)
  · exact hab.isUnit_of_dvd' ((dvd_sub_left hy).mp ha) hy

include hz in
private theorem descend {r : ℤ} (hd : (5:𝓞 K)^2 ∣ (r:𝓞 K)) : (5:ℤ)^2 ∣ r := by
  let B := hz.integralPowerBasis
  have dim : B.dim = 150 := by
    rw [show B.dim = Nat.totient 151 from hz.integralPowerBasis_dim]
    decide
  let i : Fin B.dim := ⟨0,by omega⟩
  have one : B.basis i = 1 := by rw [B.basis_eq_pow,show i.val=0 from rfl,pow_zero]
  obtain ⟨x,hx⟩ := hd
  have eq : r • B.basis i = ((5:ℤ)^2) • x := by
    simpa only [one,zsmul_eq_mul,mul_one,Int.cast_pow,Int.cast_ofNat] using hx
  have h := congrArg B.basis.repr eq
  rw [map_smul,map_smul,B.basis.repr_self] at h
  have hi := DFunLike.congr_fun h i
  simp at hi
  exact ⟨_,hi⟩

include hz in
theorem fixed {r : ℤ} {y : 𝓞 K} (h : (5:𝓞 K)^2 ∣ y^5 - (r:𝓞 K)) :
    (5:ℤ)^2 ∣ r^5 - r := by
  let σ := sigma hz (q:=5) (by decide)
  have hf : (5:𝓞 K) ∣ y^5 - σ y := frobenius_mod hz (q:=5) (by decide) y
  have hσ : (5:𝓞 K)^2 ∣ (σ y)^5 - (r:𝓞 K) := by
    simpa only [map_pow,map_ofNat,map_sub,map_intCast] using map_dvd σ h
  have h5 : (5:𝓞 K) ∣ σ y - (r:𝓞 K) := by
    convert dvd_sub ((dvd_pow_self _ (by decide : 2≠0)).trans h) hf using 1
    ring
  have h25 := VariableSlope.lift_power (q:=5) h5
  apply descend hz
  rw [Int.cast_sub,Int.cast_pow]
  convert dvd_sub hσ h25 using 1
  ring

variable [IsCMField K] {k : ZMod 5} {w : O K}

theorem positive (hab : IsCoprime a b) (hs : a+b=u^5) (ha : (5:ℤ)^2 ∣ a-b)
    (eq : quadratic hz a b = (4-delta hz) * (unitWord hz (comb k 0 0 0):O K) * w^5) :
    False := by
  have h5 := (dvd_pow_self _ (by decide : 2≠0)).trans ha
  apply incompatible hab hs h5
  let U := (unitWord hz (comb k 0 0 0):O K)
  have scalar : (5:O K)^2 ∣ U*w^5 - ((a*b:ℤ):O K) := by
    apply (VariableSlopeSieve.equal_unit hz (by decide)).dvd_mul_left.mp
    have h5' := map_dvd (Int.castRingHom (O K)) h5
    simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_ofNat] at h5'
    rw [mul_sub,←mul_assoc,←show quadratic hz a b = (4-delta hz)*U*w^5 from eq,
      quadratic,Int.cast_mul]
    convert pow_dvd_pow_of_dvd h5' 2 using 1
    ring
  obtain ⟨r,_,v,hv⟩ := Variable755Constant.clear hz k
  have h151 : (5:O K)^2 ∣ (151:O K)^(2*r)-1 := by
    refine Dvd.dvd.trans ?_ (sub_one_dvd_pow_sub_one _ _)
    exact ⟨6,by ring⟩
  have hg : (5:O K)^2 ∣ (v*w)^5 - ((a*b:ℤ):O K) := by
    rw [mul_pow,←hv]
    change (5:O K)^2 ∣ (151:O K)^(2*r)*U*w^5 - _
    convert dvd_add (dvd_mul_of_dvd_left h151 (U*w^5)) scalar using 1
    ring
  apply fixed hz (y:=embed K (v*w))
  simpa only [map_pow,map_ofNat,map_sub,map_intCast] using map_dvd (embed K) hg

#print axioms fixed
#print axioms positive
end Proofs.Beal.Variable755Positive
