module

public import Proofs.Beal.VariableOrbitAdmissible
public import Proofs.Beal.VariableOrbitUnits
import Mathlib.Tactic

/-! # The three branches and their inverted representatives at conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301Admissible
open NumberField VariableCover VariableCusp VariableOrbitUnits VariableOrbitSevenVirtual
open VariableSplitTameSign (Virtual Good)
open VariableExclusion (powerClass Admissible)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

local notation "K" => E 301
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Odd 43) := ⟨by decide⟩
local instance : IsCyclotomicExtension {7*43} ℚ K :=
  CyclotomicField.isCyclotomicExtension 301 ℚ

def z : K := generator 301 ^ 43
def ξ : K := generator 301 ^ 7
def disc : K := 2-(z+z⁻¹)
def β (br : Branch) : K := br.scale 7 43 disc * ((1+z)/(1-z))

theorem hz : IsPrimitiveRoot z 7 := (generator_primitive 301).pow (by decide) (by decide)
theorem hξ : IsPrimitiveRoot ξ 43 := (generator_primitive 301).pow (by decide) (by decide)

theorem minus_ne : 1-z ≠ 0 := sub_ne_zero.mpr (hz.ne_one (by decide)).symm

theorem plus_ne : 1+z ≠ 0 := by
  intro h
  have neg : z = -1 := by linear_combination h
  have e := hz.pow_eq_one
  norm_num [neg] at e

theorem disc_ne : disc ≠ 0 := by
  have h : z ≠ 0 := hz.ne_zero (by decide)
  have e : (1-z)^2 = -z*disc := by
    rw [disc,neg_mul,mul_sub,mul_add,mul_inv_cancel₀ h]
    ring
  intro eq
  exact pow_ne_zero 2 minus_ne (by rw [e,eq,mul_zero])

theorem ne (br : Branch) : β br ≠ 0 := by
  have h2 : (2:K) ≠ 0 := by norm_num
  have h7 : ((7:ℕ):K) ≠ 0 := by norm_num
  apply mul_ne_zero _ (div_ne_zero plus_ne minus_ne)
  cases br with
  | axis => exact div_ne_zero (pow_ne_zero _ disc_ne) h2
  | unramified => exact div_ne_zero (pow_ne_zero _ h7) h2
  | ramified => exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7)

def η (br : Branch) : Kˣ := Units.mk0 (((2*β br)⁻¹)^2)
  (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero two_ne_zero (ne br))))

variable {j : K ≃+* K} (hj : j (generator 301) = generator 301 ^ 216)
include hj

theorem involutive : Function.Involutive j := by
  have e : (j.trans j).toRingHom.toRatAlgHom = AlgHom.id ℚ K := by
    apply ((generator_primitive 301).powerBasis ℚ).algHom_ext
    rw [(generator_primitive 301).powerBasis_gen ℚ]
    change j (j (generator 301)) = generator 301
    rw [hj,map_pow,hj,←pow_mul]
    exact (pow_eq_pow_of_modEq (by decide : 216*216 ≡ 1 [MOD 301])
      (generator_primitive 301).pow_eq_one).trans (pow_one _)
  exact fun a => DFunLike.congr_fun e a

theorem fix : j ξ=ξ := by
  rw [ξ,map_pow,hj,←pow_mul]
  exact pow_eq_pow_of_modEq (by decide : 216*7 ≡ 7 [MOD 301]) (generator_primitive 301).pow_eq_one

theorem jz : j z=z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [z,map_pow,hj,←pow_mul,←pow_add]
  exact (generator_primitive 301).pow_eq_one_iff_dvd _ |>.mpr (by decide)

theorem jb (br : Branch) : j (β br) = -β br := by
  have e : j disc=disc := by rw [disc,map_sub,map_ofNat,map_add,map_inv₀,jz hj,inv_inv,add_comm]
  have h : j (br.scale 7 43 disc)=br.scale 7 43 disc := by
    cases br <;> simp only [Branch.scale,map_mul,map_pow,map_ofNat,map_natCast,map_div₀,e]
  rw [β,map_mul,h,map_div₀,map_add,map_sub,map_one,jz hj,←mul_neg]
  congr 1
  have nz : z ≠ 0 := hz.ne_zero (by decide)
  have nn : 1-z⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa using (show z ≠ 1 from hz.ne_one (by decide)))
  rw [←neg_div,div_eq_div_iff nn minus_ne]
  linear_combination -2 * (mul_inv_cancel₀ nz)

theorem representative (br : Branch) {x : PowerClasses 43 K}
    (h : VariableSplitTameCriterion.Admissible 43 (β br) j.toRingHom x) :
    ∃ y : Kˣ, Admissible 43 j y ∧ powerClass 43 y=x :=
  VariableOrbitAdmissible.representative (by decide) hz hξ j (involutive hj) (fix hj) br h

omit hj

theorem tame_fixed {σ : K →+* K} (hs : σ (generator 301)=generator 301^218)
    (br : Branch) : σ (β br)=β br := by
  have f : σ z=z := by
    rw [z,map_pow,hs,←pow_mul]
    exact pow_eq_pow_of_modEq (by decide : 218*43 ≡ 43 [MOD 301]) (generator_primitive 301).pow_eq_one
  change σ (beta 7 43 z br) = beta 7 43 z br
  rw [map_beta,f]

variable {L : Type*} [Field L] [NumberField L] [Algebra K L]
local notation "i" => algebraMap K L

theorem virtual_away (br : Branch) {x : PowerClasses 43 L}
    (h : Virtual 43 (2*i (β br)) x) {y : Lˣ} (eq : powerClass 43 y=x) : Away 7 43 y := by
  change Virtual 43 (2*i (beta 7 43 z br)) x at h
  rw [map_beta] at h
  exact away (by decide) (hz.map_of_injective (i).injective) br h eq

theorem center (br : Branch) {J : L →+* L} (sign : J (i (β br)) = -i (β br))
    {v : Lˣ} (hv : (v:L)=((2*i (β br))⁻¹)^2) {x : PowerClasses 43 L}
    (h : Good 43 (i (β br)) J (powerClass 43 v) x) :
    ∃ k : ℤ, VariableSplitTameCriterion.Admissible 43 (i (β br)) J (x / powerClass 43 v ^ k) :=
  VariableOrbitAdmissible.center sign hv h

#print axioms ne
#print axioms involutive
#print axioms jb
#print axioms representative
#print axioms tame_fixed
#print axioms virtual_away
#print axioms center

end
end Proofs.Beal.VariableR301Admissible
