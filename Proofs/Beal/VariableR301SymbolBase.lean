module

public import Proofs.Beal.VariableR301LiftWeights
import Mathlib.Tactic

/-! # The inverse cube of the tame action is the third Frobenius at two -/

@[expose] public section
namespace Proofs.Beal.VariableR301SymbolBase
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableOrbitUnits VariableR301GlobalField
open scoped Pointwise
local notation "A" => O 301
local notation "t" => tameGal

theorem cube (x : E 301) : (t ^ 3) x = t (t (t x)) := by
  rw [pow_succ',sq,AlgEquiv.mul_apply,AlgEquiv.mul_apply]

theorem cube_gen : (t ^ 3) • gen 301 = gen 301 ^ 113 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  change (t ^ 3) (generator 301) = generator 301 ^ 113
  have e : t (generator 301) = generator 301 ^ 218 := hs
  rw [cube,e,map_pow,e,map_pow,map_pow,e,←pow_mul,←pow_mul]
  exact pow_eq_pow_of_modEq (by decide : 218*218*218 ≡ 113 [MOD 301])
    (generator_primitive 301).pow_eq_one

theorem frobenius_two (Q : Ideal A) [Q.IsPrime] (h : (2:A) ∈ Q) (x : A) :
    (t ^ 3) • x ∈ Q ↔ x ∈ Q := by
  let f := Ideal.Quotient.mk Q
  let : CharP (A ⧸ Q) 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
    (by rw [←map_natCast f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h)
  let a := MulSemiringAction.toRingHom Gal(E 301/ℚ) A (t ^ 3)
  let F := iterateFrobenius (A ⧸ Q) 2 3
  have eq : (F.comp (f.comp a)).toIntAlgHom = f.toIntAlgHom := by
    apply (generator_primitive 301).integralPowerBasis.algHom_ext
    rw [(generator_primitive 301).integralPowerBasis_gen]
    change f ((t ^ 3) • gen 301)^8 = f (gen 301)
    rw [cube_gen,←map_pow,←pow_mul,show 113*8=301*3+1 by rfl,pow_succ,pow_mul,
      (primitive 301).pow_eq_one,one_pow,one_mul]
  have e : f ((t ^ 3) • x)^8 = f x := DFunLike.congr_fun eq x
  rw [←Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem (I:=Q) (a:=x)]
  change f _ = 0 ↔ f x = 0
  rw [←e,pow_eq_zero_iff (by decide : 8 ≠ 0)]

theorem inertia (Q : Ideal A) [hq : Q.IsPrime] (hm : (43:A) ∈ Q) (x : A) :
    (t ^ 3) • x ∈ Q ↔ x ∈ Q := by
  let f := Ideal.Quotient.mk Q
  let a := MulSemiringAction.toRingHom Gal(E 301/ℚ) A (t ^ 3)
  have e : f (gen 301 ^ 7) = 1 := by
    rw [←sub_eq_zero,←map_one f,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    have hd := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 43
      VariableR301Admissible.hξ
    rw [←show VariableR301Admissible.hξ.toInteger = gen 301 ^ 7 from RingOfIntegers.ext rfl]
    exact hq.mem_of_pow_mem _ (Q.mem_of_dvd hd.symm.dvd hm)
  have eq : (f.comp a).toIntAlgHom = f.toIntAlgHom := by
    apply (generator_primitive 301).integralPowerBasis.algHom_ext
    rw [(generator_primitive 301).integralPowerBasis_gen]
    change f ((t ^ 3) • gen 301) = f (gen 301)
    rw [cube_gen,show 113=7*16+1 by rfl,pow_succ,pow_mul,map_mul,map_pow,e,one_pow,one_mul]
  rw [←Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem (I:=Q) (a:=x)]
  exact (DFunLike.congr_fun eq x).symm ▸ Iff.rfl

#print axioms frobenius_two
#print axioms inertia

end
end Proofs.Beal.VariableR301SymbolBase
