module

public import Proofs.Beal.VariableR203Principal
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-! # Injectivity of restriction on the classes fixed by root inversion

If a lift of root inversion commutes with the relative Galois group,
a 29th root and its conjugate have invariant product. This removes
the inflation ambiguity in the second Kummer step.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitInflation
open VariableCover VariableDetection VariableLocalization
open VariableExclusion (powerClass)
open VariableKernel (classes_exponent)
noncomputable section
set_option maxHeartbeats 900000

variable {E L : Type*} [Field E] [Field L] [Algebra E L]

abbrev act {F : Type*} [Field F] (s : F ≃+* F) := powerMap 29 s.toRingHom

abbrev res (E L : Type*) [Field E] [Field L] [Algebra E L] :=
  powerMap 29 (algebraMap E L)

abbrev extUnit (E L : Type*) [Field E] [Field L] [Algebra E L] :=
  Units.map (algebraMap E L).toMonoidHom

theorem component (s : E ≃+* E) (x : Eˣ) :
    act s (powerClass 29 x) = powerClass 29 (Units.map s.toMonoidHom x) := rfl

theorem onto {F : Type*} [Field F] (c : PowerClasses 29 F) :
    ∃ x : Fˣ, powerClass 29 x = c := QuotientGroup.mk'_surjective _ c

theorem extend {s : E ≃+* E} {S : L ≃+* L}
    (ex : ∀ x, S (algebraMap E L x) = algebraMap E L (s x)) (a : PowerClasses 29 E) :
    act S (res E L a) = res E L (act s a) := by
  obtain ⟨x,rfl⟩ := onto a
  change powerClass 29 (Units.map S.toMonoidHom (extUnit E L x)) =
    powerClass 29 (extUnit E L (Units.map s.toMonoidHom x))
  exact congrArg _ (Units.ext (ex (x:E)))

theorem involution (s : E ≃+* E) (hs : Function.Involutive s)
    (a : PowerClasses 29 E) : act s (act s a) = a := by
  obtain ⟨x,rfl⟩ := onto a
  rw [component,component]
  exact congrArg _ (Units.ext (hs (x:E)))

theorem commute (s t : E ≃+* E) (hc : Function.Commute s t)
    (a : PowerClasses 29 E) : act s (act t a) = act t (act s a) := by
  obtain ⟨x,rfl⟩ := onto a
  rw [component,component,component,component]
  exact congrArg _ (Units.ext (hc (x:E)))

theorem halves {F : Type*} [Field F] (x : PowerClasses 29 F) :
    (x*x)^15 = x := by
  rw [←sq,←pow_mul,pow_eq_pow_of_modEq (by decide : 2*15 ≡ 1 [MOD 29])
    (classes_exponent x),pow_one]

theorem inverse_root {ξ : L} (hξ : IsPrimitiveRoot ξ 29)
    {H : L ≃+* L} (hi : H ξ = ξ⁻¹) {a : L} (ha : a^29 = 1) :
    H a = a⁻¹ := by
  obtain ⟨k,_,rfl⟩ := hξ.eq_pow_of_pow_eq_one ha
  rw [map_pow,hi,inv_pow]

variable [FiniteDimensional E L] [IsGalois E L]

theorem injective_fixed {s : E ≃+* E} {S : L ≃+* L}
    (ex : ∀ x, S (algebraMap E L x) = algebraMap E L (s x))
    (hc : ∀ (g : Gal(L/E)) (x : L), S (g x) = g (S x))
    {ξ : L} (hξ : IsPrimitiveRoot ξ 29) (hi : S ξ = ξ⁻¹)
    {a : PowerClasses 29 E} (fix : act s a = a) (triv : res E L a = 1) :
    a = 1 := by
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,hy⟩ := (trivial_iff 29 (extUnit E L x)).mp triv
  change algebraMap E L (x:E) = y^29 at hy
  have ny : y ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 29 ≠ 0)] at hy
    exact x.ne_zero ((algebraMap E L).map_eq_zero_iff.mp hy)
  have invariant (g : Gal(L/E)) : g (y*S y) = y*S y := by
    have ratio : (g y/y)^29 = 1 := by
      rw [div_pow,←map_pow,←hy,g.commutes,div_self ((map_ne_zero_iff _ (algebraMap E L).injective).mpr x.ne_zero)]
    have inv := inverse_root hξ hi ratio
    rw [map_div₀,hc,inv_div] at inv
    rw [map_mul,mul_comm (g y)]
    exact ((div_eq_div_iff ((map_ne_zero_iff S S.injective).mpr ny) ((map_ne_zero_iff g g.injective).mpr ny)).mp inv)
  obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp
    ((IsGalois.mem_bot_iff_fixed _).mpr invariant)
  have e : powerClass 29 x * act s (powerClass 29 x) = 1 := by
    rw [component,←map_mul,trivial_iff]
    refine ⟨z,?_⟩
    apply (algebraMap E L).injective
    change algebraMap E L ((x:E)*s (x:E)) = _
    rw [map_mul,←ex,hy,map_pow,map_pow,hz,mul_pow]
  rw [fix] at e
  rw [←halves (powerClass 29 x),e,one_pow]

#print axioms extend
#print axioms inverse_root
#print axioms injective_fixed
end
end Proofs.Beal.VariableSplitInflation
