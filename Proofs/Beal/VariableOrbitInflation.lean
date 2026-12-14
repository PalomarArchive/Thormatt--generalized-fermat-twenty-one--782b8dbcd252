module

public import Proofs.Beal.VariableOrbitSymbolAction
public import Proofs.Beal.VariableOrbitAdmissible
import Mathlib.Tactic

/-! # Injectivity of restriction on classes fixed by root inversion at odd exponent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitInflation
open VariableCover VariableDetection VariableLocalization
open VariableOrbitSymbolAction (act component)
open VariableOrbitAdmissible (halves)
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {E L : Type*} [Field E] [Field L] [Algebra E L]

abbrev res (q : ℕ) (E L : Type*) [Field E] [Field L] [Algebra E L] :=
  powerMap q (algebraMap E L)

abbrev extUnit (E L : Type*) [Field E] [Field L] [Algebra E L] :=
  Units.map (algebraMap E L).toMonoidHom

variable {q : ℕ}

theorem onto {F : Type*} [Field F] (c : PowerClasses q F) :
    ∃ x : Fˣ, powerClass q x = c := QuotientGroup.mk'_surjective _ c

theorem extend {s : E ≃+* E} {S : L ≃+* L}
    (ex : ∀ x, S (algebraMap E L x) = algebraMap E L (s x)) (a : PowerClasses q E) :
    act q S (res q E L a) = res q E L (act q s a) := by
  obtain ⟨x,rfl⟩ := onto a
  change powerClass q (Units.map S.toMonoidHom (extUnit E L x)) =
    powerClass q (extUnit E L (Units.map s.toMonoidHom x))
  exact congrArg _ (Units.ext (ex (x:E)))

theorem involution (s : E ≃+* E) (hs : Function.Involutive s)
    (a : PowerClasses q E) : act q s (act q s a) = a := by
  obtain ⟨x,rfl⟩ := onto a
  rw [component,component]
  exact congrArg _ (Units.ext (hs (x:E)))

theorem commute (s t : E ≃+* E) (hc : Function.Commute s t)
    (a : PowerClasses q E) : act q s (act q t a) = act q t (act q s a) := by
  obtain ⟨x,rfl⟩ := onto a
  rw [component,component,component,component]
  exact congrArg _ (Units.ext (hc (x:E)))

theorem inverse_root [NeZero q] {ξ : L} (hξ : IsPrimitiveRoot ξ q)
    {H : L ≃+* L} (hi : H ξ = ξ⁻¹) {a : L} (ha : a^q = 1) :
    H a = a⁻¹ := by
  obtain ⟨k,_,rfl⟩ := hξ.eq_pow_of_pow_eq_one ha
  rw [map_pow,hi,inv_pow]

variable [FiniteDimensional E L] [IsGalois E L]

theorem injective_fixed [NeZero q] [Fact (Odd q)] {s : E ≃+* E} {S : L ≃+* L}
    (ex : ∀ x, S (algebraMap E L x) = algebraMap E L (s x))
    (hc : ∀ (g : Gal(L/E)) (x : L), S (g x) = g (S x))
    {ξ : L} (hξ : IsPrimitiveRoot ξ q) (hi : S ξ = ξ⁻¹)
    {a : PowerClasses q E} (fix : act q s a = a) (triv : res q E L a = 1) :
    a = 1 := by
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,hy⟩ := (trivial_iff q (extUnit E L x)).mp triv
  change algebraMap E L (x:E) = y^q at hy
  have ny : y ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne q)] at hy
    exact x.ne_zero ((algebraMap E L).map_eq_zero_iff.mp hy)
  have invariant (g : Gal(L/E)) : g (y*S y) = y*S y := by
    have ratio : (g y/y)^q = 1 := by
      rw [div_pow,←map_pow,←hy,g.commutes,div_self ((map_ne_zero_iff _ (algebraMap E L).injective).mpr x.ne_zero)]
    have inv := inverse_root hξ hi ratio
    rw [map_div₀,hc,inv_div] at inv
    rw [map_mul,mul_comm (g y)]
    exact ((div_eq_div_iff ((map_ne_zero_iff S S.injective).mpr ny) ((map_ne_zero_iff g g.injective).mpr ny)).mp inv)
  obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp
    ((IsGalois.mem_bot_iff_fixed _).mpr invariant)
  have e : powerClass q x * act q s (powerClass q x) = 1 := by
    rw [component,←map_mul,trivial_iff]
    refine ⟨z,?_⟩
    apply (algebraMap E L).injective
    change algebraMap E L ((x:E)*s (x:E)) = _
    rw [map_mul,←ex,hy,map_pow,map_pow,hz,mul_pow]
  rw [fix] at e
  rw [←halves (powerClass q x),e,one_pow]

#print axioms extend
#print axioms inverse_root
#print axioms injective_fixed
end
end Proofs.Beal.VariableOrbitInflation
