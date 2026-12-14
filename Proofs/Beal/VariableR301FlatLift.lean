module

public import Proofs.Beal.VariableOrbitFlatLift
public import Proofs.Beal.VariableOrbitFlatLayers
public import Proofs.Beal.VariableR301Flat
public import Proofs.Beal.VariableR301GlobalField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # The centered units have depth 44 in the global integer ring

At ξ=1 the two sides of the centered product agree by a ↦ −a.
Flatness and interpolation therefore give depth 42. The tame automorphism
acts on the next layers by 1 and 3. The eigenvalues 37 and 32 differ from
both, so the general lifting theorem applies.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301FlatLift
open NumberField VariableOrbitUnits VariableR301Centered
open VariableR301GlobalField (σ hs)
open VariableOrbitLocalKernel (act cls)
open VariableDetection (asUnit)
open VariableExclusion (powerClass)
open scoped VariableR301Local
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

local notation "A" => O 301
local notation "g" => gen 301

abbrev π := w-1
private abbrev S := A ⧸ Ideal.span ({π} : Set A)
private abbrev φ : A →+* S := Ideal.Quotient.mk _
private abbrev s : A →+* A := (RingOfIntegers.mapRingEquiv σ).toRingHom

theorem ram : Associated (π^(43-1)) ((43:ℕ):A) := by
  have wr : hξ.toInteger = w := RingOfIntegers.ext rfl
  simpa only [π,wr,Nat.cast_ofNat] using
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 43 hξ

private theorem test (a : A) : φ a=0 ↔ π ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private theorem red : φ w = 1 := by
  have h : φ (w-1) = 0 := (test π).mpr (dvd_refl π)
  rwa [map_sub,map_one,sub_eq_zero] at h

private theorem red_power {k n : ℕ} (h : k = 7*n+1) : φ (g^k) = φ g := by
  rw [h,pow_succ,pow_mul,map_mul,map_pow,red,one_pow,one_mul]

private theorem fro (a : A) : π ∣ a^43-a := by
  have zq : (43:S)=0 := by
    rw [←map_ofNat φ,test]
    exact (dvd_pow_self _ (by decide : 43-1 ≠ 0)).trans ram.dvd
  let F : A →+* S := {
    toFun x := (φ x)^43
    map_zero' := by simp
    map_one' := by simp
    map_mul' x y := by simp [mul_pow]
    map_add' x y := by
      rw [map_add,add_pow_prime_eq (by decide : Nat.Prime 43),Nat.cast_ofNat,zq]
      simp }
  have h : F g * 1 = φ g * 1 := by
    change (φ g)^43 * 1 = _
    rw [←map_pow,red_power (n:=6) rfl]
  have e := VariableOrbitFlatLift.by_generator F φ 1 h a
  rw [mul_one,mul_one] at e
  rw [←test,map_sub,map_pow,sub_eq_zero]
  exact e

private theorem sg : s g = g^218 := RingOfIntegers.coe_injective hs

private theorem fixed (a : A) : π ∣ s a-a := by
  have h : φ.comp s g * 1 = φ g * 1 := by
    rw [RingHom.comp_apply,sg,red_power (n:=31) rfl]
  have e := VariableOrbitFlatLift.by_generator (φ.comp s) φ 1 h a
  rwa [RingHom.comp_apply,mul_one,mul_one,←sub_eq_zero,←map_sub,test] at e

private theorem rot : s π=π*(1+w+w^2) := by
  have h : s w = w^3 := by
    rw [w,map_pow,sg,←pow_mul,←pow_mul]
    exact pow_eq_pow_of_modEq (by decide) (primitive 301).pow_eq_one
  rw [π,map_sub,map_one,h]
  ring

private def α (i : Fin 6) : ZMod 43 := 4^(i.val+1)

private theorem prim (i : Fin 6) : IsPrimitiveRoot (α i) 7 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h : ∀ k : Fin 6, α k ^ 7 = 1 ∧ α k ≠ 1 := by decide +kernel
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (h i).1 (h i).2)

private theorem sum : ∀ k : Fin 7,
    ∑ i, (α i^(7-1))^k.val = (if k.val=0 then ((7:ℕ):ZMod 43) else 0) - 1 := by
  decide +kernel

variable {m : ℕ}

private theorem mirror (hm : Good m) : ∀ (i : Fin 6) (a : Fin 42),
    exponent m true (i.val+1) (a.val+1) =
      exponent m false (i.val+1) ((Fin.revPerm a).val+1) := by
  rcases hm with rfl|rfl <;> decide +kernel

theorem near (hm : Good m) : π ∣ (t m:A)-1 := by
  rw [←test,map_sub,map_one,sub_eq_zero]
  apply ((product_unit (exponent m false)).map φ).mul_left_inj.mp
  rw [←map_mul,clear,one_mul,map_product,map_product,red]
  apply Finset.prod_congr rfl
  intro i _
  apply Fintype.prod_equiv Fin.revPerm
  intro a
  rw [mirror hm,one_pow,one_pow]

theorem first (hm : Good m) : π^(43-1) ∣ (t m:A)-1 :=
  VariableOrbitFlatLift.first (show 301=7*43 by decide) (by decide) (by decide)
    37 (by decide) α prim sum ram.dvd (VariableR301Flat.flat hm) (near hm)

private theorem root_unit {u : U 301} (eq : cls 43 301 u=1) : ∃ v : A, (u:A)=v^43 := by
  change powerClass 43 (asUnit (E 301) u) = 1 at eq
  obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff _).mp eq
  change y^43 = asUnit (E 301) u at hy
  have h : (y:E 301)^43 = ((u:A) : E 301) := congrArg Units.val hy
  have hi : IsIntegral ℤ (y:E 301) :=
    IsIntegral.of_pow (by decide : 0<43) (h ▸ (u:A).property)
  exact ⟨⟨y,hi⟩,Subtype.ext h.symm⟩

private theorem eigen (hm : Good m) :
    ∃ v : A, s (t m:A) = (t m:A)^((3:ZMod 43)^m).val * v^43 := by
  let k := ((3:ZMod 43)^m).val
  have h : cls 43 301 (act σ (t m) / (t m)^k) = 1 := by
    rw [_root_.map_div,map_pow,div_eq_one]
    exact VariableR301Eigen.weight hm hs
  obtain ⟨v,hv⟩ := root_unit h
  refine ⟨v,?_⟩
  rw [←hv,←Units.val_pow_eq_pow_val,←Units.val_mul,mul_comm,div_mul_cancel]
  rfl

theorem congruent_one (hm : Good m) : (w-1)^44 ∣ (t m:A)-1 := by
  obtain ⟨v,hv⟩ := eigen hm
  have ne : π ≠ 0 := sub_ne_zero.mpr (hw.ne_one (by decide))
  have hp : π ∣ (1+w+w^2) - ((3:ℕ):A) := by
    rw [←test,map_sub,map_add,map_add,map_pow φ w 2,map_one,map_natCast,red]
    norm_num
  apply VariableOrbitFlatLayers.lift ram.dvd (by rw [π,sub_add_cancel,hw.pow_eq_one])
    ne fro fixed rot hp hv _ _ (first hm)
  all_goals rcases hm with rfl|rfl <;> decide

#print axioms first
#print axioms congruent_one
end
end Proofs.Beal.VariableR301FlatLift
