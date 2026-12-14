module

public import Proofs.Beal.Variable755Ideal
public import Proofs.Beal.Variable755Symbols
import Mathlib.Tactic

/-! # Two independent elements of order five in the tame class group

The image of the two explicit classes has order 25. Its elements are
inverted by s, and the extensions of those elements are fixed by J.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Lower

open NumberField VariableClassAction Variable755Field Variable755Witness
open Variable755Involution (s t lift)
open Variable755Ideal (twist dependence)
open Variable755Power (ratio)
open scoped Variable755Field
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

abbrev G := ClassGroup (𝓞 K)
abbrev V := Multiplicative (ZMod 5 × ZMod 5)

private def words {x y : G} (hx : x^5=1) (hy : y^5=1) : V →* G where
  toFun p := x^p.toAdd.1.val * y^p.toAdd.2.val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul,Prod.fst_add,Prod.snd_add,ZMod.val_add]
    rw [←pow_eq_pow_mod _ hx, ←pow_eq_pow_mod _ hy,pow_add,pow_add,mul_mul_mul_comm]

private theorem subgroup {x y : G} (hx : x^5=1) (hy : y^5=1)
    (sx : action K s x = x⁻¹) (sy : action K s y = y⁻¹)
    (jx : ratio K E J x = 1) (jy : ratio K E J y = 1)
    (free : ∀ m n : ℕ, x^m*y^n=1 → 5∣m ∧ 5∣n) :
    ∃ H : Subgroup G, Nat.card H = 25 ∧ H ≤ (ratio K E J).ker ∧
      ∀ z ∈ H, action K s z = z⁻¹ := by
  let f := words hx hy
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro p hp
    obtain ⟨l,r⟩ := free p.toAdd.1.val p.toAdd.2.val hp
    apply Multiplicative.toAdd.injective
    exact Prod.ext (ZMod.val_injective _ (Nat.eq_zero_of_dvd_of_lt l p.toAdd.1.val_lt))
      (ZMod.val_injective _ (Nat.eq_zero_of_dvd_of_lt r p.toAdd.2.val_lt))
  refine ⟨f.range,?_,?_,?_⟩
  · refine (Nat.card_congr (Equiv.ofInjective f inj)).symm.trans ?_
    change Nat.card (ZMod 5 × ZMod 5) = 25
    rw [Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]
  · rintro _ ⟨p,rfl⟩
    change ratio K E J (x^p.toAdd.1.val * y^p.toAdd.2.val) = 1
    rw [map_mul,map_pow,map_pow,jx,jy,one_pow,one_pow,mul_one]
  · rintro _ ⟨p,rfl⟩
    change action K s (x^p.toAdd.1.val * y^p.toAdd.2.val) =
      (x^p.toAdd.1.val * y^p.toAdd.2.val)⁻¹
    rw [map_mul,map_pow,map_pow,sx,sy,inv_pow,inv_pow,mul_inv]

theorem lower :
    ∃ H : Subgroup G, Nat.card H = 25 ∧ H ≤ (ratio K E J).ker ∧
      ∀ z ∈ H, action K s z = z⁻¹ := by
  obtain ⟨A,hA,ka,sa,ja⟩ := twist alpha fixed_a
  obtain ⟨B,hB,kb,sb,jb⟩ := twist beta fixed_b
  refine subgroup ka kb sa sb ja jb ?_
  intro m n hn
  obtain ⟨e,z,eq⟩ := dependence hA hB hn
  exact Variable755Symbols.independent (t α) (t β) (lift α fixed_a).1 (lift β fixed_b).1 eq

theorem divides : 25 ∣ classNumber K := by
  obtain ⟨H,hH,_⟩ := lower
  rw [←hH]
  have h := H.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α:=G)] at h
  exact h

#print axioms lower
#print axioms divides
end
end Proofs.Beal.Variable755Lower
