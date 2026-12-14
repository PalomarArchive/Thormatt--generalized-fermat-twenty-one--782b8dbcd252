module

public import Proofs.Beal.Variable1379Ideal
public import Proofs.Beal.Variable1379Symbols
import Mathlib.Tactic

/-! # An element of order seven in the tame class group

Its cyclic subgroup is inverted by s and extends to J-fixed classes.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Lower

open NumberField VariableClassAction Variable1379Field Variable1379Witness
open Variable1379Involution (s t lift)
open Variable1379Ideal (twist dependence)
open Variable755Power (ratio)
open scoped Variable1379Field
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

abbrev G := ClassGroup (𝓞 K)

theorem lower :
    ∃ H : Subgroup G, Nat.card H = 7 ∧ H ≤ (ratio K E J).ker ∧
      ∀ z ∈ H, action K s z = z⁻¹ := by
  obtain ⟨A,hA,ka,sa,ja⟩ := twist alpha fixed_a
  have ne : ClassGroup.mk0 A ≠ 1 := by
    intro one
    obtain ⟨e,z,eq⟩ := dependence hA one
    have hd := Variable1379Symbols.independent (t α) (lift α fixed_a).1
      (m:=1) (e:=e) (x:=z) (by rw [pow_one,eq])
    exact (by decide : ¬ 7 ∣ 1) hd
  refine ⟨Subgroup.zpowers (ClassGroup.mk0 A), ?_, ?_, ?_⟩
  · exact (Nat.card_zpowers _).trans (orderOf_eq_prime ka ne)
  · exact Subgroup.zpowers_le.mpr ja
  · rintro _ ⟨n,rfl⟩
    rw [map_zpow,sa,inv_zpow]

theorem divides : 7 ∣ classNumber K := by
  obtain ⟨H,hH,_⟩ := lower
  rw [←hH]
  have h := H.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α:=G)] at h
  exact h

#print axioms lower
#print axioms divides
end
end Proofs.Beal.Variable1379Lower
