module

public import Proofs.Beal.Variable1379Torsion
public import Proofs.Beal.Variable1379Witness
import Mathlib.Tactic

/-! # The involution on the tame field fixing the 197th roots

Composing complex conjugation with J gives the automorphism inverting
the seventh roots. Its restriction to K acts on the ideal witness.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Involution

open NumberField Variable1379Field
open scoped Variable1379Field
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

local instance cm : IsCMField E :=
  IsCyclotomicExtension.Rat.isCMField E (S := {1379}) ⟨1379,rfl,by decide⟩

abbrev cc := (IsCMField.complexConj E).toRingEquiv
def ρ := cc * J

theorem commute (a b : E ≃+* E) : a * b = b * a := by
  let f : Gal(E/ℚ) := a.toRatAlgEquiv
  let g : Gal(E/ℚ) := b.toRatAlgEquiv
  have he : f*g = g*f := by
    apply (IsCyclotomicExtension.Rat.galEquivZMod 1379 E).injective
    rw [map_mul,map_mul,mul_comm]
  exact congrArg AlgEquiv.toRingEquiv he

theorem square : ρ^2 = 1 := by
  have hc : cc^2 = 1 := by
    rw [sq]
    exact RingEquiv.ext (IsCMField.complexConj_apply_apply E)
  rw [ρ,Commute.mul_pow (show Commute cc J from commute cc J),
    hc,VariableConductorGenerator.j_sq E h,one_mul]

def run (x : K) : K :=
  ⟨ρ x, (mem_base _).mpr (by
    change (σ.toRingEquiv * ρ) x.val = _
    rw [commute]
    exact congrArg ρ ((mem_base _).mp x.property))⟩

theorem twice (x : K) : run (run x) = x := by
  apply Subtype.ext
  change (ρ*ρ) x.val = _
  rw [←sq,square]
  rfl

def s : K ≃+* K where
  toFun := run
  invFun := run
  left_inv := twice
  right_inv := twice
  map_mul' a b := Subtype.ext (map_mul ρ (a:E) (b:E))
  map_add' a b := Subtype.ext (map_add ρ (a:E) (b:E))

theorem s_square : s^2 = 1 := by rw [sq]; exact RingEquiv.ext twice
theorem fix (x : K) (he : IsCMField.complexConj E (J (x:E)) = (x:E)) : s x = x :=
  Subtype.ext he

abbrev t := RingOfIntegers.mapRingEquiv s
abbrev emb := algebraMap (𝓞 K) (𝓞 E)
abbrev j := RingOfIntegers.mapRingEquiv J

theorem lift (x : 𝓞 K) (hx : J (algebraMap K E (x:K)) = algebraMap K E (x:K)) :
    emb (t x) = Variable1379Torsion.c (emb x) ∧ j (emb x) = emb x ∧ j (emb (t x)) = emb (t x) := by
  refine ⟨?_,?_,?_⟩
  · apply RingOfIntegers.coe_injective
    exact congrArg cc hx
  · exact RingOfIntegers.coe_injective hx
  · apply RingOfIntegers.coe_injective
    change (J*ρ) (algebraMap K E (x:K)) = ρ (algebraMap K E (x:K))
    rw [commute]
    exact congrArg ρ hx

#print axioms s_square
#print axioms lift
end
end Proofs.Beal.Variable1379Involution
