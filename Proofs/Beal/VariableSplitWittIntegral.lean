module

public import Proofs.Beal.VariableSplitWittJet
public import Proofs.Beal.VariableR203Reduction
public import Proofs.Beal.VariableSplitThirdTruncated
import Mathlib.Tactic

/-! # Reduction of integral representatives under a Witt embedding -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittIntegral
open VariableR203OrbitUnits VariableWitt VariableAmbient VariableIntegral
open VariableSplitWittJet
open VariableLocalMatrix (Truncated scalar scalar_injective)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {L : Type*} [Field L] [Finite L] [CharP L 29] (f : E →+* T 29 L)

theorem integral (x : O) : IsIntegral (W 29 L) (f (x:E)) := by
  apply IsIntegral.map_of_comp_eq (Int.castRingHom (W 29 L)) f _ x.property
  exact RingHom.ext_int _ _

def integer : O →+* order 29 L :=
  (f.comp (algebraMap O E)).codRestrict (order 29 L) (fun x => integral_in_order 29 L (integral f x))

def red : O →+* Truncated 29 L := (reduce 29 L).comp (integer f)

theorem red_gen {a : L} (h : f generator = Z 29 a * (ξ 29 L)^25) :
    red f gen = point a := by
  have e : integer f gen = zOrder 29 a * xiOrder 29 L ^ 25 := by
    apply Subtype.ext
    change f generator = (zOrder 29 a : T 29 L) * (xiOrder 29 L : T 29 L)^25
    rw [xi_val,z_val,h]
  rw [red,RingHom.comp_apply,e,map_mul,map_pow,reduce_z,reduce_xi]
  rfl

/-- After reducing, a 29th power is constant. Frobenius is idempotent
on the global image and injective on constants, so fixes this one. -/
theorem congruent {x : O} {y : T 29 L} (hy : f (x:E) = y^29) :
    red f (x-x^29) = 0 := by
  have hi : IsIntegral (W 29 L) y :=
    IsIntegral.of_pow (by decide : 0 < 29) (hy ▸ integral f x)
  let b : order 29 L := ⟨y,integral_in_order 29 L hi⟩
  have e : integer f x = b^29 := by
    apply Subtype.ext
    exact hy
  obtain ⟨a,ha⟩ := VariableSplitThirdTruncated.constant (reduce 29 L b)
  have hx : red f x = scalar 29 a := by rw [red,RingHom.comp_apply,e,map_pow,ha]
  have h := VariableR203Reduction.frobenius_fixed (red f) x
  rw [hx,←map_pow,←map_pow] at h
  have eq : a^29 = a := (frobenius L 29).injective (scalar_injective h)
  rw [map_sub,map_pow,hx,←map_pow,eq,sub_self]

#print axioms red_gen
#print axioms congruent

end
end Proofs.Beal.VariableSplitWittIntegral
