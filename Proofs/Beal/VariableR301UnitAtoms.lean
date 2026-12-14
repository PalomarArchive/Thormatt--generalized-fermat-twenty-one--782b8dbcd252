module

public import Proofs.Beal.VariableR301UnitReal
import Mathlib.Tactic

/-! # The two field coordinates of each lifted row

X=zⁱξ and Y=−zʲξᵐ. The real factors of 1+u are obtained by
dividing 1−u² by 1−u. The remaining monomial corrections are
−mh/2 and h/2 on the two coordinates, in units of the character
of ξ, where h is the exponent of the automorphism on ξ.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitAtoms
open VariableR301Admissible (z ξ hz hξ)
open VariableR301UnitAction
open VariableR301UnitAnchor VariableR301UnitReal VariableSplitSymbolCoordinate
open VariableR301Boundary VariableR301CubicData VariableR301UnitTarget
local notation "E" => VariableOrbitUnits.E 301
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1600000

def pull (F : Plane) (d : Δ) (x : Atom) : R :=
  F (sign7 d.1 * (x.1:S)) ((d.2:R) * (x.2:R))

def U (f : Atom → R) (r : Row) : R :=
  let (i,j,m,_) := r
  f (i,1) - (f (2*(i+j),2*(m+1)) - f (i+j,m+1))

def V (f : Atom → R) (r : Row) : R :=
  let (i,j,m,_) := r
  f (2*j,2*m) - f (j,m) - (f (2*(i+j),2*(m+1)) - f (i+j,m+1))

variable {φ : E → R} (h : Functional φ) (d : Δ)

theorem preserves (d : Δ) {x : E} (hx : x ≠ 0) : b d x ≠ 0 :=
  (map_ne_zero_iff _ (b d).injective).mpr hx

include h in
theorem mono (i m : ℕ) :
    φ (b d (z^i * ξ^m)) = (d.2:R)*m*φ ξ := by
  rw [W_action,monomial h]

theorem minus (φ : E → R) (d : Δ) (i m : ℕ) :
    φ (b d (1-z^i * ξ^m)) = pull (real φ) d (i,m) + (d.2:R)*m*φ ξ / 2 := by
  rw [map_sub,map_one,W_action,pull,real,sub_add_cancel]

include h in
theorem plus (i m : ℕ) (hi : ¬7 ∣ i) :
    φ (b d (1+z^i * ξ^m)) = pull (real φ) d (2*i,2*m) - pull (real φ) d (i,m) +
       (d.2:R)*m*φ ξ / 2 := by
  have db : 1-z^(2*i)*ξ^(2*m) = (1+z^i * ξ^m)*(1-z^i * ξ^m) := by
    rw [mul_comm 2 i,mul_comm 2 m,pow_mul z,pow_mul ξ]
    ring
  have p := minus φ d (2*i) (2*m)
  rw [db,map_mul,h.2 _ _ (preserves d (plus_ne _ _ hi))
    (preserves d (minus_ne _ _ hi)),minus φ d i m] at p
  push_cast at p
  have : (2:R) ≠ 0 := by decide
  field_simp at p ⊢
  linear_combination p

include h in
theorem first (i j m c : ℕ) (hi : ¬7 ∣ i) (hij : ¬7 ∣ i+j) :
    φ (b d (A i j m)) =
      U (pull (real φ) d) (i,j,m,c) - (d.2:R)*m*φ ξ / 2 := by
  have n := minus_ne i 1 hi
  rw [pow_one] at n
  have mm := minus φ d i 1
  rw [pow_one] at mm
  rw [A,map_div₀,VariableR301UnitReal.div h (preserves d n)
    (preserves d (plus_ne _ _ hij)),mm,plus h d _ _ hij,U]
  push_cast
  ring

include h in
theorem second (i j m c : ℕ) (hj : ¬7 ∣ j) (hij : ¬7 ∣ i+j) :
    φ (b d (1-A i j m)) =
      V (pull (real φ) d) (i,j,m,c) + (d.2:R)*φ ξ / 2 := by
  have nz : z^i*ξ ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz.ne_zero (by decide)))
    (hξ.ne_zero (by decide))
  have mm := mono h d i 1
  rw [pow_one] at mm
  rw [complement i j m hij,map_div₀,VariableR301UnitReal.div h
    (preserves d (mul_ne_zero nz (plus_ne _ _ hj)))
    (preserves d (plus_ne _ _ hij)),map_mul,h.2 _ _
    (preserves d nz) (preserves d (plus_ne _ _ hj)),
    mm,plus h d _ _ hj,plus h d _ _ hij,V]
  push_cast
  have : (2:R) ≠ 0 := by decide
  field_simp
  ring

#print axioms plus
#print axioms first
#print axioms second
end
end Proofs.Beal.VariableR301UnitAtoms
