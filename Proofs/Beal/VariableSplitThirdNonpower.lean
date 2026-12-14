module

public import Proofs.Beal.VariableSplitThirdLocal
public import Proofs.Beal.VariableSplitThirdResultant
import Mathlib.Tactic

/-! # The third graph character is not a local 29th power

The result holds for any primitive 29th root in the specified completion,
with no choice of generator for the tame action.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdNonpower
open VariableSplitPlacePrime VariableSplitPlaceOrder VariableSplitThirdLocal
open VariableSplitThirdData VariableSplitThirdPair Polynomial
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def N {S : Type*} [CommRing S] (w : S) : S :=
  resultant (poly w u₃) (poly w v₃ - 1) 14 13
def D {S : Type*} [CommRing S] (w : S) : S :=
  resultant (poly w u₃) (poly w v₃ + 1) 14 13

theorem map_N {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (w : S) :
    f (N w) = N (f w) := by
  unfold N
  rw [← resultant_map_map, Polynomial.map_sub, Polynomial.map_one,poly_map,poly_map]

theorem map_D {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (w : S) :
    f (D w) = D (f w) := by
  unfold D
  rw [← resultant_map_map, Polynomial.map_add, Polynomial.map_one,poly_map,poly_map]

theorem unit_of_inverse {x y : A} (hi : mk y * mk x = 1) : V (inc x) = 1 := by
  have h : mk (y*x) = mk 1 := by rw [map_mul,map_one,hi]
  have g : ord (inc 1) < 28 := by rw [map_one,ord.map_one];decide
  have d := same h g
  rw [map_one,ord.map_one,map_mul inc,ord.map_mul] at d
  apply (unit _).mp
  exact le_antisymm ((le_add_of_nonneg_left (nonneg y)).trans_eq d) (nonneg x)

theorem prevent {t x y : A} (ht : ord (inc t) = 1) (hi : mk y * mk x = 1)
    (hr : mk x = (1 + 11*mk t^26 + 2*mk t^27)*mk y) :
    inc x ≠ 0 ∧ inc y ≠ 0 ∧ ∀ z : K, z^29 ≠ inc x / inc y := by
  have hx := unit_of_inverse hi
  have hy := unit_of_inverse ((mul_comm _ _).trans hi)
  have xn : inc x ≠ 0 := by intro e; rw [e,map_zero] at hx;exact zero_ne_one hx
  have yn : inc y ≠ 0 := by intro e; rw [e,map_zero] at hy;exact zero_ne_one hy
  refine ⟨xn,yn,?_⟩
  intro z hz
  have vz : V z = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 29 ≠ 0)).mp
    rw [←map_pow V,hz,map_div₀,hx,hy,div_one]
  let a : A := ⟨z,vz.le⟩
  have h : a^29*y = x := by
    apply Subtype.ext
    change inc (a^29*y) = inc x
    rw [map_mul inc,map_pow inc]
    exact (eq_div_iff yn).mp hz
  have e := congrArg mk h
  rw [map_mul,map_pow,hr] at e
  have hy' : IsUnit (mk y) := isUnit_iff_exists_inv.mpr ⟨_,hi⟩
  exact nonpower ht a (hy'.mul_right_cancel e)

theorem obstruction (w : K) (hw : IsPrimitiveRoot w 29) :
    N w ≠ 0 ∧ D w ≠ 0 ∧ ∀ z : K, z^29 ≠ N w / D w := by
  let a := root w hw
  have ht : ord (inc (a-1)) = 1 := by
    rw [map_sub,map_one]
    exact depth_root w hw
  have hm : 1+mk (a-1) = mk a := by rw [map_sub,map_one];ring
  have hi := VariableSplitThirdResultant.inverse _ (nil ht)
  have hr := VariableSplitThirdResultant.ratio _ (nil ht)
  rw [hm] at hi hr
  have e := prevent (x:=N a) (y:=D a) ht
    (by rw [map_D,map_N];exact hi) (by rw [map_D,map_N];exact hr)
  rw [map_N,map_D] at e
  exact e

#print axioms unit_of_inverse
#print axioms prevent
#print axioms obstruction
end
end Proofs.Beal.VariableSplitThirdNonpower
