module

public import Proofs.Beal.VariableR301Boundary
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Normalize the first exponent of an oriented exterior term

A mixed product has one odd and one even factor. Normalizing the first
nonzero exponent to one contributes its m-th power. The remaining
three indices can be read directly from the checked array.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitAnchor
open VariableR301Boundary VariableOrbitBoundaryPack
noncomputable section
set_option maxHeartbeats 1300000
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev R := ZMod 43
abbrev S := ZMod 7
abbrev Mixed := S → R → S → R → R

structure Parity (F : Mixed) : Prop where
  first : ∀ i a j b, F (-i) a j b = -F i a j b
  left : ∀ i a j b, F i (-a) j b = -F i a j b
  second : ∀ i a j b, F i a (-j) b = F i a j b
  right : ∀ i a j b, F i a j (-b) = F i a j b

variable (m : ℕ) (hm : VariableR301Centered.Good m)

def orbit (F : Mixed) (i : S) (a : R) (j : S) (b : R) :=
  ∑ h : Rˣ, (h:R)^(42-m) * F i (a*h) j (b*h)

def decode (F : Mixed) (n : ℕ) : R :=
  orbit m F (n/22/4:ℕ) 1 (n/22%4:ℕ) (n%22:ℕ)

def orient (F : Mixed) (x y : Atom) :=
  orbit m F x.1 x.2 y.1 y.2

variable {F : Mixed} (p : Parity F)

theorem read (F : Mixed) (i j k : ℕ) (hj : j < 4) (hk : k < 22) :
    decode m F (idx i j k) = orbit m F i 1 j k := by
  have a : idx i j k / 22 = i*4+j := by unfold idx; omega
  have b : idx i j k % 22 = k := by unfold idx; omega
  rw [decode,a,b,show (i*4+j)/4=i by omega,show (i*4+j)%4=j by omega]

include hm in
theorem change (F : Mixed) (i j : S) (a b : R) (ha : a ≠ 0) :
    orbit m F i a j b = a^m * orbit m F i 1 j (b*a^41) := by
  let r : Rˣ := Units.mk0 (a^41) (pow_ne_zero _ ha)
  have one : a^42 = 1 := ZMod.pow_card_sub_one_eq_one ha
  have pow : (a^41)^(42-m) = a^m := by
    rw [←pow_mul]
    exact pow_eq_pow_of_modEq (by rcases hm with rfl|rfl <;> decide : 41*(42-m) ≡ m [MOD 42]) one
  unfold orbit
  rw [←Equiv.sum_comp (Equiv.mulLeft r) (fun h : Rˣ => (h:R)^(42-m)*F i (a*h) j (b*h)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  change (a^41*(h:R))^(42-m)*F i (a*(a^41*(h:R))) j (b*(a^41*(h:R))) = _
  rw [mul_pow,pow,←mul_assoc,←pow_succ',one,one_mul,←mul_assoc b,mul_assoc]

theorem tiny (n k : ℕ) (hn : 0<n) : small n k < n :=
  min_lt_of_left_lt (Nat.mod_lt _ hn)

theorem fold {n : ℕ} [NeZero n] (k : ℕ) :
    ((small n k : ℕ) : ZMod n) =
    if k%n ≤ n-k%n then (k:ZMod n) else -(k:ZMod n) := by
  unfold small
  split_ifs with h
  · rw [min_eq_left h,ZMod.natCast_mod]
  · rw [min_eq_right (le_of_not_ge h),Nat.cast_sub (Nat.mod_lt _ (NeZero.pos n)).le,
      ZMod.natCast_self,ZMod.natCast_mod,zero_sub]

include p in
theorem folded (i j k : ℕ) :
    decode m F (idx (small 7 i) (small 7 j) (small 43 k)) =
      (if i%7 ≤ 3 then (1:R) else -1) * orbit m F i 1 j k := by
  have hi : i%7 ≤ 7-i%7 ↔ i%7 ≤ 3 := by omega
  rw [read m F _ _ _ (by unfold small;omega) (by unfold small;omega),fold,fold,fold]
  simp only [hi]
  unfold orbit
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs <;> simp only [neg_mul,p.first,p.second,p.right,one_mul,mul_neg]

include hm p in
theorem normalize (c : ℕ) (x y : Atom) :
    eval (decode m F) [entry m c x y] = (c:R) * orient m F x y := by
  unfold eval
  simp only [List.map_singleton,List.sum_singleton,entry]
  rw [folded m p,Nat.cast_mul (m:=y.2),Nat.cast_pow,ZMod.natCast_mod,
    ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_mod,Nat.cast_mul]
  unfold orient
  have pos : m ≠ 0 := by rcases hm with rfl|rfl <;> decide
  by_cases h : (x.2:R)=0
  · have zero (i : S) (j : S) (b : R) : F i 0 j b = 0 := by
      apply mul_left_cancel₀ (by decide : (2:R) ≠ 0)
      have e := p.left i 0 j b
      rw [neg_zero] at e
      rw [mul_zero,two_mul,←eq_neg_iff_add_eq_zero]
      exact e
    simp [h,orbit,zero,zero_pow pos]
  rw [change m hm F _ _ _ _ h]
  split_ifs
  · simp only [Nat.cast_one]
    ring
  · rw [show ((42:ℕ):R) = -1 by decide]
    ring

#print axioms read
#print axioms change
#print axioms folded
#print axioms normalize
end
end Proofs.Beal.VariableR301UnitAnchor
