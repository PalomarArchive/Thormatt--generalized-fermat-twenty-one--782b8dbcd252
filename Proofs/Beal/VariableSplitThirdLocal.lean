module

public import Proofs.Beal.VariableSplitPlaceUniformizer
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! # The local coefficient ring at depth 28

Every primitive 29th root has depth-one difference from 1. In the
valuation ring modulo depth 28 a 29th power cannot have its first
difference from 1 at depth 26.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdLocal
open VariableSplitPlacePrime VariableSplitPlaceOrder VariableSplitPlaceUniformizer
open VariableSplitPlaceTame
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

abbrev A := ↥V.valuationSubring
def inc : A →+* K := V.valuationSubring.subtype
theorem nonneg (x : A) : 0 ≤ ord (inc x) := (integral _).mpr x.property

def I : Ideal A where
  carrier := {x | 28 ≤ ord (inc x)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change 28 ≤ ord (inc (x+y))
    rw [map_add]
    exact ord.map_le_add hx hy
  smul_mem' x y hy := by
    change 28 ≤ ord (inc (x*y))
    rw [map_mul,ord.map_mul]
    exact le_add_of_nonneg_of_le (nonneg x) hy

abbrev R := A ⧸ I
def mk : A →+* R := Ideal.Quotient.mk I

theorem zero_iff (x : A) : mk x = 0 ↔ 28 ≤ ord (inc x) := Ideal.Quotient.eq_zero_iff_mem

instance : Nontrivial R := by
  refine ⟨⟨mk 1,0,fun he => ?_⟩⟩
  have h := (zero_iff 1).mp he
  norm_num at h
  exact (by decide : ¬(28:WithTop ℤ) ≤ 0) h

instance : CharP R 29 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 29)).mpr
  rw [←map_natCast mk,zero_iff,map_natCast]
  exact at_29.ge

theorem same {x y : A} (h : mk x = mk y) (hy : ord (inc y) < 28) :
    ord (inc x) = ord (inc y) := by
  have d := (zero_iff (x-y)).mp (by rw [map_sub,h,sub_self])
  rw [map_sub] at d
  exact (congrArg ord (sub_add_cancel (inc x) (inc y))).symm.trans
    (ord.map_add_eq_of_lt_right (hy.trans_le d))

def root (w : K) (hw : IsPrimitiveRoot w 29) : A := by
  have h : V w = 1 := (pow_eq_one_iff_of_nonneg zero_le (by decide : 29 ≠ 0)).mp
    (by rw [← map_pow, hw.pow_eq_one, map_one])
  exact ⟨w,h.le⟩

theorem step (w : K) (hw : IsPrimitiveRoot w 29) (n : ℕ) :
    ord (w-1) ≤ ord (w^n-1) := by
  obtain ⟨z,hz⟩ := sub_one_dvd_pow_sub_one (root w hw) n
  have e := congrArg inc hz
  simp only [map_sub,map_pow,map_one,map_mul] at e
  change w^n-1 = (w-1)*inc z at e
  rw [e,ord.map_mul]
  exact le_add_of_nonneg_right (nonneg z)

theorem depth_root (w : K) (hw : IsPrimitiveRoot w 29) : ord (w-1) = 1 := by
  obtain ⟨i,_,hi⟩ := hw.eq_pow_of_pow_eq_one prim.pow_eq_one
  obtain ⟨j,_,hj⟩ := prim.eq_pow_of_pow_eq_one hw.pow_eq_one
  have h := step w hw i
  have g := step χ prim j
  rw [hi,at_ξ] at h
  rw [hj,at_ξ] at g
  exact le_antisymm h g

variable {t : A}

theorem nil (ht : ord (inc t) = 1) : mk t ^ 28 = 0 := by
  rw [←map_pow, zero_iff,map_pow,ord.map_pow,ht]
  norm_num

theorem depth_digit (ht : ord (inc t) = 1) :
    ord (inc (t^26*(11+2*t))) = 26 := by
  have h11 : Rep 11 11 := by simpa only [map_ofNat] using Rep.of_O 11
  have h2 : Rep 2 2 := by simpa only [map_ofNat] using Rep.of_O 2
  have h : ord (11:K) < ord (2*inc t) := by
    rw [ord.map_mul,(unit _).mpr (h11.unit (by decide)),(unit _).mpr (h2.unit (by decide)),ht]
    norm_num
  rw [map_mul inc,map_pow inc,map_add inc,map_mul inc,map_ofNat inc,map_ofNat inc,ord.map_mul,ord.map_pow,ht,
    ord.map_add_eq_of_lt_left h,(unit _).mpr (h11.unit (by decide))]
  norm_num

theorem no_depth (x : K) : ord (x^29) ≠ 26 := by
  rw [ord.map_pow]
  generalize ord x = a
  cases a using WithTop.recTopCoe with
  | top => rw [succ_nsmul, WithTop.add_top];norm_num
  | coe a =>
    rw [← WithTop.coe_nsmul,← WithTop.coe_ofNat,Ne,WithTop.coe_eq_coe,nsmul_eq_mul]
    omega

theorem nonpower (ht : ord (inc t) = 1) (x : A) :
    mk x ^ 29 ≠ 1 + 11 * mk t ^ 26 + 2 * mk t ^ 27 := by
  intro he
  have h : mk ((x-1)^29) = mk (t^26*(11+2*t)) := by
    rw [map_pow,map_sub,map_one,sub_pow_char,one_pow,he,map_mul,map_pow,map_add,map_mul,
      map_ofNat,map_ofNat]
    ring
  have k := same h (by rw [depth_digit ht];decide)
  rw [map_pow, depth_digit ht] at k
  exact no_depth _ k

#print axioms depth_root
#print axioms nil
#print axioms nonpower
end
end Proofs.Beal.VariableSplitThirdLocal
