module

public import Proofs.Beal.VariableMatrix
public import Proofs.Beal.VariableSubstitution
public import Proofs.Beal.SeventeenBaseClassNumber

/-! # Concrete unit tests, including the signature (17,17,7)

Each certificate supplies packed integer coefficients, modular inverses
and a dual matrix. Lean checks the cyclic differences and both inverse
identities. The rational scalar tests are checked separately.
-/

@[expose] public section
namespace Proofs.Beal.VariableSeventeen
open NumberField VariableMatrix VariableRealFactor VariableRealUnit VariableUnits
open VariableSlope VariableSubstitution VariableQuotient
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-- Extract signed coefficients packed in radix b, with offset t. -/
def digits {p : ℕ} (b t data : ℕ) (i : Fin p) : ℤ :=
  ((data / b^i.val % b : ℕ) : ℤ) - t

/-- Inverse residues are packed in radix p. -/
def inverses {p : ℕ} [NeZero p] (data : ℕ) (i : J p) : Fin p :=
  Fin.ofNat p (data / p^i.val)

/-- The dual matrix is packed by rows in radix q. -/
def matrix {p q : ℕ} (data : ℕ) (i j : J p) : ZMod q :=
  ((data / q^(((p-1)/2-1)*i.val+j.val) % q : ℕ) : ZMod q)

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private instance : Fact (Nat.Prime 19) := ⟨by decide⟩
private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

def cert5_3 : Certificate 5 3 where
  d := digits 2 1 13
  inv := inverses 3
  dual := matrix 1
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar5_3 : ScalarTests 5 3 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units5_3 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {5} ℚ L] :
    UnitDetection 3 L := VariableMatrix.unit_detection (by decide) (by decide) cert5_3

def cert17_7 : Certificate 17 7 where
  d := digits 6 0 13234521082776
  inv := inverses 369451642
  dual := matrix 60507622087640722870654075888718280277993
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar17_7 : ScalarTests 17 7 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units17_7 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {17} ℚ L] :
    UnitDetection 7 L := VariableMatrix.unit_detection (by decide) (by decide) cert17_7

def cert13_5 : Certificate 13 5 where
  d := digits 4 0 42771240
  inv := inverses 333561
  dual := matrix 245570540765303664
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar13_5 : ScalarTests 13 5 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units13_5 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {13} ℚ L] :
    UnitDetection 5 L := VariableMatrix.unit_detection (by decide) (by decide) cert13_5

def cert13_7 : Certificate 13 7 where
  d := digits 6 3 6222299667
  inv := inverses 333561
  dual := matrix 370968832966496590687
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar13_7 : ScalarTests 13 7 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units13_7 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {13} ℚ L] :
    UnitDetection 7 L := VariableMatrix.unit_detection (by decide) (by decide) cert13_7

def cert13_11 : Certificate 13 11 where
  d := digits 94 93 470961719128103884597193
  inv := inverses 333561
  dual := matrix 16915452031470601078205363
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar13_11 : ScalarTests 13 11 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units13_11 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {13} ℚ L] :
    UnitDetection 11 L := VariableMatrix.unit_detection (by decide) (by decide) cert13_11

def cert17_11 : Certificate 17 11 where
  d := digits 43 42 99355225523695278720093410
  inv := inverses 369451642
  dual := matrix 638128740997398910786271135972825017281878490047560
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar17_11 : ScalarTests 17 11 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units17_11 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {17} ℚ L] :
    UnitDetection 11 L := VariableMatrix.unit_detection (by decide) (by decide) cert17_11

def cert17_13 : Certificate 17 13 where
  d := digits 161 155 202546319082952248876994911374104379
  inv := inverses 369451642
  dual := matrix 779282307393750289443739178683756515200311159787199554
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar17_13 : ScalarTests 17 13 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units17_13 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {17} ℚ L] :
    UnitDetection 13 L := VariableMatrix.unit_detection (by decide) (by decide) cert17_13

def cert19_17 : Certificate 19 17 where
  d := digits 3856 3855 35510261433517199431165478272142327897245490887724035101653093903
  inv := inverses 15789721858
  dual := matrix 1537597115209123740148092963663940448416378242632356508549559593305506266504777
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar19_17 : ScalarTests 19 17 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units19_17 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {19} ℚ L] :
    UnitDetection 17 L := VariableMatrix.unit_detection (by decide) (by decide) cert19_17

def cert23_3 : Certificate 23 3 where
  d := digits 2 1 3595117
  inv := inverses 38434179409905
  dual := matrix 147319817224334035909134113942048629900563479943
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar23_3 : ScalarTests 23 3 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units23_3 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {23} ℚ L] :
    UnitDetection 3 L := VariableMatrix.unit_detection (by decide) (by decide) cert23_3

def cert23_7 : Certificate 23 7 where
  d := digits 10 9 9166190916619091661909
  inv := inverses 38434179409905
  dual := matrix 2202216541050366115415175425938041364861302380886113302834404240156995757211116611224
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar23_7 : ScalarTests 23 7 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units23_7 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {23} ℚ L] :
    UnitDetection 7 L := VariableMatrix.unit_detection (by decide) (by decide) cert23_7

def cert23_17 : Certificate 23 17 where
  d := digits 1479 1285 1064388185372534722110486436086327941727002216702484070146057175786673365
  inv := inverses 38434179409905
  dual := matrix 553587005896464573514061391674036046426075954549210093995924066955120082427249200079587331367155047078581728983826376040533
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar23_17 : ScalarTests 23 17 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units23_17 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {23} ℚ L] :
    UnitDetection 17 L := VariableMatrix.unit_detection (by decide) (by decide) cert23_17

def cert23_19 : Certificate 23 19 where
  d := digits 6913 6885 2968940082907793255878573928925225185303024939644215651680446246752265651061698639333
  inv := inverses 38434179409905
  dual := matrix 11716257806155341000849080081114513992861752046105332017399190195984498458447260263105132260275234371333219571815121967255413499
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem scalar23_19 : ScalarTests 23 19 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem units23_19 {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {23} ℚ L] :
    UnitDetection 19 L := VariableMatrix.unit_detection (by decide) (by decide) cert23_19

open SeventeenTraceField (C17 primitive)

/-- The real class-number computation gives the norm test unconditionally. -/
theorem norm_classes (q : ℕ) : NormClasses q C17 := by
  apply NormClasses.of_real
  rw [show classNumber (F C17) = 1 from SeventeenBaseClassNumber.base_class_number]
  exact Nat.coprime_one_right _

/-- Only the minus-class test remains in the real descent at (17,17,7). -/
theorem points17_7 (minus : NoInvertedClasses 7 C17)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^17+b^17 = c^7) (hc : c ≠ 0) :
    Points primitive 7 a b :=
  descent primitive (by decide) (by decide) scalar17_7 minus (norm_classes 7) units17_7 hg he hc

/-- The same reduction for the two larger target primes below 17. -/
theorem points17 {q : ℕ} (hq : q = 7 ∨ q = 11 ∨ q = 13) (minus : NoInvertedClasses q C17)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^17+b^17 = c^q) (hc : c ≠ 0) :
    Points primitive q a b := by
  rcases hq with rfl | rfl | rfl
  · exact points17_7 minus hg he hc
  · exact descent primitive (by decide) (by decide) scalar17_11 minus (norm_classes 11)
      units17_11 hg he hc
  · exact descent primitive (by decide) (by decide) scalar17_13 minus (norm_classes 13)
      units17_13 hg he hc

#print axioms scalar5_3
#print axioms units5_3
#print axioms scalar17_7
#print axioms units17_7
#print axioms scalar13_5
#print axioms units13_5
#print axioms scalar13_7
#print axioms units13_7
#print axioms scalar13_11
#print axioms units13_11
#print axioms scalar17_11
#print axioms units17_11
#print axioms scalar17_13
#print axioms units17_13
#print axioms scalar19_17
#print axioms units19_17
#print axioms scalar23_3
#print axioms units23_3
#print axioms scalar23_7
#print axioms units23_7
#print axioms scalar23_17
#print axioms units23_17
#print axioms scalar23_19
#print axioms units23_19
#print axioms norm_classes
#print axioms points17_7
#print axioms points17

end
end Proofs.Beal.VariableSeventeen
