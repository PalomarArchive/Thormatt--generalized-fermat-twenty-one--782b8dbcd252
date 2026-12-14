module

public import Proofs.Beal.FortyOneDiskClass
public import Proofs.Beal.FortyOneLinearLift
public import Proofs.Beal.FortyOnePrimitives
import Mathlib.Tactic

/-! # Fixed disk parameters and their two products -/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp
open Polynomial FortyOneWitt FortyOneFields FortyOneWittPoints FortyOneCurves
open FortyOneCharacter (Branch)
open FortyOneDiskClass (disk)
noncomputable section

abbrev Param := {t : W // integerFrob t = t}

def opposite (t : Param) : Param := ⟨-t.val,FortyOneDiskClass.neg_fixed t.property⟩
def center (a : ℕ) : Param := ⟨a,map_natCast _ _⟩
def factors (s : Multiset Param) : W[X] := (s.map fun t => X-C t.val).prod
def classes (b : Branch) (s : Multiset Param) : Local b :=
  (s.map fun t => disk b t.val t.property).prod
def poly (b : Branch) : W[X] := (1+C (origin b)*X^2)^7+C ((beta b)^2)*X^14

theorem factors_monic (s : Multiset Param) : (factors s).Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem factors_cons (t : Param) (s : Multiset Param) :
    factors (t ::ₘ s) = (X-C t.val)*factors s := by simp [factors]

theorem classes_cons (b : Branch) (t : Param) (s : Multiset Param) :
    classes b (t ::ₘ s) = disk b t.val t.property * classes b s := by simp [classes]

theorem factors_degree (s : Multiset Param) : (factors s).natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [factors]
  | cons t s ih =>
    rw [factors_cons,natDegree_mul (X_sub_C_ne_zero _) (factors_monic s).ne_zero,
      natDegree_X_sub_C,ih,Multiset.card_cons,Nat.add_comm]

theorem factors_fixed (s : Multiset Param) : frob (factors s) = factors s := by
  induction s using Multiset.induction_on with
  | empty => simp [factors]
  | cons t s ih => rw [factors_cons,map_mul,map_sub,frob_X,frob_C,t.property,ih]

theorem factors_add (s t : Multiset Param) : factors (s+t) = factors s * factors t := by
  simp [factors]

theorem classes_add (b : Branch) (s t : Multiset Param) :
    classes b (s+t) = classes b s * classes b t := by simp [classes]

theorem factors_repeat (t : Param) (n : ℕ) :
    factors (Multiset.replicate n t) = (X-C t.val)^n := by simp [factors]

theorem classes_repeat (b : Branch) (t : Param) (n : ℕ) :
    classes b (Multiset.replicate n t) = disk b t.val t.property ^ n := by simp [classes]

theorem poly_fits (b : Branch) : Fits 14 0 (poly b) := Fits.radicand _ _

theorem poly_fixed (b : Branch) : frob (poly b) = poly b := by
  simp only [poly,map_add,map_pow,map_one,map_mul,frob_C,frob_X,origin_fixed,beta_negative,map_neg,neg_sq]

theorem poly_even (b : Branch) : (poly b).comp (-X) = poly b := by
  simp only [poly,add_comp,mul_comp,pow_comp,one_comp,C_comp,X_comp,neg_sq,
    (show Even 14 by decide).neg_pow]

theorem poly_unit (b : Branch) : (7:W[X]) ∣ poly b - 1 := by
  obtain ⟨u,hu⟩ := origin_congruent b
  rw [poly,FortyOnePrimitives.translated_square _ u _ hu.symm,add_sub_cancel_left]
  exact dvd_mul_right _ _

#print axioms factors_fixed
#print axioms poly_unit
end
end Proofs.Beal.FortyOneCusp
