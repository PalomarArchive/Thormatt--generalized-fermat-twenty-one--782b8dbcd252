module

public import Proofs.Beal.VariableSplitThirdCheck
public import Proofs.Beal.VariableSplitThirdEuclid
import Mathlib.Tactic

/-! # Resultant certificates in characteristic 29

Multiply the second polynomial by X^13 before reducing. In the special
fibre the initial pair becomes (X−7)^14 and ±X^13, so the Euclidean
steps all have linear quotient. The certificate supplies the quotients
and remainders in descending order, with one running scalar product.
Every identity is checked in the larger ring where w^29=1. Explicit
multiples of 29 allow the same exact integer packing as in characteristic 0.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdReduce
open VariableSplitThirdPair VariableSplitThirdCheck VariableSplitThirdEuclid Polynomial
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2000

structure Step where
  q : Rows
  r : Rows
  gap : Rows
  acc : List ℤ
  scalarGap : List ℤ

structure Witness where
  value : List ℤ
  inv : List ℤ
  invGap : List ℤ
  q : Rows
  r : Rows
  gap : Rows
  steps : List Step
  lastGap : List ℤ

def row (s : Rows) (i : ℕ) : List ℤ := s[i]?.getD []

def eq29 (a b d : Code) := test (a-b-atom 29 0 0*d)

def chain (u value lastGap : List ℤ) (a b : Rows) (acc : List ℤ) : List Step → Bool
  | [] => decide (b.length ≤ 1) &&
      eq29 (pack acc * pack (row b 0)) (pack value) (pack lastGap)
  | x :: xs =>
      let L := pack (row b (xs.length+1))
      decide (b.length ≤ xs.length+2 ∧ x.q.length ≤ 2 ∧ x.r.length ≤ xs.length+1) &&
      eq29 (normal a) (normal x.r + normal b * normal x.q) (normal x.gap) &&
      eq29 (pack acc * (L*L)) (pack u * pack x.acc) (pack x.scalarGap) &&
      chain u value lastGap b x.r x.acc xs

def verify (a b : Rows) (s : ℤ) (d : Witness) : Bool :=
  decide (a.length ≤ 15 ∧ b.length ≤ 14 ∧ d.q.length ≤ 13 ∧ d.r.length ≤ 14 ∧
    d.steps.length = 13) &&
  eq29 ((normal b + atom s 0 0) * atom 1 13 0)
    (normal d.r + normal a * normal d.q) (normal d.gap) &&
  eq29 (pack (row a 0) * pack d.inv) (atom 1 0 0) (pack d.invGap) &&
  chain (row a 0) d.value d.lastGap a d.r [1] d.steps

variable {R : Type*} [CommRing R] [CharP R 29] {w : R}

theorem checked {a b d : Code} {h z x y c : R} (hw : z^29=1)
    (hx : Good h z a x) (hy : Good h z b y) (hc : Good h z d c)
    (he : eq29 a b d = true) : x=y := by
  have hz := ((hx.sub hy).sub ((Good.scalar h z 29).mul hc)).zero_value hw he
  have hp : (29:R)=0 := by simpa using CharP.cast_eq_zero R 29
  rw [Int.cast_ofNat,hp,zero_mul,sub_zero] at hz
  exact sub_eq_zero.mp hz

theorem chain_sound (hw : w^29=1) (u value lastGap : List ℤ)
    (a b : Rows) (acc : List ℤ) (xs : List Step)
    (hx : chain u value lastGap a b acc xs = true) :
    line w acc * resultant (poly w a) (poly w b) (xs.length+1) xs.length =
      line w u ^ xs.length * line w value := by
  induction xs generalizing a b acc with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at hx
    have he := checked hw ((Good.line 0 w acc).mul (Good.line 0 w (row b 0)))
      (Good.line 0 w value) (Good.line 0 w lastGap) hx.2
    have hb := VariableSplitThirdPair.degree w b
    have h := eq_C_of_natDegree_le_zero (by have := hx.1; omega : (poly w b).natDegree ≤ 0)
    rw [h,poly_coeff,List.length_nil,resultant_C_zero_right,pow_one,pow_zero,one_mul]
    exact he
  | cons x xs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨⟨⟨⟨hb,hq,hr⟩,he⟩,hm⟩,ht⟩ := hx
    have hh := checked (by rw [← map_pow,hw,map_one] : (C w)^29=1)
      (Good.normal w a) ((Good.normal w x.r).add ((Good.normal w b).mul (Good.normal w x.q)))
      (Good.normal w x.gap) he
    have hl := Good.line 0 w (row b (xs.length+1))
    have hs := checked hw ((Good.line 0 w acc).mul (hl.mul hl))
      ((Good.line 0 w u).mul (Good.line 0 w x.acc)) (Good.line 0 w x.scalarGap) hm
    have h₁ := VariableSplitThirdPair.degree w b
    have h₂ := VariableSplitThirdPair.degree w x.q
    have h₃ := VariableSplitThirdPair.degree w x.r
    have ht' := ih b x.r x.acc ht
    rw [List.length_cons, reduce (n:=xs.length) (by omega) (by omega) (by omega) hh,
      poly_coeff,pow_two,←mul_assoc]
    unfold row at hs
    rw [hs, mul_assoc, ht', ←mul_assoc, ←pow_succ']

theorem sound (hw : w^29=1) (a b : Rows) (s : ℤ) (d : Witness)
    (hm : (poly w a).coeff 14 = 1)
    (hc : verify a b s d = true) :
    resultant (poly w a) (poly w b + (s:R[X])) 14 13 = line w d.value := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ha,hb,hq,hr,hn⟩,he⟩,hi⟩,ht⟩ := hc
  have hx := Good.atom X (C w) 1 13 0
  rw [Int.cast_one,pow_zero,mul_one,one_mul] at hx
  have hh := checked (by rw [← map_pow,hw,map_one] : (C w)^29=1)
    (((Good.normal w b).add (Good.scalar X (C w) s)).mul hx)
    ((Good.normal w d.r).add ((Good.normal w a).mul (Good.normal w d.q)))
    (Good.normal w d.gap) he
  have hu := checked hw ((Good.line 0 w (row a 0)).mul (Good.line 0 w d.inv))
    (Good.scalar 0 w 1) (Good.line 0 w d.invGap) hi
  rw [Int.cast_one] at hu
  have hunit := isUnit_iff_exists_inv.mpr ⟨_,hu⟩
  have h₁ := VariableSplitThirdPair.degree w a
  have h₂ := VariableSplitThirdPair.degree w b
  have h₃ := VariableSplitThirdPair.degree w d.q
  have h₄ := VariableSplitThirdPair.degree w d.r
  have hc := chain_sound hw _ _ _ _ _ _ _ ht
  have ho : line w [1] = 1 := by simp [line]
  rw [hn,ho,one_mul] at hc
  apply (hunit.pow 13).mul_right_cancel
  unfold row at *
  rw [← poly_coeff, precondition (by omega) hm (by
      apply (natDegree_add_le _ _).trans
      rw [natDegree_intCast]; omega) (by omega) (by omega) hh, hc,poly_coeff,mul_comm]

#print axioms sound
#print axioms chain_sound
end Proofs.Beal.VariableSplitThirdReduce
