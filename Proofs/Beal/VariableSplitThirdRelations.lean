module

public import Proofs.Beal.VariableSplitThirdData
public import Proofs.Beal.VariableSplitThirdCheck
import Mathlib.Tactic

/-! # The two polynomial certificates of division

Use ordinate v/2 in each graph and the function a+2bY.
The signs are −1 for level two and +1 for level three.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdRelations
open Polynomial VariableSplitThirdPair VariableSplitThirdData VariableSplitThirdCheck
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2000

variable {K : Type*} [Field K] {w : K}

structure Step (w : K) (s : ℤ) (l t u v a b : K[X]) : Prop where
  curve : u ∣ v^2-(4*X^29+1)
  direct : u ∣ a+b*v
  rotated : C (w^14)*rescale w⁻¹ u ∣ a-b*rescale w⁻¹ v
  previous : l ∣ a-b*t
  norm : a^2-(4*X^29+1)*b^2 = 4*(s:K[X])*u*(C (w^14)*rescale w⁻¹ u)*l

def rhs : Code := atom 4 29 0 + atom 1 0 0

def tests (s : ℤ) (l t : Code) (u v a b qc qd qr qp : Rows) : Bool :=
  let U := normal u
  let V := normal v
  let A := normal a
  let B := normal b
  let D := rotate u
  check (V*V - rhs - U*normal qc) &&
  check (A+B*V - U*normal qd) &&
  check (A-B*star v - D*normal qr) &&
  check (A-B*t - l*normal qp) &&
  check (A*A-rhs*(B*B) - atom 4 0 0*atom s 0 0*U*D*l)

theorem certify (hw : IsPrimitiveRoot w 29) (s : ℤ)
    {l t : K[X]} {lc tc : Code} (hl : Good X (C w) lc l) (ht : Good X (C w) tc t)
    (u v a b qc qd qr qp : Rows) (pass : tests s lc tc u v a b qc qd qr qp = true) :
    Step w s l t (poly w u) (poly w v) (poly w a) (poly w b) := by
  simp only [tests,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨hc,hd⟩,hr⟩,hp⟩,hn⟩ := pass
  have U := Good.normal w u
  have V := Good.normal w v
  have A := Good.normal w a
  have B := Good.normal w b
  have D := Good.rotate hw u
  have H : Good X (C w) rhs (4*X^29+1) := by
    have e := (Good.atom X (C w) 4 29 0).add (Good.scalar X (C w) 1)
    norm_num only [pow_zero,mul_one,Int.cast_ofNat,Int.cast_one] at e
    exact e
  have Four : Good X (C w) (atom 4 0 0) 4 := by
    simpa only [Int.cast_ofNat] using Good.scalar X (C w) 4
  refine ⟨⟨poly w qc,?_⟩,⟨poly w qd,?_⟩,⟨poly w qr,?_⟩,⟨poly w qp,?_⟩,?_⟩
  · rw [pow_two]
    exact sub_eq_zero.mp ((((V.mul V).sub H).sub (U.mul (Good.normal w qc))).checked hw hc)
  · exact sub_eq_zero.mp (((A.add (B.mul V)).sub (U.mul (Good.normal w qd))).checked hw hd)
  · exact sub_eq_zero.mp
      (((A.sub (B.mul (Good.star hw v))).sub (D.mul (Good.normal w qr))).checked hw hr)
  · exact sub_eq_zero.mp (((A.sub (B.mul ht)).sub (hl.mul (Good.normal w qp))).checked hw hp)
  · rw [pow_two,pow_two]
    have R := (((Four.mul (Good.scalar X (C w) s)).mul U).mul D).mul hl
    exact sub_eq_zero.mp ((((A.mul A).sub (H.mul (B.mul B))).sub R).checked hw hn)

theorem second (hw : IsPrimitiveRoot w 29) :
    Step w (-1) X 1 (poly w u₂) (poly w v₂) (poly w A₂) (poly w B₂) := by
  have hx := Good.atom X (C w) 1 1 0
  rw [Int.cast_one,pow_one,pow_zero,mul_one,one_mul] at hx
  have ho := Good.scalar X (C w) 1
  rw [Int.cast_one] at ho
  exact certify hw (-1) hx ho u₂ v₂ A₂ B₂ qc₂ qd₂ qr₂ qp₂ (by decide +kernel)

theorem third (hw : IsPrimitiveRoot w 29) :
    Step w 1 (poly w u₂) (poly w v₂) (poly w u₃) (poly w v₃) (poly w A₃) (poly w B₃) := by
  exact certify hw 1 (Good.normal w u₂) (Good.normal w v₂) u₃ v₃ A₃ B₃ qc₃ qd₃ qr₃ qp₃
    (by decide +kernel)

#print axioms second
#print axioms third
end Proofs.Beal.VariableSplitThirdRelations
