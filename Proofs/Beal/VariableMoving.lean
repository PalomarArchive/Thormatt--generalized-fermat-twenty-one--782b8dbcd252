module

public import Proofs.Beal.VariableCusp
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic

/-! # First variation of a divisor with repeated points

A motion of size q^r in each of any finite number of blocks with
multiplicity q^m has order at least r+m. Its normalized first variation
uses one copy less of the factor at the moving parameter.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp

open Polynomial
noncomputable section
set_option maxHeartbeats 800000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q m g r d : ℕ}

def block (q m : ℕ) (x : R) := (X-C x)^(q^m : ℕ)
def rest (q m : ℕ) (x : R) := (X-C x)^((q^m : ℕ)-1)
def motion (q m : ℕ) (A : R[X]) (a : Fin g → R) := A * ∏ i, block q m (a i)
def piece (q m : ℕ) (A : R[X]) (a : Fin g → R) (i : Fin g) :=
  A * rest q m (a i) * ∏ j ∈ Finset.univ.erase i, block q m (a j)

theorem factor_rest (hq : 0 < q) (m : ℕ) (x : R) :
    (X-C x)*rest q m x = block q m x := by
  rw [block,rest,← pow_succ',Nat.sub_add_cancel (Nat.one_le_pow _ _ hq)]

theorem pieces (hq : 0 < q) (m : ℕ) (A : R[X]) (a : Fin g → R) (i : Fin g) :
    motion q m A a = (X-C (a i))*piece q m A a i := by
  rw [motion,piece,← Finset.mul_prod_erase _ (fun j => block q m (a j)) (Finset.mem_univ i),
    ← factor_rest hq]
  ring

def Moves (π : R →+* K) (q d : ℕ) (p p' v : R[X]) :=
  ∃ z : R[X], p' = p - (q:R[X])^d*z ∧ red π z = red π v

theorem Moves.refl (π : R →+* K) (q d : ℕ) (p : R[X]) : Moves π q d p p 0 :=
  ⟨0,by simp,rfl⟩

theorem red_X_sub (π : R →+* K) (x : R) : red π (X-C x) = X-C (π x) := by
  simp only [red,coe_mapRingHom,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]

variable (hπ : (q:K)=0)
include hπ

theorem Moves.mul {p p' t t' v w : R[X]} (hp : Moves π q d p p' v)
    (ht : Moves π q d t t' w) (hd : 1 ≤ d) :
    Moves π q d (p*t) (p'*t') (v*t+p*w) := by
  obtain ⟨x,ex,hx⟩ := hp
  obtain ⟨y,ey,hy⟩ := ht
  refine ⟨x*t+p*y-(q:R[X])^d*(x*y),by rw [ex,ey]; ring,?_⟩
  simp only [map_sub,map_mul,map_add,map_pow,red_q hπ,zero_pow (show d≠0 by omega),
    zero_mul,sub_zero,hx,hy]

theorem Moves.prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f f' v : ι → R[X]}
    (h : ∀ i, Moves π q d (f i) (f' i) (v i)) (hd : 1 ≤ d) :
    Moves π q d (∏ i ∈ s, f i) (∏ i ∈ s, f' i)
      (∑ i ∈ s, v i * ∏ j ∈ s.erase i, f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using Moves.refl π q d (1:R[X])
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
      Finset.erase_insert hi]
    have e : (∑ j ∈ s, v j * ∏ l ∈ (insert i s).erase j, f l) =
        f i * ∑ j ∈ s, v j * ∏ l ∈ s.erase j, f l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      have he : (insert i s).erase j = insert i (s.erase j) := by
        ext k
        simp only [Finset.mem_erase,Finset.mem_insert]
        grind
      rw [he,Finset.prod_insert (by simp [hi])]
      ring
    rw [e]
    exact (h i).mul hπ ih hd

theorem perturbed (hq : Odd q) (x y : R[X]) (hr : 1 ≤ r) (m : ℕ) :
    ∃ z : R[X], (x+(q:R[X])^r*y)^(q^m : ℕ) = x^(q^m : ℕ) + (q:R[X])^(r+m)*z ∧
      red π x * red π z = red π (x^(q^m : ℕ)) * red π y := by
  induction m with
  | zero => exact ⟨y,by simp⟩
  | succ m ih =>
    obtain ⟨t,ht,e⟩ := ih
    obtain ⟨z,hz⟩ := odd_step hq (x^(q^m : ℕ)) t (show 1 ≤ r+m by omega)
    refine ⟨(x^(q^m : ℕ))^(q-1)*t+q*z,?_,?_⟩
    · rw [pow_succ q m,pow_mul,pow_mul,ht,Nat.add_succ]; exact hz
    · have he : (x^(q^m:ℕ))^q = (x^(q^m:ℕ))^(q-1)*x^(q^m:ℕ) := by
        rw [← pow_succ,Nat.sub_add_cancel hq.pos]
      rw [map_add,map_mul (red π) (q:R[X]),red_q hπ,zero_mul,add_zero,map_mul,
        pow_succ q m,pow_mul,he,map_mul]
      linear_combination red π ((x^(q^m:ℕ))^(q-1))*e

theorem move_block (hq : Odd q) (m r : ℕ) (hr : 1 ≤ r) (x h : R) :
    Moves π q (r+m) (block q m x) (block q m (x+q^r*h)) (C h * rest q m x) := by
  obtain ⟨z,hz,he⟩ := perturbed (π:=π) hπ hq (X-C x) (-C h) hr m
  refine ⟨-z,?_,?_⟩
  · unfold block
    simp only [map_add,map_mul,map_pow,map_natCast]
    rw [show X-(C x+(q:R[X])^r*C h) = X-C x+(q:R[X])^r*(-C h) by ring,hz]
    ring
  · apply mul_left_cancel₀ (show red π (X-C x)≠0 from by rw [red_X_sub]; exact X_sub_C_ne_zero _)
    rw [map_neg,mul_neg,he,map_neg,mul_neg,neg_neg,← map_mul (red π) (X-C x)]
    rw [show (X-C x)*(C h*rest q m x) = block q m x * C h by
      rw [← factor_rest hq.pos]; ring,map_mul]
    rfl

theorem move_all (hq : Odd q) (m r : ℕ) (hr : 1 ≤ r) (A : R[X]) (a b : Fin g → R) :
    Moves π q (r+m) (motion q m A a) (motion q m A (fun i => a i+q^r*b i))
      (∑ i, C (b i)*piece q m A a i) := by
  have hd : 1 ≤ r+m := by omega
  have h := (Moves.refl π q (r+m) A).mul hπ
    (Moves.prod hπ Finset.univ (fun i => move_block hπ hq m r hr (a i) (b i)) hd) hd
  rw [zero_mul,zero_add,Finset.mul_sum] at h
  convert h using 1 <;> try rfl
  apply Finset.sum_congr rfl
  intro i _
  unfold piece
  ring

#print axioms Moves.prod
#print axioms perturbed
#print axioms move_all
end
end Proofs.Beal.VariableCusp
