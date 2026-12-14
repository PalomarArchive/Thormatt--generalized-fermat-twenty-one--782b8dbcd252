module

public import Proofs.Beal.FortyOnePrecision
import Mathlib.Tactic

/-! # Three moving points in the polynomial lifting argument

At precision r+m we can move r digits deep in each of three blocks of
7^m repeated factors. The derivative after division by the current
precision has a simple pole at the selected parameter.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp

open Polynomial FortyOneWitt FortyOneFields
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

def block (m : ℕ) (a : W) := (X-C a)^(7^m : ℕ)
def rest (m : ℕ) (a : W) := (X-C a)^((7^m : ℕ)-1)
def motion (m : ℕ) (A : W[X]) (a b c : W) := A*block m a*block m b*block m c
def part1 (m : ℕ) (A : W[X]) (a b c : W) := A*rest m a*block m b*block m c
def part2 (m : ℕ) (A : W[X]) (a b c : W) := A*block m a*rest m b*block m c
def part3 (m : ℕ) (A : W[X]) (a b c : W) := A*block m a*block m b*rest m c

theorem factor_rest (m : ℕ) (a : W) : (X-C a)*rest m a = block m a := by
  unfold rest block
  rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ (7^m:ℕ) by exact Nat.one_le_pow m 7 (by decide))]

theorem pieces (m : ℕ) (A : W[X]) (a b c : W) :
    motion m A a b c = (X-C a)*part1 m A a b c ∧
    motion m A a b c = (X-C b)*part2 m A a b c ∧
    motion m A a b c = (X-C c)*part3 m A a b c := by
  unfold motion part1 part2 part3
  refine ⟨?_,?_,?_⟩
  · rw [← factor_rest m a]; ring
  · rw [← factor_rest m b]; ring
  · rw [← factor_rest m c]; ring

def Moves (d : ℕ) (p p' v : W[X]) :=
  ∃ z : W[X], p' = p - 7^d*z ∧ red z = red v

theorem Moves.refl (d : ℕ) (p : W[X]) : Moves d p p 0 :=
  ⟨0,by simp,rfl⟩

theorem Moves.mul {d : ℕ} {p p' q q' v w : W[X]} (hp : Moves d p p' v)
    (hq : Moves d q q' w) (hd : 1 ≤ d) : Moves d (p*q) (p'*q') (v*q + p*w) := by
  obtain ⟨x,ex,hx⟩ := hp
  obtain ⟨y,ey,hy⟩ := hq
  refine ⟨x*q+p*y-7^d*(x*y),by rw [ex,ey]; ring,?_⟩
  simp only [map_sub,map_mul,map_add,map_pow,red_seven,zero_pow (show d≠0 by omega),
    zero_mul,sub_zero,hx,hy]

theorem red_X_sub (x : W) : red (X-C x) = X-C (residue x) := by
  simp only [red,coe_mapRingHom,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]

theorem move_block (m r : ℕ) (hr : 1 ≤ r) (x h : W) :
    Moves (r+m) (block m x) (block m (x+7^r*h)) (C h * rest m x) := by
  obtain ⟨z,hz,he⟩ := perturbed (X-C x) (-C h) hr m
  refine ⟨-z,?_,?_⟩
  · unfold block
    simp only [map_add,map_mul,map_pow,map_ofNat]
    rw [show X-(C x+7^r*C h) = X-C x+7^r*(-C h) by ring,hz]
    ring
  · apply mul_left_cancel₀ (show red (X-C x)≠0 from by rw [red_X_sub]; exact X_sub_C_ne_zero _)
    rw [map_neg,mul_neg,he,map_neg,mul_neg,neg_neg,← map_mul red (X-C x)]
    rw [show (X-C x)*(C h*rest m x) = block m x * C h by rw [← factor_rest]; ring,map_mul]
    rfl

theorem move_three (m r : ℕ) (hr : 1 ≤ r) (A : W[X]) (a b c x y z : W) :
    Moves (r+m) (motion m A a b c)
      (motion m A (a+7^r*x) (b+7^r*y) (c+7^r*z))
      (C x*part1 m A a b c+C y*part2 m A a b c+C z*part3 m A a b c) := by
  have hd : 1 ≤ r+m := by omega
  have h := (((Moves.refl (r+m) A).mul (move_block m r hr a x) hd).mul
    (move_block m r hr b y) hd).mul (move_block m r hr c z) hd
  convert h using 1 <;> try rfl
  unfold part1 part2 part3
  ring

/-- One more square-root digit by a polynomial operation over the integers. -/
def refineRoot (G S : W[X]) := S-4*(S^2-G)

theorem Root.improve {G S : W[X]} {a : ℕ} (s : Root G S a) (ha : 1 ≤ a) :
    Root G (refineRoot G S) (a+1) ∧ 7^a ∣ refineRoot G S - S := by
  have step : 7^a ∣ refineRoot G S - S := by
    rw [refineRoot,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right s.square _)
  have small : (7:W[X]) ∣ 1-8*S+16*(S^2-G) := by
    have h : (7:W[X]) ∣ S^2-G :=
      (show (7:W[X]) ∣ 7^a from dvd_pow_self _ (by omega)).trans s.square
    rw [show 1-8*S+16*(S^2-G) = -7 - 8*(S-1)+16*(S^2-G) by ring]
    exact dvd_add (dvd_sub (dvd_neg.mpr dvd_rfl) (dvd_mul_of_dvd_right s.unit _))
      (dvd_mul_of_dvd_right h _)
  refine ⟨⟨?_,?_⟩,step⟩
  · rw [← sub_add_sub_cancel (refineRoot G S) S 1]
    exact dvd_add ((dvd_pow_self _ (by omega : a ≠ 0)).trans step) s.unit
  · rw [pow_succ,show refineRoot G S ^2-G=(S^2-G)*(1-8*S+16*(S^2-G)) by
      unfold refineRoot; ring]
    exact mul_dvd_mul s.square small

theorem exists_root {G : W[X]} (hg : 7 ∣ G-1) (a : ℕ) : ∃ S, Root G S (a+1) := by
  induction a with
  | zero =>
    refine ⟨1,⟨by simp,?_⟩⟩
    rw [pow_one,one_pow,← neg_sub]; exact dvd_neg.mpr hg
  | succ a ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨_,(hS.improve (by omega)).1⟩

#print axioms move_three
#print axioms Root.improve
#print axioms exists_root
end
end Proofs.Beal.FortyOneCusp
