module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Four circular unit coordinates at the auxiliary prime 1511

Ten embeddings yield two repeated symbol rows and two equalities of
products. The finite slope test only checks these four consequences,
allowing any zero numerator. The surviving axis, equal and infinite
slopes give constant symbols. Four rows distinguish the nonconstant
coordinates and, on an axis, the constant coordinate as well.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Sieve

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
scoped instance : Fact (Nat.Prime 1511) := ⟨by norm_num⟩

abbrev L := ZMod 1511
abbrev V := ZMod 5
abbrev I := Fin 10

inductive Disk where
  | axis | positive | negative
deriving DecidableEq

def H {R : Type*} [CommRing R] (b : Disk) (d : R) : R :=
  match b with
  | .axis => 1
  | .positive => 4-d
  | .negative => d

def D : I → L := ![1006,1336,1430,406,928,670,799,1487,1133,776]

def C₁ : I → V := ![1,4,1,4,4,4,4,1,1,4]
def C₂ : I → V := ![4,1,4,4,1,1,1,4,4,4]
def C₃ : I → V := ![1,4,2,3,1,0,1,1,3,0]

def sym (k i j t : V) (l : I) : L := 534^(4*k+C₁ l*i+C₂ l*j+C₃ l*t).val

def Outcome (b : Disk) (k i j t : V) : Prop :=
  (b = .axis → k = 0) ∧ i = 0 ∧ j = 0 ∧ t = 0

def raw (b : Disk) (x : L) (l : I) : L :=
  (1 - D l * (x*(1-x)))^302 * (H b (D l)^4)^302

def inf (b : Disk) (l : I) : L := D l ^ 302 * (H b (D l)^4)^302

private abbrev matchVal (a b : L) : Prop := a = 0 ∨ b = 0 ∨ a = b

private abbrev filterRows (r : I → L) : Prop :=
  matchVal (r 4) (r 6) ∧ matchVal (r 0) (r 7) ∧
  matchVal (r 1 * r 8) (r 2 * r 5) ∧ matchVal (r 0 * r 4) (r 1 * r 8)

private theorem rows : ∀ k i j t : V, let r := sym k i j t
    r 4 = r 6 ∧ r 0 = r 7 ∧ r 1*r 8 = r 2*r 5 ∧ r 0*r 4 = r 1*r 8 ∧
    (r 0 = r 1 → r 0 = r 2 → r 0 = r 3 →
      (r 0 = 1 → k = 0) ∧ i = 0 ∧ j = 0 ∧ t = 0) := by decide +kernel

private theorem axis : ∀ x : L, filterRows (raw .axis x) → x*(1-x) = 0 := by
  decide +kernel

private theorem positive : ∀ x : L, filterRows (raw .positive x) → x = 756 := by
  decide +kernel

private theorem negative : ∀ x : L, ¬ filterRows (raw .negative x) := by
  decide +kernel

variable {k i j t : V} {c : L} {r : I → L}

def Compatible (k i j t : V) (c : L) (r : I → L) : Prop :=
  ∀ l, r l ≠ 0 → r l = c * sym k i j t l

private theorem filters (h : Compatible k i j t c r) : filterRows r := by
  obtain ⟨ha,hb,hd,he,_⟩ := rows k i j t
  have single (a b : I) (e : sym k i j t a = sym k i j t b) :
      matchVal (r a) (r b) := by
    by_cases x : r a = 0
    · exact .inl x
    by_cases y : r b = 0
    · exact .inr (.inl y)
    exact .inr (.inr (by rw [h a x,h b y,e]))
  have pair (a b d e : I) (f : sym k i j t a * sym k i j t b =
      sym k i j t d * sym k i j t e) : matchVal (r a * r b) (r d * r e) := by
    by_cases x : r a * r b = 0
    · exact .inl x
    by_cases y : r d * r e = 0
    · exact .inr (.inl y)
    obtain ⟨xa,xb⟩ := mul_ne_zero_iff.mp x
    obtain ⟨yd,ye⟩ := mul_ne_zero_iff.mp y
    refine .inr (.inr ?_)
    rw [h a xa,h b xb,h d yd,h e ye,mul_mul_mul_comm c _ c,
      mul_mul_mul_comm c (sym k i j t d) c,f]
  exact ⟨single _ _ ha,single _ _ hb,pair _ _ _ _ hd,pair _ _ _ _ he⟩

private theorem constant {b : Disk} (h : Compatible k i j t c r) {v : L}
    (nz : v ≠ 0) (hr : ∀ l, r l = v) (hc : b = .axis → c = 1 ∧ v = 1) :
    Outcome b k i j t := by
  have e (l : I) : v = c * sym k i j t l := by
    rw [←hr l]
    exact h l (by rw [hr]; exact nz)
  have nc : c ≠ 0 := (mul_ne_zero_iff.mp ((e 0) ▸ nz : c*sym k i j t 0 ≠ 0)).1
  have same (l : I) : sym k i j t 0 = sym k i j t l :=
    mul_left_cancel₀ nc ((e 0).symm.trans (e l))
  obtain ⟨_,_,_,_,h4⟩ := rows k i j t
  obtain ⟨hk,hrest⟩ := h4 (same 1) (same 2) (same 3)
  refine ⟨fun ha => hk ?_,hrest⟩
  obtain ⟨h1,h2⟩ := hc ha
  simpa only [h1,h2,one_mul] using (e 0).symm

theorem finite {b : Disk} {x : L} (h : Compatible k i j t c (raw b x))
    (hc : b = .axis → c = 1) : Outcome b k i j t := by
  have hf := filters h
  cases b with
  | axis =>
    have e := axis x hf
    exact constant h (v:=1) one_ne_zero (by simp [raw,e,H]) (fun h => ⟨hc h,rfl⟩)
  | positive =>
    rw [positive x hf] at h
    exact constant h (v:=534) (by decide) (by decide +kernel) (by simp)
  | negative => exact (negative x hf).elim

theorem infinite {b : Disk} (h : Compatible k i j t c (inf b)) :
    Outcome b k i j t := by
  have hf := filters h
  cases b with
  | axis => exact ((by decide +kernel : ¬ filterRows (inf .axis)) hf).elim
  | positive => exact ((by decide +kernel : ¬ filterRows (inf .positive)) hf).elim
  | negative => exact constant h (v:=1) one_ne_zero (by decide +kernel) (by simp)

#print axioms finite
#print axioms infinite

end Proofs.Beal.Variable755Sieve
