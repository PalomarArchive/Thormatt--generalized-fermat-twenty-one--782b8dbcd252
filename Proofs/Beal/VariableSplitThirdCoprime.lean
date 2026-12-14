module

public import Proofs.Beal.VariableSplitThirdData
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # The graph polynomials are pairwise coprime at the prime (59, w−4)

The six Bézout pairs were obtained with third/coprime.gp. Verify each
polynomial identity on the whole residue field using a degree bound.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdCoprime
open Polynomial VariableSplitThirdPair VariableSplitThirdData
set_option maxHeartbeats 700000
set_option maxRecDepth 8500
noncomputable section

abbrev F := ZMod 59
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩

def star {R : Type*} [CommRing R] (w : R) (p : R[X]) := C (w^14)*rescale (w^28) p

def short (s : List ℤ) : F[X] := line X s
def read (s : Rows) (x : F) := s.foldr (fun l t => line (4:F) l + x*t) 0
def turn (s : Rows) (x : F) := (4:F)^14 * read s (4^28*x)

structure Model (p : F[X]) (f : F → F) : Prop where
  ev : ∀ x, p.eval x = f x
  deg : p.natDegree ≤ 14

theorem plain (s : Rows) (hs : s.length ≤ 15) : Model (poly (4:F) s) (read s) := by
  refine ⟨?_, (VariableSplitThirdPair.degree _ _).trans (by omega)⟩
  clear hs
  intro x
  induction s with
  | nil => exact eval_zero
  | cons l s ih =>
    change eval x (C (line (4:F) l)+X*poly (4:F) s) = line (4:F) l + x*read s x
    rw [eval_add,eval_C,eval_mul,eval_X,ih]

theorem rotate (s : Rows) (hs : s.length ≤ 15) : Model (star 4 (poly (4:F) s)) (turn s) := by
  have H := plain s hs
  constructor
  · intro x
    rw [star,rescale,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,H.ev]
    rfl
  · unfold star rescale
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    refine natDegree_comp_le.trans ?_
    have E : (C ((4:F)^28)*X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    exact (Nat.mul_le_mul H.deg E).trans le_rfl

theorem first : Model (X:F[X]) id := ⟨fun _ => eval_X,by simp⟩

theorem short_bound (s : List ℤ) : (short s).natDegree ≤ s.length := by
  induction s with
  | nil => simp [short,line]
  | cons i s ih =>
    change ((i:F[X])+X*short s).natDegree ≤ s.length+1
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
    · rw [←map_intCast (C : F →+* F[X]),natDegree_C]
      omega
    · rw [natDegree_X];omega

theorem short_eval (s : List ℤ) (x : F) : (short s).eval x = line x s := by
  exact line_map (evalRingHom x) X s |>.trans (by rw [coe_evalRingHom,eval_X])

theorem certificate {p q : F[X]} {f g : F → F} (hp : Model p f) (hq : Model q g)
    (a b : List ℤ) (la : a.length ≤ 14) (lb : b.length ≤ 14)
    (check : ∀ x : F, line x a * f x + line x b * g x = 1) :
    IsCoprime p q := by
  refine ⟨short a,short b,eq_of_natDegree_lt_card_of_eval_eq _ _ (Function.injective_id (α:=F)) ?_ ?_⟩
  · intro x
    rw [id_eq,eval_add,eval_mul,eval_mul,short_eval,short_eval,hp.ev,hq.ev,eval_one,check]
  · rw [ZMod.card,natDegree_one]
    have A : ((short a)*p).natDegree ≤ 28 :=
      natDegree_mul_le.trans (Nat.add_le_add ((short_bound _).trans la) hp.deg)
    have B : ((short b)*q).natDegree ≤ 28 :=
      natDegree_mul_le.trans (Nat.add_le_add ((short_bound _).trans lb) hq.deg)
    exact max_lt (((natDegree_add_le _ _).trans (max_le A B)).trans_lt (by decide)) (by decide)

theorem second :
    IsCoprime (poly (4:F) u₂) (star 4 (poly (4:F) u₂)) ∧
    IsCoprime (poly (4:F) u₂) X ∧
    IsCoprime (star 4 (poly (4:F) u₂)) X := by
  have h := plain u₂ (by decide)
  have r := rotate u₂ (by decide)
  exact ⟨certificate h r
    [53,10,48,17,50,21,21,50,56,14,46,23,4,32] [34,53,40,48,23,7,23,3,20,15,34,33,8,27]
    (by decide) (by decide) (by decide +kernel),
    certificate h first [36] [16,23,39,38,42,21,39,26,37,18,34,8,25,23]
      (by decide) (by decide) (by decide +kernel),
    certificate r first [46] [4,42,55,55,2,15,47,57,39,47,14,39,36,13]
      (by decide) (by decide) (by decide +kernel)⟩

theorem third :
    IsCoprime (poly (4:F) u₃) (star 4 (poly (4:F) u₃)) ∧
    IsCoprime (poly (4:F) u₃) (poly (4:F) u₂) ∧
    IsCoprime (star 4 (poly (4:F) u₃)) (poly (4:F) u₂) := by
  have h := plain u₃ (by decide)
  have r := rotate u₃ (by decide)
  have l := plain u₂ (by decide)
  exact ⟨certificate h r
    [38,42,5,47,36,18,23,31,4,6,46,39,34,43] [35,34,49,12,24,27,47,15,0,27,0,13,41,16]
    (by decide) (by decide) (by decide +kernel),
    certificate h l
    [10,41,20,3,24,48,53,3,5,8,56,42,28,32] [17,13,36,57,53,0,12,45,54,5,56,40,26,27]
    (by decide) (by decide) (by decide +kernel),
    certificate r l
    [49,0,22,56,7,50,24,34,50,29,35,55,31,44] [56,54,50,55,54,24,26,56,7,35,49,45,43,15]
    (by decide) (by decide) (by decide +kernel)⟩

#print axioms second
#print axioms third
end
end Proofs.Beal.VariableSplitThirdCoprime
