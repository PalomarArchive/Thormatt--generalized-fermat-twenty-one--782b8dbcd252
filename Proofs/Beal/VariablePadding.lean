module

public import Proofs.Beal.VariableReverse
public import Proofs.Beal.VariableIteration
import Mathlib.Tactic

/-! # Padding a zero mark by opposite pairs

Append q^m copies of each of g opposite pairs. Their initial product
is even and contributes zero to the mark. Moving one side of each pair
gives an exact factorization with the same residues.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 800000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K} {q g m : ℕ}

/-- The ordinary integers from one through g, viewed in the coefficient ring. -/
def centers (g : ℕ) (i : Fin g) : R := ((i.val+1:ℕ):R)

def copies (q m : ℕ) (a : Fin g → R) : Multiset R :=
  (q^m:ℕ) • Finset.univ.val.map a

def padded (q m : ℕ) (s : Multiset R) (a b : Fin g → R) : Multiset R :=
  s + copies q m (-a) + copies q m b

omit [CommRing R] in
theorem copies_prod {M : Type*} [CommMonoid M] (f : R → M) (q m : ℕ)
    (a : Fin g → R) : ((copies q m a).map f).prod = (∏ i, f (a i))^(q^m:ℕ) := by
  rw [copies, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_map]
  rfl

omit [CommRing R] in
theorem copies_card (q m : ℕ) (a : Fin g → R) :
    (copies q m a).card = q^m*g := by
  rw [copies, Multiset.card_nsmul, Multiset.card_map]
  change _ * (Finset.univ : Finset (Fin g)).card = _
  rw [Finset.card_univ, Fintype.card_fin]

theorem padded_card (q m : ℕ) (s : Multiset R) (a b : Fin g → R) :
    (padded q m s a b).card = s.card + 2*g*q^m := by
  rw [padded, Multiset.card_add, Multiset.card_add, copies_card, copies_card]
  ring

theorem padded_prod {M : Type*} [CommGroup M] (f : R → M) (hneg : ∀ t, f (-t) = (f t)⁻¹)
    (q m : ℕ) (s : Multiset R) (a b : Fin g → R) :
    ((padded q m s a b).map f).prod =
      (s.map f).prod / ((∏ i, f (a i)) / (∏ i, f (b i)))^(q^m:ℕ) := by
  simp only [padded, Multiset.map_add, Multiset.prod_add, copies_prod, Pi.neg_apply, hneg,
    Finset.prod_inv_distrib, div_eq_mul_inv, mul_pow, inv_pow, mul_inv, inv_inv, mul_assoc]

private theorem copies_factors (q m : ℕ) (a : Fin g → R) :
    factors (copies q m a) = (∏ i, (X-C (a i)))^(q^m:ℕ) :=
  copies_prod (fun t => X-C t) q m a

private theorem padded_factors (q m : ℕ) (s : Multiset R) (a b : Fin g → R) :
    factors (padded q m s a b) = motion q m (factors (s + copies q m (-a))) b := by
  rw [padded, factors_add, copies_factors, motion, ← Finset.prod_pow]
  rfl

private theorem fits_pairs (a : Fin g → R) (I : Finset (Fin g)) :
    Fits (2*I.card) 0 (∏ i ∈ I, (X+C (a i))*(X-C (a i))) := by
  induction I using Finset.induction_on with
  | empty => simpa using fits_const (1:R)
  | @insert i I hi ih =>
    have pair : Fits 2 0 ((X+C (a i))*(X-C (a i))) := by
      rw [← sq_sub_sq, ← map_pow, sub_eq_add_neg, ← map_neg]
      exact (fits_pow 2).add ((fits_const _).enlarge (by decide) (by decide))
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm]
    exact pair.mul ih

private theorem initial {G : R[X]} {s : Multiset R} (hπ : (q:K) = 0)
    (a : Fin g → R) (hm : 1 ≤ m) (fit : Fits (2*q) 0 G)
    (p : Marked π q G (factors s) s.card m 0) :
    Marked π q G (motion q m (factors (s + copies q m (-a))) a) (s.card+2*g*q^m) m 0 := by
  have h : motion q m (factors (s + copies q m (-a))) a =
      factors s * (∏ i, (X+C (a i))*(X-C (a i)))^(q^m:ℕ) := by
    rw [← padded_factors]
    simp only [padded, factors_add, copies_factors, Pi.neg_apply, map_neg, sub_neg_eq_add,
      Finset.prod_mul_distrib, mul_pow, mul_assoc]
  have pairs := fits_pairs a Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at pairs
  have hpair : Marked π q G ((∏ i, (X+C (a i))*(X-C (a i)))^(q^m:ℕ)) (2*g*q^m) m 0 :=
    Marked.exact (Q:=0) ⟨pairs.pow _, fits_zero _ _⟩ rfl
  rw [h]
  simpa only [add_zero] using p.mul hπ hpair fit hm

variable [IsAdicComplete (Ideal.span {(q:R)}) R]

/-- Any g centers with distinct squared residues suffice. -/
theorem padded_limit (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ x, π x = 0 ↔ (q:R) ∣ x) (hπ : (q:K)=0)
    (a : Fin g → R) (ha : Function.Injective (fun i => π (a i)^2))
    {G : R[X]} (hG : (q:R[X]) ∣ G-1) (fit : Fits (2*q) 0 G) (hm : 1 ≤ m)
    {s : Multiset R} (p : Marked π q G (factors s) s.card m 0) :
    ∃ (b : Fin g → R) (P Q : R[X]), (∀ i, π (b i) = π (a i)) ∧
      Shape q (padded q m s a b).card P Q ∧ Exact q G (factors (padded q m s a b)) P Q := by
  have : Nontrivial R := Function.Surjective.nontrivial surj
  have mon : (red π (motion q m (factors (s + copies q m (-a))) a)).Monic := by
    rw [← padded_factors]
    exact (factors_monic _).map π
  have deg : (red π (motion q m (factors (s + copies q m (-a))) a)).natDegree =
      s.card+2*g*q^m := by
    rw [← padded_factors]
    exact ((factors_monic _).natDegree_map π).trans ((factors_degree _).trans (padded_card ..))
  have hn : 2*g ≤ s.card+2*g*q^m := by
    have h := Nat.mul_le_mul_left (2*g) (Nat.one_le_pow m q (by omega))
    omega
  obtain ⟨b,P,Q,hb,sh,e⟩ := motion_limit hg hgpos surj ker hπ ha hn mon deg hG
    (initial hπ a hm fit p)
  exact ⟨b,P,Q,hb,by rw [padded_card]; exact sh, by rw [padded_factors]; exact e⟩

theorem center_limit [CharP K q] (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ x, π x = 0 ↔ (q:R) ∣ x) {G : R[X]} (hG : (q:R[X]) ∣ G-1)
    (fit : Fits (2*q) 0 G) (hm : 1 ≤ m) {s : Multiset R}
    (p : Marked π q G (factors s) s.card m 0) :
    ∃ (b : Fin g → R) (P Q : R[X]), (∀ i, π (b i) = π (centers g i)) ∧
      Shape q (padded q m s (centers g) b).card P Q ∧
      Exact q G (factors (padded q m s (centers g) b)) P Q := by
  apply padded_limit hg hgpos surj ker (CharP.cast_eq_zero K q) (centers g) _ hG fit hm p
  simpa only [centers, map_natCast] using
    VariableGaps.centers_injective K q (g:=g) (by omega)

#print axioms padded_prod
#print axioms padded_limit
#print axioms center_limit
end
end Proofs.Beal.VariableCusp
