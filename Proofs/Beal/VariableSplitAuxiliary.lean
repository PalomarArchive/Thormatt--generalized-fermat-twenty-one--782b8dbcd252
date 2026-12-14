module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Second character at the auxiliary prime 463

An exact projective test over the quadratic extension of the residue
field. The pole of the fractional parameter has the neutral character,
as does the zero of its numerator.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitAuxiliary

set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

scoped instance : Fact (Nat.Prime 463) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 29) := ⟨by decide⟩
abbrev F := ZMod 463
scoped instance nonsquare : Fact (∀ r : F, r^2 ≠ 3 + 0*r) := ⟨by decide +kernel⟩
abbrev A := QuadraticAlgebra F 3 0

scoped instance : Fintype A :=
  Fintype.ofEquiv (F × F) (QuadraticAlgebra.equivProd (3 : F) 0).symm

theorem card : Fintype.card A = 463^2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (3 : F) 0),Fintype.card_prod,
    ZMod.card,sq]

theorem fermat {x : A} (h : x ≠ 0) : x^(463^2-1) = 1 := by
  rw [← card]
  exact FiniteField.pow_card_sub_one_eq_one x h

def z : F := 34
def xi : A := ⟨391,332⟩

theorem z_prim : IsPrimitiveRoot z 7 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))

theorem xi_prim : IsPrimitiveRoot xi 29 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide +kernel) (by decide))

abbrev Pair := ℕ × ℕ

def ev (x : Pair) : A := ⟨x.1,x.2⟩

def add (x y : Pair) : Pair :=
  ((x.1+y.1)%463, (x.2+y.2)%463)

def sub (x y : Pair) : Pair :=
  ((x.1+463-y.1%463)%463, (x.2+463-y.2%463)%463)

def mul (x y : Pair) : Pair :=
  ((x.1*y.1+3*(x.2*y.2))%463, (x.1*y.2+x.2*y.1)%463)

def scale (n : ℕ) (x : Pair) : Pair := ((n*x.1)%463,(n*x.2)%463)

def binary (x : Pair) : ℕ → ℕ → Pair
  | 0, _ => (1,0)
  | k+1, n =>
    let y := binary x k (n/2)
    let z := mul y y
    if n%2 = 0 then z else mul z x

def pow (x : Pair) (n : ℕ) : Pair := binary x (n.log2+1) n

theorem ev_zero : ev (0,0) = 0 := by simp [ev]
theorem ev_one : ev (1,0) = 1 := by simp [ev]

theorem ev_add (x y : Pair) : ev (add x y) = ev x + ev y := by
  apply QuadraticAlgebra.ext <;> simp [ev,add,ZMod.natCast_mod]

theorem ev_sub (x y : Pair) : ev (sub x y) = ev x - ev y := by
  have h₁ : y.1%463 ≤ x.1+463 := by omega
  have h₂ : y.2%463 ≤ x.2+463 := by omega
  apply QuadraticAlgebra.ext <;> simp [ev,sub,ZMod.natCast_mod,Nat.cast_sub h₁,Nat.cast_sub h₂,
    show (463 : F) = 0 by decide]

theorem ev_mul (x y : Pair) : ev (mul x y) = ev x * ev y := by
  apply QuadraticAlgebra.ext <;> simp [ev,mul,ZMod.natCast_mod]
  ring

theorem ev_scale (n : ℕ) (x : Pair) : ev (scale n x) = (n : A) * ev x := by
  apply QuadraticAlgebra.ext <;> simp [ev,scale,ZMod.natCast_mod]

private theorem ev_binary (x : Pair) (k n : ℕ) (h : n < 2^k) :
    ev (binary x k n) = ev x ^ n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [binary,ev_one,show n=0 by omega,pow_zero]
  | succ k ih =>
    rw [pow_succ] at h
    have small : n/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    rw [binary]
    split
    · rw [ev_mul,ih _ small,←pow_add,show n/2+n/2 = n by omega]
    · rw [ev_mul,ev_mul,ih _ small,←pow_add,←pow_succ,show n/2+n/2+1 = n by omega]

theorem ev_pow (x : Pair) (n : ℕ) : ev (pow x n) = ev x ^ n := by
  apply ev_binary
  by_cases hn : n = 0
  · exact hn ▸ (by decide : 0 < 2 ^ (Nat.log2 0 + 1))
  exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

theorem ev_xi : ev (391,332) = xi := by rfl

theorem ev_base (n : ℕ) : ev (n,0) = algebraMap F A (n : F) := by
  apply QuadraticAlgebra.ext <;> simp [ev]

/-- The inverse exponent of 29 modulo 462 is 239. -/
def root (t : F) : F := t^239

theorem root_pow (t : F) : root t ^ 29 = t := by
  by_cases ht : t = 0
  · simp [root,ht]
  rw [root,← pow_mul,show 239*29 = (463-1)*15+1 by decide,pow_succ,pow_mul,
    ZMod.pow_card_sub_one_eq_one ht,one_pow,one_mul]

theorem pow_root (u : F) : root (u^29) = u := by
  rw [root,← pow_mul,Nat.mul_comm, pow_mul]
  exact root_pow u

/-- The second character product on a rational 29th root. -/
def G (u : F) : A :=
  ∏ i ∈ Finset.range 28, (1 - xi^(i+1) * algebraMap F A u)^(i+1)

def symbol (r a b : F) : A :=
  G (root (-(b+a*r)/(a+b*r))) ^ 7392

theorem symbol_of_root {r a b u : F} (h : u^29 = -(b+a*r)/(a+b*r)) :
    symbol r a b = G u ^ 7392 := by
  rw [symbol,← h,pow_root]

theorem pole (r a b : F) (h : a+b*r = 0) : symbol r a b = 1 := by
  simp [symbol,h,root,G]

theorem symbol_scale (r a b c : F) (hc : c ≠ 0) :
    symbol r (c*a) (c*b) = symbol r a b := by
  rw [symbol,symbol,show -(c*b+c*a*r) = c * -(b+a*r) by ring,
    show c*a+c*b*r = c * (a+b*r) by ring,mul_div_mul_left _ _ hc]

-- All arithmetic in the finite check is carried out on natural pairs.
private def product (u : ℕ) : ℕ → Pair
  | 0 => (1,0)
  | n+1 =>
    let f := sub (1,0) (mul (pow (391,332) (n+1)) (u,0))
    mul (product u n) (pow f (n+1))

private theorem product_eq (u n : ℕ) :
    ev (product u n) =
    ∏ i ∈ Finset.range n, (1 - xi^(i+1) * algebraMap F A (u:F))^(i+1) := by
  induction n with
  | zero => rw [product,ev_one,Finset.range_zero,Finset.prod_empty]
  | succ n ih =>
    simp only [product,ev_mul,ev_pow,ev_sub,ev_xi,ev_base,Nat.cast_one,map_one,ih,
      Finset.prod_range_succ]

private def fast (r a b : F) : A :=
  ev (pow (product (root (-(b+a*r)/(a+b*r))).val 28) 7392)

private theorem symbol_eq_fast (r a b : F) : symbol r a b = fast r a b := by
  rw [fast,ev_pow,product_eq,ZMod.natCast_zmod_val]
  rfl

theorem reference :
    symbol z 1 0 = xi^28 ∧ symbol (z^2) 1 0 = xi^8 ∧ symbol (z^3) 1 0 = xi^28 := by
  simp only [symbol_eq_fast]
  decide +kernel

theorem diagonals :
    (symbol z 1 1 = 1 ∧ symbol (z^2) 1 1 = 1 ∧ symbol (z^3) 1 1 = 1) ∧
    (symbol z 1 (-1) = 1 ∧ symbol (z^2) 1 (-1) = 1 ∧ symbol (z^3) 1 (-1) = 1) := by
  simp only [symbol_eq_fast]
  decide +kernel

private abbrev Check (a b : F) : Prop :=
  (fast z a b = xi^28 → fast (z^2) a b = xi^8 → fast (z^3) a b = xi^28 → b = 0) ∧
  (fast z a b = 1 → fast (z^2) a b = 1 → a = b ∨ a = -b)

private theorem blocks : ∀ i : Fin 22, ∀ j : Fin 22,
    Check 1 ((i.val*22+j.val : ℕ) : F) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem affine (b : F) : Check 1 b := by
  have h := blocks ⟨b.val/22,by have : b.val < 463 := b.val_lt; omega⟩
    ⟨b.val%22,by omega⟩
  change Check 1 ((b.val/22*22+b.val%22 : ℕ) : F) at h
  rw [Nat.div_add_mod',ZMod.natCast_zmod_val] at h
  exact h

private theorem projective (a b : F) : Check a b := by
  have scale (c x y : F) (hc : c ≠ 0) (h : Check x y) : Check (c*x) (c*y) := by
    simp only [Check,← symbol_eq_fast, symbol_scale _ _ _ _ hc] at h ⊢
    refine ⟨fun h₁ h₂ h₃ => ?_,fun h₁ h₂ => ?_⟩
    · rw [h.1 h₁ h₂ h₃,mul_zero]
    · rcases h.2 h₁ h₂ with e|e
      · exact .inl (by rw [e])
      · exact .inr (by rw [e,mul_neg])
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      simp [Check]
    simpa only [mul_one,mul_zero] using scale b 0 1 hb (by decide +kernel)
  simpa only [mul_one,mul_div_cancel₀ _ ha] using scale a 1 (b/a) ha (affine _)

theorem axis {a b : F} (h₁ : symbol z a b = symbol z 1 0)
    (h₂ : symbol (z^2) a b = symbol (z^2) 1 0)
    (h₃ : symbol (z^3) a b = symbol (z^3) 1 0) : b = 0 := by
  have h := (projective a b).1
  simp only [← symbol_eq_fast] at h
  exact h (h₁.trans reference.1) (h₂.trans reference.2.1) (h₃.trans reference.2.2)

theorem neutral {a b : F} (h₁ : symbol z a b = 1)
    (h₂ : symbol (z^2) a b = 1) : a = b ∨ a = -b := by
  have h := (projective a b).2
  simp only [← symbol_eq_fast] at h
  exact h h₁ h₂

#print axioms root_pow
#print axioms pow_root
#print axioms reference
#print axioms diagonals
#print axioms symbol_of_root
#print axioms symbol_scale
#print axioms pole
#print axioms axis
#print axioms neutral
#print axioms z_prim
#print axioms fermat
#print axioms xi_prim
#print axioms ev_mul
#print axioms ev_sub
#print axioms ev_pow

end Proofs.Beal.VariableSplitAuxiliary
