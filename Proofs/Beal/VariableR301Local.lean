module

public import Proofs.Beal.VariableOrbitLocalKernel
public import Proofs.Beal.VariableR301Orbit
import Mathlib.Tactic

/-! # The two possible exceptional unit characters at conductor 301

On the group C₃ × C₄₂ the involution translates the real orbit by (0,21).
The dual convolution recovers the difference across this involution, except
for the characters of weights 7 and 9. All flat relative unit classes lie
in the span of the corresponding two explicit character products.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301Local
open Polynomial VariableOrbitUnits VariableR301Orbit VariableOrbitLocalKernel
open VariableOrbitLocalMap (Flat)
open VariableOrbitLocalLog (pair term diff)
open VariableOrbitLocalRank (Missing)
open VariableDetection (relativeClass)
open VariableCover (PowerClasses)
open VariableLocalization (powerMap)
noncomputable section
scoped instance prime43 : Fact (Nat.Prime 43) := ⟨by decide⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1600

def J : H := (0,21)

theorem basic : Valid 301 (1-X) := by
  intro a
  have h := valid a
  rw [F,map_mul,map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

private theorem root : IsPrimitiveRoot (4 : ZMod 43) 7 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))

private theorem turn (i : H) : (place (i+J):ZMod 301) = (place i:ZMod 301)*85 := by
  rw [place_add,Units.val_mul,show (place J:ZMod 301)=85 by decide +kernel]

private theorem at_pow (a : ZMod 301) (k : ℕ) (hk : k<301) :
    (gen 301^a.val)^k = gen 301 ^ (a*k).val := by
  rw [←pow_mul,ZMod.val_mul,ZMod.val_natCast,Nat.mod_eq_of_lt hk,
    ←pow_eq_pow_mod _ (primitive 301).pow_eq_one]

private theorem correction (i : H) :
    realFactor valid (place i) / realFactor valid (place (i+J)) =
      realFactor basic (place i) / realFactor basic (place (i+J)) := by
  have h₇ : (place (i+J):ZMod 301)*7 = -((place i:ZMod 301)*7) := by
    rw [turn,mul_assoc,show (85:ZMod 301)*7= -7 by decide,mul_neg]
  have h₄₃ : (place (i+J):ZMod 301)*43 = (place i:ZMod 301)*43 := by
    rw [turn,mul_assoc,show (85:ZMod 301)*43=43 by decide]
  have p₇ (a : ZMod 301) : (gen 301^a.val)^7 = gen 301^(a*7).val := at_pow a 7 (by decide)
  have p₄₃ (a : ZMod 301) : (gen 301^a.val)^43 = gen 301^(a*43).val := at_pow a 43 (by decide)
  have p₁₄ (a : ZMod 301) : (gen 301^a.val)^14 = (gen 301^(a*7).val)^2 :=
    (pow_mul (gen 301^a.val) 7 2).trans (by rw [p₇])
  have p₈₆ (a : ZMod 301) : (gen 301^a.val)^86 = (gen 301^(a*43).val)^2 :=
    (pow_mul (gen 301^a.val) 43 2).trans (by rw [p₄₃])
  rw [div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [realFactor,Units.val_mul,factor_val,eval_F,map_sub,map_one,aeval_X,
    Units.val_neg,p₇,p₄₃,p₁₄,p₈₆,neg_mul,h₇,h₄₃,neg_neg]
  have eq (a b c d r s t u : O 301) :
      (a*r*s)*(b*t*u)*(c*d) = (a*b)*((c*t*s)*(d*r*u)) := by ring
  exact eq _ _ _ _ _ _ _ _

def χ (m : ℕ) (i : H) : ZMod 43 := 6^i.1.val * (3^m)^i.2.val

theorem mul (m : ℕ) (i j : H) : χ m (i+j) = χ m i * χ m j := by
  have a : (6:ZMod 43)^3 = 1 := by decide
  have b : ((3:ZMod 43)^m)^42 = 1 := by
    rw [pow_right_comm,show (3:ZMod 43)^42=1 by decide,one_pow]
  simp only [χ,Prod.fst_add,Prod.snd_add,ZMod.val_add,←pow_eq_pow_mod _ a,
    ←pow_eq_pow_mod _ b,pow_add]
  ac_rfl

def line (m : ℕ) := character valid place (χ m)

theorem weight {σ : E 301 ≃+* E 301} (hs : σ (generator 301) = generator 301 ^ 218)
    (m : ℕ) : powerMap 43 σ.toRingHom (line m) = line m ^ ((3:ZMod 43)^m).val := by
  have h : σ (generator 301) = generator 301 ^ (place (0,1):ZMod 301).val := by
    rw [show (place (0,1):ZMod 301).val=218 by decide +kernel,hs]
  have e := eigen valid place_add (0,1) h (χ m) (mul m)
  rw [show χ m (0,1) = 3^m by simp [χ,show (1:ZMod 42).val = 1 by decide]] at e
  exact e

def ψ (i : Fin 2) := χ (7 + 2*i.val)

private def digit (x : ℕ) (i : H) : ZMod 43 :=
  ((x / 43^(42*i.1.val+i.2.val) % 43 : ℕ) : ZMod 43)

private def first := digit
  35610946608128143290512041667712308702757234079763611911946863271642912684900544380502374042539778424627641333033483301108586209098043659523853051103627037369175920481994938567060516184565001589235619408327

private def row := digit
  5603528050529240038993469717337452291473888734701546282031803832732316694453717857519594964344380004059551426590717190002388988425864450000598577592941424936810512435331221663687410656551959556325628381951

private def dual := digit
  706943424969066856527913907790955058664763660752371967891562230934685889415193889241550044879651977488992336437960551452950020011960297891476454229149203798082785562741

private def fast (a : ℕ) : ZMod 43 :=
  -(a:ZMod 43)*(1-4^(a%7))⁻¹ *
    ∑ i ∈ Finset.range 43, (4:ZMod 43)^(a*(i+1)%7) *
      (diff 43 (a*(i+1)+1) - diff 43 (a*(i+1)))

private theorem short (a : ℕ) : term (4:ZMod 43) a = fast a := by
  unfold term fast
  simp_rw [←pow_eq_pow_mod _ root.pow_eq_one]

private def calcPair (i : H) : ZMod 43 :=
  fast (place i:ZMod 301).val + fast (-(place i:ZMod 301)).val

private theorem check₀ : ∀ j : ZMod 42, calcPair (0,j) = first (0,j) := by decide +kernel

private theorem check₁ : ∀ j : ZMod 42, calcPair (1,j) = first (1,j) := by decide +kernel
private theorem check₂ : ∀ j : ZMod 42, calcPair (2,j) = first (2,j) := by decide +kernel

private theorem three (i : ZMod 3) : i=0 ∨ i=1 ∨ i=2 :=
  (show ∀ j : ZMod 3, j=0 ∨ j=1 ∨ j=2 by decide) i

private theorem pair_row (i : H) : pair (4:ZMod 43) (place i:ZMod 301) = first i := by
  rw [pair,short,short]
  change calcPair i = first i
  obtain ⟨i,j⟩ := i
  rcases three i with rfl|rfl|rfl
  · exact check₀ j
  · exact check₁ j
  · exact check₂ j

private theorem row_spec : test (4:ZMod 43) place J = row := by
  funext i
  rw [test,pair_row,pair_row]
  exact (show ∀ k : H, first k - first (k+J) = row k by decide +kernel) i

private def lhs (d : H) := ∑ j, row (d+j)*dual j
private def rhs (d : H) : ZMod 43 := (if d=0 then 1 else 0) -
  (if d=J then 1 else 0) - 28*(χ 7 d + χ 9 d)

private theorem eq₀ : ∀ j : ZMod 42, lhs (0,j)=rhs (0,j) := by decide +kernel
private theorem eq₁ : ∀ j : ZMod 42, lhs (1,j)=rhs (1,j) := by decide +kernel
private theorem eq₂ : ∀ j : ZMod 42, lhs (2,j)=rhs (2,j) := by decide +kernel

private theorem missing : Missing (test (4:ZMod 43) place J) dual J 28 ψ := by
  rw [row_spec]
  refine ⟨by decide,fun i => mul (7+2*i.val),?_⟩
  rintro ⟨i,j⟩
  rw [Fin.sum_univ_two]
  change lhs (i,j) = rhs (i,j)
  rcases three i with rfl|rfl|rfl
  · exact eq₀ j
  · exact eq₁ j
  · exact eq₂ j

variable {j : E 301 ≃+* E 301} (hj : j (generator 301) = generator 301 ^ 216)

include hj in
theorem kernel (u : U 301) (hu : Flat 43 (rel j u : O 301)) :
    ∃ a b : ZMod 43, relativeClass 43 j u = line 7 ^ a.val * line 9 ^ b.val := by
  have h : j (generator 301) = generator 301 ^ (-(place J:ZMod 301)).val := by
    rw [show (-(place J:ZMod 301)).val = 216 by decide +kernel,hj]
  obtain ⟨v,eq⟩ := VariableOrbitLocalKernel.kernel valid (by decide : 301=7*43)
    (by decide) root basic place_add h (by decide) (by decide) (by decide +kernel)
    correction independent (size.trans (count (by decide))) missing u hu
  rw [Fin.prod_univ_two] at eq
  exact ⟨v 0,v 1,eq⟩

def possible (j : E 301 ≃+* E 301) : Set (PowerClasses 43 (E 301)) :=
  {y | ∃ u : U 301, Flat 43 (rel j u : O 301) ∧ relativeClass 43 j u = y}

include hj in
theorem cardinality : (possible j).Finite ∧ (possible j).ncard ≤ 43^2 := by
  rw [←Fintype.card_fin 2]
  apply bound (S:=possible j) (q:=43) (fun i : Fin 2 => line (7+2*i.val))
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨a,b,h⟩ := kernel hj u hu
  refine ⟨![a,b],?_⟩
  rw [Fin.prod_univ_two]
  exact h

#print axioms weight
#print axioms kernel
#print axioms cardinality
end
end Proofs.Beal.VariableR301Local
