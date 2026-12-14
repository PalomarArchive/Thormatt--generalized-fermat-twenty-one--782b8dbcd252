module

public import Proofs.Beal.VariableSplitSymbolJetPlace
public import Proofs.Beal.VariableSplitSymbolCorrectedFive
import Mathlib.Tactic

/-! # A local primitive satisfying the five-term relation modulo p²

Lift both scaled arguments and 1 at once. The five basic differences
have Laurent entries with the correct valuations and compatible unit
parts. The signed sum of rational jets is zero, and independence
transfers the result to the local field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetRaw
open VariableSplitFiltrationTop VariableSplitFiltrationReduce
open VariableSplitSymbolJetPolynomial VariableSplitSymbolJetSymbol
open VariableSplitSymbolJetBound VariableSplitSymbolJetLog
open VariableSplitSymbolJetApprox VariableSplitSymbolJetPlace
open VariableSplitSymbolJetResidue
open Polynomial
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

variable {p h m N n d : ℕ} {K : Type*} [Field K] {x y : K} {F G : ℤ[X]}

structure Pair (P : Place K p) (h N : ℕ) (x : K) where
  l : Entry p h N
  r : Entry p h N
  left : Models P l x
  right : Models P r (1-x)
  eq : l.val + r.val = 1

variable [Fact p.Prime] (P : Place K p) (j : Window p h m N)

open Classical in
def D (x : K) : ZMod (p^2) :=
  if e : Nonempty (Pair P h N x) then
    eval j (Classical.choice e).l (Classical.choice e).r
  else 0

theorem value (ram : P.π^(p-1) = -(p:K)) {a b : Entry p h N}
    (s : Models P a x) (t : Models P b (1-x)) (e : a.val+b.val=1) :
    D P j x = eval j a b := by
  have z : Nonempty (Pair P h N x) := ⟨a,b,s,t,e⟩
  rw [D,dite_eq_left z]
  let r := Classical.choice z
  exact VariableSplitSymbolJetResidue.same j e r.eq
    (s.same j ram r.left) (t.same j ram r.right)

include j
private theorem single (u : Precise P h d n x) (v : Precise P h d n (1-x))
    (dF : Digits p F) (a : Near P (P.π^d*x-ev P F) n) :
    ∃ r : Pair P h N x, r.l.val = form F / (inc PowerSeries.X)^d := by
  have hh := Nat.zero_lt_of_lt j.high
  have da : Digits p 0 := fun _ => ⟨0,(Fact.out : p.Prime).pos,by simp⟩
  obtain ⟨l⟩ := difference hh u dF da (by rwa [sub_zero])
  have ex : Near P (P.π^d*(1-x)-ev P (X^d-F)) n := by
    rw [map_sub,map_pow,ev_X,mul_sub,mul_one,
      show P.π^d-P.π^d*x-(P.π^d-ev P F) = -(P.π^d*x-ev P F) by ring,Near,P.v.map_neg]
    exact a
  obtain ⟨r⟩ := difference hh v (digits_X d) dF ex
  have eq : (l.entry j).val + (r.entry j).val = 1 := by
    rw [l.value,r.value,sub_zero,map_sub,map_pow,form_X,←add_div,add_sub_cancel,
      div_self (pow_ne_zero d t_ne)]
  exact ⟨⟨l.entry j,r.entry j,approx j l,approx j r,eq⟩,by
    change (l.entry j).val = _
    rw [l.value,sub_zero]⟩

theorem exists_pair (hx : x ≠ 0) (ha : 1-x ≠ 0) :
    Nonempty (Pair P h N x) := by
  classical
  obtain ⟨d,n,hp⟩ := precise P h {x,1-x} (by simp [hx,ha])
  have px := hp x (by simp)
  obtain ⟨F,df,hf⟩ := digit_polynomial P n px.ok
  obtain ⟨r,_⟩ := single P j px (hp (1-x) (by simp)) df hf
  exact ⟨r⟩

theorem simultaneous (hx : x ≠ 0) (ha : 1-x ≠ 0)
    (hy : y ≠ 0) (hb : 1-y ≠ 0) (ne : x ≠ y) :
    ∃ (a : Pair P h N x) (b : Pair P h N y) (t : Entry p h N),
      Models P t (x-y) ∧ a.l.val-b.l.val=t.val := by
  classical
  obtain ⟨d,n,hp⟩ := precise P h {x,1-x,y,1-y,x-y} (by simp [hx,ha,hy,hb,sub_ne_zero.mpr ne])
  have px := hp x (by simp)
  have py := hp y (by simp)
  obtain ⟨F,df,hf⟩ := digit_polynomial P n px.ok
  obtain ⟨G,dg,hg⟩ := digit_polynomial P n py.ok
  obtain ⟨a,ea⟩ := single P j px (hp (1-x) (by simp)) df hf
  obtain ⟨b,eb⟩ := single P j py (hp (1-y) (by simp)) dg hg
  have pt := hp (x-y) (by simp)
  obtain ⟨_,_,_,et⟩ := pt.sub hf hg
  obtain ⟨t⟩ := difference (Nat.zero_lt_of_lt j.high) pt df dg et
  exact ⟨a,b,t.entry j,approx j t,by rw [ea,eb,t.value,map_sub,sub_div]⟩

/-- Any nontrivial characteristic-zero place with the given prime
residue field and tame uniformizer admits the finite primitive. -/
theorem raw (ram : P.π^(p-1) = -(p:K)) :
    VariableSplitSymbolCorrectedFive.Raw (D P j) := by
  intro x y hx ha hy hb ne
  obtain ⟨a,b,t,ht,et⟩ := simultaneous P j hx ha hy hb ne
  obtain ⟨r,s,z⟩ := VariableSplitSymbolJetFive.pairs a.eq b.eq et
  have u := ht.div a.left
  have v := ht.div (a.left.mul b.right)
  have w := ht.div b.right
  rw [show (x-y)/x = 1-y/x by field_simp] at u
  rw [show (x-y)/(x*(1-y)) = 1-y*(1-x)/(x*(1-y)) by field_simp;ring] at v
  rw [show (x-y)/(1-y) = 1-(1-x)/(1-y) by field_simp;ring] at w
  rw [value P j ram a.left a.right a.eq,value P j ram b.left b.right b.eq,
    value P j ram (b.left.div a.left) u r,
    value P j ram ((b.left.mul a.right).div (a.left.mul b.right)) v s,
    value P j ram (a.right.div b.right) w z]
  exact VariableSplitSymbolJetResidue.five j a.l b.l a.r b.r t

#print axioms value
#print axioms exists_pair
#print axioms simultaneous
#print axioms raw
end
end Proofs.Beal.VariableSplitSymbolJetRaw
