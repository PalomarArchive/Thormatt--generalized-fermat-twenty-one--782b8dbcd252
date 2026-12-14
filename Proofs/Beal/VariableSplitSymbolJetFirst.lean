module

public import Proofs.Beal.VariableSplitSymbolJetWedge
public import Proofs.Beal.VariableSplitSymbolJetRaw
public import Proofs.Beal.VariableSplitFiltrationLFamily
public import Proofs.Beal.VariableSplitFiltrationLPrincipal
import Mathlib.Tactic

/-! # The corrected local primitive and its residue

The base-field correction keeps the determinant involving torsion
separate. This gives precisely the divisibility condition needed to
divide the lifted, root-dependent expression by p.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetFirst
open VariableSplitSymbolJetBound VariableSplitSymbolJetPole VariableSplitSymbolJetWedge
  VariableSplitSymbolJetPlace VariableSplitSymbolJetSymbol VariableSplitFiltrationTop
  VariableSplitFiltrationLFamily VariableSplitSymbolTorsionLift
  VariableSplitFiltrationFirst
noncomputable section
set_option maxHeartbeats 1300000

variable {p h m N M k : ℕ} [Fact p.Prime] {K : Type*} [Field K]
  {P : Place K p} {x : K} {a : Entry p h N}

def half (p : ℕ) : ZMod (p^2) := -(↑(p^2/2:ℕ))

omit [Fact p.Prime] in
theorem twice (j : Window p h m N) : 2*half p=1 := by
  have odd : Odd p := j.prime.odd_iff.mpr (by have := j.high;have := j.low;have := j.ram;omega)
  have e : p^2 = 2*(p^2/2)+1 := by
    obtain ⟨k,hk⟩ := (show Odd (p^2) from odd.pow)
    omega
  have t : ((p^2:ℕ):ZMod (p^2))=0 := ZMod.natCast_self _
  conv_lhs at t => arg 1; rw [e]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at t
  unfold half
  linear_combination -t

def V (P : Place K p) (x : K) : ZMod (p^2) := ((P.v x).untopD 0 : ℤ)

def D (P : Place K p) (j : Window p h m N) (x : K) : ZMod (p^2) :=
  m * VariableSplitSymbolJetRaw.D P j x -
    half p * core m (fun i => Lchar P j i x) (fun i => Lchar P j i (1-x)) +
    VariableSplitFiltrationStep.wedge (V P) (Lchar P j m) x

theorem double_D (P : Place K p) (j : Window p h m N) (x : K) :
    2 * D P j x = 2*m * VariableSplitSymbolJetRaw.D P j x -
      core m (fun i => Lchar P j i x) (fun i => Lchar P j i (1-x)) +
      2 * VariableSplitFiltrationStep.wedge (V P) (Lchar P j m) x := by
  rw [D,mul_add,mul_sub,←mul_assoc,←mul_assoc,twice j,one_mul]

omit [Fact p.Prime] in
theorem V_model (u : Models P a x) : V P x = a.v := by simp [V,u.value]

theorem L_model (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (u : Models P a x) (lo : 2≤k) (hi : k≤m) :
    red (Lchar P j k x) = low p a.f k := by
  rw [model j ram u lo hi]
  exact (Reads.uniq ⟨integral j a.logs lo hi,rfl⟩
    ((small j a.logs hi).eq (modp j a.logs lo hi)))

theorem core_model (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    {b : Entry p h N} (u : Models P a x) (v : Models P b (1-x)) :
    red (core m (fun i => Lchar P j i x) (fun i => Lchar P j i (1-x))) =
      core m (low p a.f) (low p b.f) := by
  rw [core,core,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_Ico.mp hi
  unfold det
  rw [map_mul,map_natCast,map_sub,map_mul,map_mul,
    L_model j ram u this.1 (by omega),L_model j ram v (by omega) (by omega),
    L_model j ram v this.1 (by omega),L_model j ram u (by omega) (by omega)]

theorem in_models (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    {b : Entry p h N} (u : Models P a x) (v : Models P b (1-x)) (e : a.val+b.val=1) :
    red (D P j x) = det (low p a.f) (low p b.f) (m-1) 1 := by
  have lo : 2≤m := by have := j.low;omega
  have two : (2:ZMod p)≠0 := by
    have t := congrArg red (twice j)
    rw [map_mul,map_ofNat,map_one] at t
    exact left_ne_zero_of_mul_eq_one t
  apply mul_left_cancel₀ two
  rw [←show red (2:ZMod (p^2))=2 by rw [map_ofNat],←map_mul,double_D,map_add,map_sub,
    map_mul,map_mul,map_ofNat,map_natCast,VariableSplitSymbolJetRaw.value P j ram u v e,
    VariableSplitSymbolJetWedge.first,core_model j ram u v,
    VariableSplitFiltrationStep.wedge,V_model u,V_model v,map_mul,map_ofNat,map_sub,map_mul,
    map_mul,map_intCast,map_intCast,L_model j ram v lo le_rfl,L_model j ram u lo le_rfl]
  ring

theorem R_model (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (u : Models P a x) : R P x = low p a.f 1 := by
  rw [VariableSplitFiltrationLPrincipal.R_models j ram u]
  exact (low_read (VariableSplitFiltrationLCoeff.low j a.logs (k:=1)
    (by have := j.low;omega))).choose_spec

theorem first (j : Window p h m N) (ram : P.π^(p-1)= -(p:K)) (w : Window p h (m-1) M)
    (hx : x≠0) (hy : 1-x≠0) :
    red (D P j x) = red (VariableSplitFiltrationLCharacter.L P w x) * R P (1-x) -
      red (VariableSplitFiltrationLCharacter.L P w (1-x)) * R P x := by
  obtain ⟨a⟩ := VariableSplitSymbolJetRaw.exists_pair P j hx hy
  have hi := Nat.sub_le m 1
  have lo : 2≤m-1 := by have := j.low;omega
  rw [in_models j ram a.left a.right a.eq,←restrict j w ram hi,
    L_model j ram a.left lo hi,L_model j ram a.right lo hi,
    R_model j ram a.left,R_model j ram a.right]
  rfl

#print axioms first
end
end Proofs.Beal.VariableSplitSymbolJetFirst
