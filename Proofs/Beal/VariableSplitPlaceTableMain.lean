module

public import Proofs.Beal.VariableSplitPlaceTableRaw
public import Proofs.Beal.VariableSplitPlaceTableLog
public import Proofs.Beal.VariableSplitSymbolJetWedge
import Mathlib.Tactic

/-! # Natural-number evaluation of the conductor 203 table

The three outputs are the corrected primitive on a pair of units
and its two weight-18 logarithms. Every modular subtraction in the
implementation uses 840 for −1, so all intermediate values are naturals.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceTableMain
open VariableSplitPlaceTable VariableSplitPlaceTableLog VariableSplitPlaceTableRaw
  VariableSplitSymbolJetWedge
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

abbrev Row := ℕ → ℕ

def lift (s : Row) : T := fun i => s i

def D (s t : T) : Z := 19*raw s t-421*core 19 (L s) (L t)

def step (t : Row) (b n : ℕ) : ℕ :=
  if n=0 then 29^b*t 0
  else if 29 ∣ n then 29^(b-1)*t n*inv (n/29)
  else 29^b*t n*inv n

def sumN (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i a => a+f i) n

def logN (t : Row) (k : ℕ) : ℕ :=
  (step t 0 k + 840*step t 1 (k+28) + step t 2 (k+56))%841

def convN (s t : Row) (b n : ℕ) : ℕ :=
  sumN (fun i => step s b i * t (n-i)) n

def topN (s t : Row) : ℕ :=
  step s 2 29 * t 46 + step s 2 58 * t 17

def rawN (s t : Row) : ℕ :=
  ((convN s t 0 19+840*convN t s 0 19)*664 +
   840*((convN s t 1 47+840*convN t s 1 47)*340) +
   (topN s t +840*topN t s)*157)*421

def coreN (s t : Row) : ℕ :=
  sumN (fun i => if i<2 then 0 else
    (19-i)*(logN s i*logN t (19-i)+840*(logN t i*logN s (19-i)))) 18

def values (s t : Row) : ℕ × ℕ × ℕ :=
  ((19*rawN s t+840*(421*coreN s t))%841,logN s 18,logN t 18)

theorem cast_step (t : Row) (b n : ℕ) :
    (step t b n : Z)=scaled (lift t) b n := by
  unfold step scaled lift
  split
  · push_cast;rfl
  split <;> push_cast <;> rfl

theorem cast_sum (f : ℕ → ℕ) (n : ℕ) :
    (sumN f n : Z)=∑ i∈Finset.range n, (f i:Z) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [show sumN f (n+1)=sumN f n+f n from rfl,Nat.cast_add,ih,Finset.sum_range_succ]

theorem cast_log (s : Row) (k : ℕ) : (logN s k:Z)=L (lift s) k := by
  rw [logN,ZMod.natCast_mod,L]
  push_cast
  rw [cast_step,cast_step,cast_step,show (840:Z)= -1 by decide,neg_one_mul,←sub_eq_add_neg]

theorem cast_conv (s t : Row) (b n : ℕ) :
    (convN s t b n:Z)=conv (lift s) (lift t) b n := by
  rw [convN,cast_sum,VariableSplitPlaceTableRaw.conv]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul,cast_step]
  rfl

theorem cast_top (s t : Row) : (topN s t:Z)=top (lift s) (lift t) := by
  rw [topN,top]
  push_cast
  rw [cast_step,cast_step]
  rfl

theorem cast_raw (s t : Row) : (rawN s t:Z)=raw (lift s) (lift t) := by
  rw [rawN,raw]
  push_cast
  simp only [cast_conv,cast_top,show (840:Z)= -1 by decide,neg_one_mul,sub_eq_add_neg]

theorem cast_core (s t : Row) :
    (coreN s t:Z)=core 19 (L (lift s)) (L (lift t)) := by
  rw [coreN,cast_sum,core]
  have sub : Finset.Ico 2 (19-1) ⊆ Finset.range 18 := by decide
  rw [←Finset.sum_subset sub]
  · apply Finset.sum_congr rfl
    intro i hi
    have e := Finset.mem_Ico.mp hi
    rw [ite_eq_right (not_lt.mpr e.1),Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_mul,cast_log,cast_log,cast_log,cast_log,Nat.cast_ofNat,
      show (840:Z)= -1 by decide,neg_one_mul,←sub_eq_add_neg,det]
  · intro i hi x
    simp only [Finset.mem_range,Finset.mem_Ico] at hi x
    rw [ite_eq_left (by omega),Nat.cast_zero]

theorem evaluate (s t : Row) :
    D (lift s) (lift t)=(values s t).1 ∧
    L (lift s) 18=(values s t).2.1 ∧ L (lift t) 18=(values s t).2.2 := by
  unfold values D
  refine ⟨?_,(cast_log s 18).symm,(cast_log t 18).symm⟩
  change _=(((19*rawN s t+840*(421*coreN s t))%841:ℕ):Z)
  rw [ZMod.natCast_mod]
  push_cast
  rw [cast_raw,cast_core,show (840:Z)= -1 by decide,neg_one_mul,←sub_eq_add_neg]

theorem range (s t : Row) : (values s t).1<841 ∧ (values s t).2.1<841 ∧
    (values s t).2.2<841 :=
  ⟨Nat.mod_lt _ (by decide : 0<841),Nat.mod_lt _ (by decide : 0<841),
    Nat.mod_lt _ (by decide : 0<841)⟩

#print axioms evaluate
end Proofs.Beal.VariableSplitPlaceTableMain
