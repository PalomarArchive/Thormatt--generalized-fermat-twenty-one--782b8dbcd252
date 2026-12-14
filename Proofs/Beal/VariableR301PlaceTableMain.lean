module

public import Proofs.Beal.VariableR301PlaceTableRaw
public import Proofs.Beal.VariableR301PlaceTableLog
public import Proofs.Beal.VariableSplitSymbolJetWedge
import Mathlib.Tactic

/-! # Natural-number evaluation of the conductor 301 table

The three outputs are the corrected primitive on a pair of units
and its two weight-(m−1) logarithms. Every modular subtraction in the
implementation uses 1848 for −1, so all intermediate values are naturals.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceTableMain
open VariableR301PlaceTable VariableR301PlaceTableLog VariableR301PlaceTableRaw
  VariableSplitSymbolJetWedge
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

abbrev Row := ℕ → ℕ

def lift (s : Row) : T := fun i => s i

def D (m : ℕ) (s t : T) : Z := m*raw m s t-925*core m (L s) (L t)

def step (t : Row) (b n : ℕ) : ℕ :=
  if n=0 then 43^b*t 0
  else if 43 ∣ n then 43^(b-1)*t n*inv (n/43)
  else 43^b*t n*inv n

def sumN (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i a => a+f i) n

def logN (t : Row) (k : ℕ) : ℕ :=
  (step t 0 k + 1848*step t 1 (k+42) + step t 2 (k+84))%1849

def convN (s t : Row) (b n : ℕ) : ℕ :=
  sumN (fun i => step s b i * t (n-i)) n

def topN (m : ℕ) (s t : Row) : ℕ :=
  step s 2 43 * t (m+41) + step s 2 86 * t (m-2)

def rawN (m : ℕ) (s t : Row) : ℕ :=
  ((convN s t 0 m+1848*convN t s 0 m)*inv m +
   1848*((convN s t 1 (m+42)+1848*convN t s 1 (m+42))*inv (m+42)) +
   (topN m s t +1848*topN m t s)*inv (m+84))*925

def coreN (m : ℕ) (s t : Row) : ℕ :=
  sumN (fun i => if i<2 then 0 else
    (m-i)*(logN s i*logN t (m-i)+1848*(logN t i*logN s (m-i)))) (m-1)

def values (m : ℕ) (s t : Row) : ℕ × ℕ × ℕ :=
  ((m*rawN m s t+1848*(925*coreN m s t))%1849,logN s (m-1),logN t (m-1))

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
  rw [cast_step,cast_step,cast_step,show (1848:Z)= -1 by decide,neg_one_mul,←sub_eq_add_neg]

theorem cast_conv (s t : Row) (b n : ℕ) :
    (convN s t b n:Z)=conv (lift s) (lift t) b n := by
  rw [convN,cast_sum,VariableR301PlaceTableRaw.conv]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul,cast_step]
  rfl

variable (m : ℕ)

theorem cast_top (s t : Row) : (topN m s t:Z)=top m (lift s) (lift t) := by
  rw [topN,top]
  push_cast
  rw [cast_step,cast_step]
  rfl

theorem cast_raw (s t : Row) : (rawN m s t:Z)=raw m (lift s) (lift t) := by
  rw [rawN,raw]
  push_cast
  simp only [cast_conv,cast_top,show (1848:Z)= -1 by decide,neg_one_mul,sub_eq_add_neg]

theorem cast_core (s t : Row) :
    (coreN m s t:Z)=core m (L (lift s)) (L (lift t)) := by
  rw [coreN,cast_sum,core]
  have sub : Finset.Ico 2 (m-1) ⊆ Finset.range (m-1) :=
    fun _ h => Finset.mem_range.mpr (Finset.mem_Ico.mp h).2
  rw [←Finset.sum_subset sub]
  · apply Finset.sum_congr rfl
    intro i hi
    have e := Finset.mem_Ico.mp hi
    rw [ite_eq_right (not_lt.mpr e.1),Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_mul,cast_log,cast_log,cast_log,cast_log,Nat.cast_ofNat,
      show (1848:Z)= -1 by decide,neg_one_mul,←sub_eq_add_neg,det]
  · intro i hi x
    simp only [Finset.mem_range,Finset.mem_Ico] at hi x
    rw [ite_eq_left (by omega),Nat.cast_zero]

theorem evaluate (s t : Row) :
    D m (lift s) (lift t)=(values m s t).1 ∧
    L (lift s) (m-1)=(values m s t).2.1 ∧ L (lift t) (m-1)=(values m s t).2.2 := by
  unfold values D
  refine ⟨?_,(cast_log s (m-1)).symm,(cast_log t (m-1)).symm⟩
  change _=(((m*rawN m s t+1848*(925*coreN m s t))%1849:ℕ):Z)
  rw [ZMod.natCast_mod]
  push_cast
  rw [cast_raw,cast_core,show (1848:Z)= -1 by decide,neg_one_mul,←sub_eq_add_neg]

theorem range (s t : Row) : (values m s t).1<1849 ∧ (values m s t).2.1<1849 ∧
    (values m s t).2.2<1849 :=
  ⟨Nat.mod_lt _ (by decide : 0<1849),Nat.mod_lt _ (by decide : 0<1849),
    Nat.mod_lt _ (by decide : 0<1849)⟩

#print axioms evaluate
end Proofs.Beal.VariableR301PlaceTableMain
