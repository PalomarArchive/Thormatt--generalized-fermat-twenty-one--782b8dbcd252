module

public import Proofs.Beal.VariableR301PlaceTable
public import Proofs.Beal.VariableSplitSymbolJetRaw
import Mathlib.Tactic

/-! # Three finite convolutions for the primitive at conductor 301

For two units, the Euler derivative of the primitive involves only
the alternating product of a logarithm and a logarithmic derivative.
In degree m+84 only the two possible poles of the logarithm survive.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301PlaceTableRaw
open VariableR301PlaceTable VariableSplitSymbolJets VariableSplitSymbolJetBound
  VariableSplitSymbolJetPlace VariableSplitFiltrationTop VariableSplitSymbolVariation
  VariableSplitSymbolJetProject PowerSeries
open VariableSplitSymbolJetSymbol (Entry symbol)
noncomputable section
set_option maxHeartbeats 1300000
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

def conv (s t : T) (b n : ℕ) : Z :=
  ∑ i ∈ Finset.range n, scaled s b i * t (n-i)

def top (m : ℕ) (s t : T) : Z :=
  scaled s 2 43 * t (m+41) + scaled s 2 86 * t (m-2)

def raw (m : ℕ) (s t : T) : Z :=
  ((conv s t 0 m-conv t s 0 m)*inv m -
   (conv s t 1 (m+42)-conv t s 1 (m+42))*inv (m+42) +
   (top m s t-top m t s)*inv (m+84)) * 925

variable {m : ℕ} {f g : S} {s t : T} {b n : ℕ}

theorem convolution (u : Reads f s) (v : Reads g t) (b n : ℕ) (hn : n≤93)
    (safe : n<43 ∨ 0<b) : Holds (43^b * coeff n (f*D g)) (conv s t b n) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
  simp only [Nat.sub_self,coeff_D,Nat.cast_zero,mul_zero,add_zero]
  rw [Finset.mul_sum,conv]
  apply Holds.sum
  intro i hi
  have l := Finset.mem_range.mp hi
  have a := u.scaled b i (by omega) (by omega)
  have d := v.deriv (n:=n-i) (by omega) (by omega)
  rw [←mul_assoc]
  rw [coeff_D] at d
  exact a.mul d

theorem survives (hm : m=7 ∨ m=9) (s t : T) : conv s t 2 (m+84)=top m s t := by
  unfold conv
  let a := ({43,86}: Finset ℕ)
  have h : a ⊆ Finset.range (m+84) := by rcases hm with rfl|rfl <;> decide
  have z : (43:Z)^2=0 := by decide
  rw [←Finset.sum_subset h]
  · rw [show a=({43,86}:Finset ℕ) from rfl,Finset.sum_insert (by decide),Finset.sum_singleton]
    rcases hm with rfl|rfl <;> rfl
  · intro i hi e
    have l := Finset.mem_range.mp hi
    simp only [a,Finset.mem_insert,Finset.mem_singleton] at e
    by_cases w : i=0
    · simp [scaled,w,z]
    · rw [scaled,ite_eq_right w,ite_eq_right (show ¬43∣i by omega),z,zero_mul,zero_mul,
        zero_mul]

theorem block (u : Reads f s) (v : Reads g t) (b n : ℕ) (hn : n≤93)
    (safe : n<43 ∨ 0<b) (d : ¬43∣n) :
    Holds (43^b * coeff n (integral (B 0 0 f g)))
      ((conv s t b n-conv t s b n)*inv n) := by
  rw [integral,coeff_mk,B,Int.cast_zero,mul_zero,zero_mul,add_zero,zero_mul,sub_zero,map_sub,
    ←mul_div_assoc,mul_sub]
  exact ((convolution u v b n hn safe).sub (convolution v u b n hn safe)).divide hn d

theorem projected (hm : m=7 ∨ m=9) (u : Reads f s) (v : Reads g t) :
    Holds (digit 43 42 m 0 0 f g) (raw m s t) := by
  have a := block u v 0 m (by omega) (.inl (by omega)) (by omega)
  have b := block u v 1 (m+42) (by omega) (.inr (by decide)) (by omega)
  have c := block u v 2 (m+84) (by omega) (.inr (by decide)) (by omega)
  rw [pow_zero,one_mul] at a
  rw [pow_one] at b
  rw [survives hm,survives hm] at c
  have r := ((a.sub b).add c).divide (n:=2) (by decide) (by decide)
  rw [Nat.cast_ofNat] at r
  rw [digit,J,Nat.cast_ofNat]
  rw [show inv 2 = 925 by decide] at r
  exact r

variable {K : Type*} [Field K] {P : Place K 43}
  {x : K} {N : ℕ} {A B' : Entry 43 42 N}

theorem model (hm : m=7 ∨ m=9) (j : Window 43 42 m N) (ram : P.π^(43-1)= -(43:K))
    (a : Models P A x) (b : Models P B' (1-x)) (e : A.val+B'.val=1)
    (hx : UnitAt P x) (hy : UnitAt P (1-x)) (u : Reads A.f s) (v : Reads B'.f t) :
    VariableSplitSymbolJetRaw.D P j x=raw m s t := by
  have az : A.v=0 := WithTop.coe_injective (a.value.symm.trans hx)
  have bz : B'.v=0 := WithTop.coe_injective (b.value.symm.trans hy)
  rw [VariableSplitSymbolJetRaw.value P j (by simpa using ram) a b e]
  have r : Holds (symbol m A B') (raw m s t) := by
    rw [symbol,az,bz]
    exact projected hm u v
  exact r.value _

#print axioms survives
#print axioms projected
#print axioms model
end
end Proofs.Beal.VariableR301PlaceTableRaw
