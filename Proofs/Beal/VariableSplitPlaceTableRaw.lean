module

public import Proofs.Beal.VariableSplitPlaceTable
public import Proofs.Beal.VariableSplitSymbolJetRaw
import Mathlib.Tactic

/-! # Three finite convolutions for the primitive at conductor 203

For two units, the Euler derivative of the primitive involves only
the alternating product of a logarithm and a logarithmic derivative.
In degree 75 only the two possible poles of the logarithm survive.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitPlaceTableRaw
open VariableSplitPlaceTable VariableSplitSymbolJets VariableSplitSymbolJetBound
  VariableSplitSymbolJetPlace VariableSplitFiltrationTop VariableSplitSymbolVariation
  VariableSplitSymbolJetProject PowerSeries
open VariableSplitSymbolJetSymbol (Entry symbol)
noncomputable section
set_option maxHeartbeats 1300000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def conv (s t : T) (b n : ℕ) : Z :=
  ∑ i ∈ Finset.range n, scaled s b i * t (n-i)

def top (s t : T) : Z :=
  scaled s 2 29 * t 46 + scaled s 2 58 * t 17

def raw (s t : T) : Z :=
  ((conv s t 0 19-conv t s 0 19)*664 -
   (conv s t 1 47-conv t s 1 47)*340 +
   (top s t-top t s)*157) * 421

variable {f g : S} {s t : T} {b n : ℕ}

theorem convolution (u : Reads f s) (v : Reads g t) (b n : ℕ) (hn : n≤75)
    (safe : n<29 ∨ 0<b) : Holds (29^b * coeff n (f*D g)) (conv s t b n) := by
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

theorem survives (s t : T) : conv s t 2 75=top s t := by
  unfold conv
  let a := ({29,58}: Finset ℕ)
  have h : a ⊆ Finset.range 75 := by decide
  have z : (29:Z)^2=0 := by decide
  rw [←Finset.sum_subset h]
  · rw [show a=({29,58}:Finset ℕ) from rfl,Finset.sum_insert (by decide),Finset.sum_singleton]
    rfl
  · intro i hi e
    have l := Finset.mem_range.mp hi
    simp only [a,Finset.mem_insert,Finset.mem_singleton] at e
    by_cases w : i=0
    · simp [scaled,w,z]
    · rw [scaled,ite_eq_right w,ite_eq_right (show ¬29∣i by omega),z,zero_mul,zero_mul,
        zero_mul]

theorem block (u : Reads f s) (v : Reads g t) (b n : ℕ) (hn : n≤75)
    (safe : n<29 ∨ 0<b) (d : ¬29∣n) :
    Holds (29^b * coeff n (integral (B 0 0 f g)))
      ((conv s t b n-conv t s b n)*inv n) := by
  rw [integral,coeff_mk,B,Int.cast_zero,mul_zero,zero_mul,add_zero,zero_mul,sub_zero,map_sub,
    ←mul_div_assoc,mul_sub]
  exact ((convolution u v b n hn safe).sub (convolution v u b n hn safe)).divide hn d

theorem projected (u : Reads f s) (v : Reads g t) :
    Holds (digit 29 28 19 0 0 f g) (raw s t) := by
  have a := block u v 0 19 (by decide) (.inl (by decide)) (by decide)
  have b := block u v 1 47 (by decide) (.inr (by decide)) (by decide)
  have c := block u v 2 75 (by decide) (.inr (by decide)) (by decide)
  rw [pow_zero,one_mul] at a
  rw [pow_one] at b
  rw [survives,survives] at c
  have r := ((a.sub b).add c).divide (n:=2) (by decide) (by decide)
  rw [Nat.cast_ofNat] at r
  rw [digit,J,Nat.cast_ofNat]
  exact r

variable {K : Type*} [Field K] {P : Place K 29}
  {x : K} {A B' : Entry 29 28 75}

theorem model (j : Window 29 28 19 75) (ram : P.π^(29-1)= -(29:K))
    (a : Models P A x) (b : Models P B' (1-x)) (e : A.val+B'.val=1)
    (hx : UnitAt P x) (hy : UnitAt P (1-x)) (u : Reads A.f s) (v : Reads B'.f t) :
    VariableSplitSymbolJetRaw.D P j x=raw s t := by
  have az : A.v=0 := WithTop.coe_injective (a.value.symm.trans hx)
  have bz : B'.v=0 := WithTop.coe_injective (b.value.symm.trans hy)
  rw [VariableSplitSymbolJetRaw.value P j (by simpa using ram) a b e]
  have r : Holds (symbol 19 A B') (raw s t) := by
    rw [symbol,az,bz]
    exact projected u v
  exact r.value _

#print axioms survives
#print axioms projected
#print axioms model
end
end Proofs.Beal.VariableSplitPlaceTableRaw
