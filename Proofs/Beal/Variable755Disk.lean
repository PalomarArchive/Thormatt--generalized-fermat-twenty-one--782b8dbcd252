module

public import Proofs.Beal.Variable755Delta
public import Proofs.Beal.Variable755KernelData
public import Proofs.Beal.Variable755Field
import Mathlib.Tactic

/-! # Recovering the ramification exponent from a scalar disk

The left side of the congruence has an unknown exponent e of δ. The
right side has exponent l determined by the disk. Multiply through by
the fifth power of an inverse of δ modulo 25, retaining four powers
of δ on the left. The folded equations now force e + 4l = 0 modulo 5.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Disk

open NumberField VariableUnits VariableRealFactor Variable755KernelData
open scoped Variable755Field
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {151} ℚ K] {z : K} (hz : IsPrimitiveRoot z 151)

def Basis : Prop :=
  ∀ ε : (O K)ˣ, ∃ (f : Word 151 5) (v : (O K)ˣ), ε = unitWord hz f * v^5

omit [IsCyclotomicExtension {151} ℚ K] in
private theorem invert (l : ℕ) : ∃ v : O K, (5:O K)^2 ∣ delta hz ^ l * v - 1 := by
  have cop : IsCoprime (5:O K) (151:O K) := by
    simpa using (by decide : Nat.Coprime 5 151).isCoprime.intCast (R := O K)
  have co : IsCoprime ((5:O K)^2) (delta hz) := cop.pow.of_isCoprime_of_dvd_right (delta_dvd hz)
  obtain ⟨a,b,h⟩ := co.pow_right (n:=l)
  exact ⟨b,-a,by linear_combination h⟩

theorem local_word (f : Word 151 5) (e l : ℕ) (he : e=0 ∨ e=1) (hl : l=0 ∨ l=1)
    (w : O K) (r : ℤ) (hr : ¬(5:ℤ) ∣ r)
    (hd : (5:O K)^2 ∣ delta hz^e * ((unitWord hz f:O K)*w^5) - delta hz^l * r) :
    e = l ∧ ∃ a b d t, f = comb a b d t := by
  obtain ⟨v,hv⟩ := invert hz l
  have clear : (5:O K)^2 ∣ delta hz^(e+4*l) * ((unitWord hz f:O K)*(w*v)^5) - r := by
    have p := hv.trans (sub_dvd_pow_sub_pow _ _ 5)
    rw [one_pow] at p
    have tot := dvd_add (dvd_mul_of_dvd_left hd ((delta hz^l)^4 * v^5))
      (dvd_mul_of_dvd_left p (r:O K))
    convert tot using 1
    rw [pow_add,mul_comm 4 l,pow_mul]
    ring
  have eq := Variable755Delta.folded hz (by decide : 5 < 151) (by decide)
    c f (e+4*l) (w*v) r hr (by simpa only [Nat.cast_ofNat] using clear)
  obtain ⟨rel,word⟩ := folded f _ eq
  refine ⟨?_,word⟩
  rcases he with rfl|rfl <;> rcases hl with rfl|rfl <;> first | rfl | exact (by revert rel; decide)

theorem recognize (basis : Basis hz) (e l : ℕ) (he : e=0 ∨ e=1) (hl : l=0 ∨ l=1)
    (ε : (O K)ˣ) (w : O K) (r : ℤ) (hr : ¬(5:ℤ) ∣ r)
    (hd : (5:O K)^2 ∣ delta hz^e * ((ε:O K)*w^5) - delta hz^l * r) :
    e = l ∧ ∃ (a b d t : ZMod 5) (y : O K), (ε:O K)*w^5 = (unitWord hz (comb a b d t):O K)*y^5 := by
  obtain ⟨f,v,rfl⟩ := basis ε
  rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc,←mul_pow] at hd ⊢
  obtain ⟨eq,a,b,d,t,rfl⟩ := local_word hz f e l he hl _ r hr hd
  exact ⟨eq,a,b,d,t,_,rfl⟩

#print axioms local_word
#print axioms recognize
end
end Proofs.Beal.Variable755Disk
