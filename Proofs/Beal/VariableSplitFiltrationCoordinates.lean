module

public import Proofs.Beal.VariableSplitFiltrationComplement
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-! # Transport of the deep test to residue coordinates

The residue map is used only on integral ground-field elements. Any
lift of the truncated residue polynomial can be used. The character
hypothesis prescribes the action on radicals of principal units.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationCoordinates
open Polynomial VariableSplitSymbolProduct VariableSplitSymbolCochain
  VariableSplitFiltrationInertia VariableSplitFiltrationEstimate
  VariableSplitFiltrationTransfer VariableSplitFiltrationFrobenius
  VariableSplitFiltrationExponential VariableSplitFiltrationLog
noncomputable section
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]
  {x y : K} {U Y : (ZMod p)[X]} {w : AddValuation K (WithTop ℚ)}

abbrev Truncated (p : ℕ) [Fact p.Prime] :=
  (ZMod p)[X] ⧸ Ideal.span ({X^(p-1)} : Set (ZMod p)[X])

def image (p : ℕ) [Fact p.Prime] : (ZMod p)[X] →+* Truncated p :=
  Ideal.Quotient.mk _

structure Residue (p : ℕ) [Fact p.Prime] (w : AddValuation K (WithTop ℚ)) where
  r : K → Truncated p
  one : r 1=1
  add : ∀ {x y}, 0≤w x → 0≤w y → r (x+y)=r x+r y
  mul : ∀ {x y}, 0≤w x → 0≤w y → r (x*y)=r x*r y
  vanishes : ∀ {x}, ((p-1:ℕ):WithTop ℚ)≤w x → r x=0

def Reads (R : Residue p w) (x : K) (U : (ZMod p)[X]) : Prop :=
  0≤w x ∧ R.r x=image p U

variable {R : Residue p w}

theorem Reads.zero (R : Residue p w) : Reads R 0 0 :=
  ⟨by simp,by rw [R.vanishes (by simp),map_zero]⟩

theorem Reads.one (R : Residue p w) : Reads R 1 1 :=
  ⟨by simp,by rw [R.one,map_one]⟩

theorem Reads.add (u : Reads R x U) (z : Reads R y Y) : Reads R (x+y) (U+Y) :=
  ⟨w.map_le_add u.1 z.1,by rw [R.add u.1 z.1,u.2,z.2,map_add]⟩

theorem Reads.mul (u : Reads R x U) (z : Reads R y Y) : Reads R (x*y) (U*Y) :=
  ⟨by rw [w.map_mul];exact add_nonneg u.1 z.1,by rw [R.mul u.1 z.1,u.2,z.2,map_mul]⟩

theorem Reads.pow (u : Reads R x U) (k : ℕ) : Reads R (x^k) (U^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero];exact one R
  | succ k ih => rw [pow_succ,pow_succ];exact ih.mul u

theorem Reads.nat (R : Residue p w) (k : ℕ) : Reads R (k:K) (C (k:ZMod p)) := by
  induction k with
  | zero => simp only [Nat.cast_zero,map_zero];exact zero R
  | succ k ih => rw [Nat.cast_succ,Nat.cast_succ,map_add,map_one];exact ih.add (one R)

theorem Reads.inverse {k : ZMod p} (u : Reads R x (C (k:ZMod p))) (h : w x=0) (nz : k≠0) :
    Reads R x⁻¹ (C (k⁻¹:ZMod p)) := by
  have t : 0≤w x⁻¹ := by rw [w.map_inv,h,neg_zero]
  refine ⟨t,?_⟩
  have j : image p (C k)*R.r x⁻¹=1 := by
    rw [←u.2,←R.mul u.1 t,mul_inv_cancel₀ (unit_ne h),R.one]
  have e : image p (C k⁻¹)*image p (C k)=1 := by
    rw [←map_mul,←map_mul,inv_mul_cancel₀ nz,map_one,map_one]
  exact left_inv_eq_right_inv e j |>.symm

theorem Reads.sum {ι : Type*} (s : Finset ι) (a : ι → K) (T : ι → (ZMod p)[X])
    (h : ∀ i∈s, Reads R (a i) (T i)) :
    Reads R (∑ i∈s, a i) (∑ i∈s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem reduced (wp : w (p:K)=((p-1:ℕ):WithTop ℚ)) (h : 1≤w y)
    (r : R.r y=image p Y) :
    R.r (transport p y)=image p ((E (ZMod p) p).comp Y) := by
  have hp := (Fact.out : p.Prime).two_le
  have a : 0<w (p:K) := by rw [wp];norm_cast;omega
  have hY : Reads R y Y := ⟨zero_le_one.trans h,r⟩
  have t : Reads R ((E K p).eval y) ((E (ZMod p) p).comp Y) := by
    unfold E
    rw [eval_finsetSum,sum_comp]
    apply Reads.sum
    intro i hi
    have ip := Finset.mem_range.mp hi
    rw [eval_mul,eval_C,eval_pow,eval_X,mul_comp,C_comp,X_pow_comp]
    exact ((Reads.nat R i.factorial).inverse (fact_unit a ip) (factorial_unit ip)).mul (hY.pow i)
  have b := carry_bound wp h
  have u := R.vanishes (show ((p-1:ℕ):WithTop ℚ)≤w (carry p y) by
    exact le_trans (by norm_cast;omega) b)
  rw [transport,R.add t.1 (le_trans (by simp) b),u,add_zero,t.2]

omit [Fact p.Prime] in
theorem map_E (p : ℕ) (ι : K →+* L) : (E K p).map ι=E L p := by
  simp only [E,Polynomial.map_sum,Polynomial.map_mul,map_C,map_inv₀,map_natCast,
    Polynomial.map_pow,map_X]

omit [Fact p.Prime] in
theorem map_target (ι : K →+* L) (x : K) :
    ι (transport p x)=transport p (ι x) := by
  have e : (difference K p).map ι=difference L p := by
    rw [difference,Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,map_expand,
      Polynomial.map_mul,map_X,map_C,map_natCast,map_E,difference]
  rw [transport,map_add,carry,map_mul,←coeff_map,e,←eval_map_apply ι,map_E,transport,carry]

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] {g : Γ}
  {ξ π α β γ : L} {ι : K →+* L} {v : AddValuation L (WithTop ℚ)} {l : ℕ}

/-- Prescribed logarithmic coefficient on all principal units.
Only agreement on a choice of one p-th root is needed. -/
def Test (R : Residue p w) (ι : K →+* L) (ξ : L) (g : Γ) (l : ℕ) : Prop :=
  ∀ (b : K) (T : (ZMod p)[X]), w b=0 → R.r b=image p T → T.coeff 0=1 →
    ∃ D₀ : L, D₀^p=ι b ∧ g • D₀=ξ^((logarithm T).coeff l).val*D₀

theorem on_transport (wp : w (p:K)=((p-1:ℕ):WithTop ℚ)) (h : 1≤w y)
    (r : R.r y=image p Y) (q : Y.coeff 0=0) (t : Test R ι ξ g l) (hl : l<p) :
    ∃ D₀ : L, D₀^p=transport p (ι y) ∧ g • D₀=ξ^(Y.coeff l).val*D₀ := by
  have e : ((E (ZMod p) p).comp Y).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero,eval_comp,←coeff_zero_eq_eval_zero,q,
      ←coeff_zero_eq_eval_zero,coefficient_zero]
  have a := t _ _ (transport_unit wp h) (reduced wp h r) e
  rwa [coefficient_log Y q hl,map_target] at a

variable [Infinite L]

theorem evaluate (d : Data p Γ ξ α β γ) (hp : 3<p) (hπ : v π=1)
    (ram : π^(p-1)= -(p:L)) (hz : v (ξ-1)=1) (delta : 2≤v (ξ-1-π))
    (h : (p:WithTop ℚ)+1≤v (α^p)) (hb : Close v β) (gp : g • π=π)
    (iso : Isometric v g) (compat : ∀ u, w u=v (ι u))
    (hy : ι y=α^p/π^p) (r : R.r y=image p Y) (q : Y.coeff 0=0)
    (t : Test R ι ξ g l) (hl : l<p) :
    d.c g=Y.coeff l ∧ d.n g=0 := by
  have wp : w (p:K)=((p-1:ℕ):WithTop ℚ) := by
    rw [compat,map_natCast,prime_value hπ ram]
  have h1 : 1≤w y := by rw [compat,hy,←div_pow];exact (deep hπ h).2
  obtain ⟨D₀,e,k⟩ := on_transport wp h1 r q t hl
  rw [hy] at e
  exact VariableSplitFiltrationComplement.evaluate d hp hπ ram hz delta h hb gp iso e k

#print axioms reduced
#print axioms evaluate
end
end Proofs.Beal.VariableSplitFiltrationCoordinates
