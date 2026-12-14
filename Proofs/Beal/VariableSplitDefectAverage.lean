module

public import Proofs.Beal.VariableSplitDefectSign
import Mathlib.Tactic

/-! # Projection to weight 18

The twisted operator takes x to (S x)^9. It has order dividing 28
and fixes exactly the classes on which S acts by the 13th power.
Each summand in its orbit preserves the normalized relative defect.
The average kills every S-fixed class, in particular the branch line.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDefectAverage
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 5600

variable {C : Type*} [CommGroup C] (S : C →* C)

def F : C →* C := (powMonoidHom 9).comp S
def trace : ℕ → C →* C
  | 0 => 1
  | n+1 => MonoidHom.id C * (F S).comp (trace n)

theorem step (n : ℕ) (x : C) :
    trace S (n+1) x = x * F S (trace S n x) := by rw [trace];rfl

theorem iter (x : C) (n : ℕ) :
    (F S)^[n] x = (S^[n] x)^(9^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    change (S (_^_))^9 = _
    rw [map_pow,←pow_mul,pow_succ]

theorem shift (x : C) (n : ℕ) :
    x * F S (trace S n x) = trace S n x * (F S)^[n] x := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [step,ih,map_mul,Function.iterate_succ_apply',←mul_assoc,ih]

theorem stable (H : C → Prop) (one : H 1) (mul : ∀ x y, H x → H y → H (x*y))
    (twist : ∀ x, H x → H (F S x)) (n : ℕ) {x : C} (hx : H x) : H (trace S n x) := by
  induction n with
  | zero => exact one
  | succ n ih => rw [step];exact mul _ _ hx (twist _ ih)

variable (tors : ∀ x : C, x^29=1) (order : ∀ x : C, S^[28] x=x)

include tors order in
theorem eigen (x : C) : S (trace S 28 x) = trace S 28 x ^ 13 := by
  have h := shift S x 28
  rw [iter,order,pow_eq_pow_of_modEq (by decide : 9^28 ≡ 1 [MOD 29]) (tors x),pow_one,
    mul_comm _ x] at h
  have f : (S (trace S 28 x))^9 = trace S 28 x := mul_left_cancel h
  conv_rhs => rw [←f,←pow_mul,pow_eq_pow_of_modEq (by decide : 9*13 ≡ 1 [MOD 29]) (tors _),pow_one]

theorem trivial {x : C} (a : x^29=1) (b : x=x^13) : x=1 := by
  have h : x^12=1 := by
    apply mul_right_cancel (b:=x)
    rw [←pow_succ,one_mul]
    exact b.symm
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 12 29)
    (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one a))

theorem commute (J : C →* C) (comm : Function.Commute J S) (x : C) (n : ℕ) :
    J (trace S n x) = trace S n (J x) := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [step,step,map_mul]
    change J x * J ((S _)^9) = _
    rw [map_pow,comm _,ih]
    rfl

include tors order in
theorem kill {x : C} (fix : S x=x) : trace S 28 x=1 := by
  apply trivial (tors _)
  exact (eigen S tors order x) ▸ (by rw [commute S S (Function.Commute.refl S),fix])

include tors order in
theorem negative (J : C →* C) (comm : Function.Commute J S)
    {x : C} (fix : S (x * J x) = x * J x) :
    J (trace S 28 x) = (trace S 28 x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [commute S J comm,←map_mul,kill S tors order fix]

variable (t : C →* C)

theorem relative {x e : C} (fixed : t e=e) (eq : t x / x=e) (n : ℕ) :
    t^[n] x=e^n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,map_mul,map_pow,fixed,(div_eq_iff_eq_mul.mp eq),
      ←mul_assoc,←pow_succ]

include tors in
theorem defect (conj : ∀ z, S (t^[13] z)=t (S z))
    {x e : C} (fixed : t e=e) (fix : S e=e) (eq : t x/x=e) (n : ℕ) :
    t (trace S n x)/trace S n x=e^n := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [step,map_mul,mul_div_mul_comm,eq,pow_succ']
    congr 1
    change t ((S _)^9) / (S _)^9=_
    rw [map_pow,←div_pow,←conj,relative t (show t (e^n)=e^n by rw [map_pow,fixed]) ih,
      map_mul,mul_div_cancel_right,map_pow,map_pow,fix,←pow_mul,
      pow_eq_pow_of_modEq (by decide : 13*9 ≡ 1 [MOD 29]) (tors _),pow_one]

theorem normalize {n : ℤ} (hn : ¬ (29:ℤ) ∣ n) {x e : C} (he : e^29=1)
    (eq : t x / x = (e^n)^28) :
    ∃ m : ℤ, t (x^m)/x^m=e := by
  have hp : Prime (29:ℤ) := by norm_num
  have cop := hp.coprime_iff_not_dvd.mpr hn
  obtain ⟨u,v,uv⟩ := cop
  refine ⟨-v,?_⟩
  rw [map_zpow,←div_zpow,eq]
  have e29 : e^(29:ℤ)=1 := by norm_cast
  have aux : (e^n)^28=(e^n)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,←zpow_natCast,←zpow_mul,mul_comm,zpow_mul]
    rw [show ((28+1:ℕ):ℤ)=29 by decide,e29,one_zpow]
  rw [aux,zpow_neg,inv_zpow,inv_inv,←zpow_mul,mul_comm,show v*n=1-u*29 by linear_combination uv,
    zpow_sub,zpow_one,mul_comm u 29,zpow_mul,e29,one_zpow,inv_one,mul_one]

include tors order in
theorem local_zero {D : Type*} [CommGroup D] (f : C →* D) (g : D →* D)
    (comm : ∀ x, f (S x)=g (f x)) {x : C} (fix : f (S x) = f x) :
    f (trace S 28 x)=1 := by
  have inv : f (S (trace S 28 x))=f (trace S 28 x) := by
    refine stable S (fun y => f (S y) = f y) (by simp) ?_ ?_ _ fix
    · intro y z hy hz
      rw [map_mul,map_mul,map_mul,hy,hz]
    · intro y hy
      change f (S ((S y)^9))=f ((S y)^9)
      rw [map_pow,map_pow,map_pow,comm (S y),hy,←comm,hy]
  apply trivial (by rw [←map_pow,tors,map_one])
  rw [←map_pow,←eigen S tors order,inv]

#print axioms local_zero
#print axioms normalize
#print axioms eigen
#print axioms negative
#print axioms defect
end
end Proofs.Beal.VariableSplitDefectAverage
