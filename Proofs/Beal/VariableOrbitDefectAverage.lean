module

public import Proofs.Beal.VariableOrbitCubicTrace
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic

/-! # Normalization of a cyclic difference by a weighted average

For a group of exponent q, twist S by the power a inverse to the
conjugation exponent b. The twist preserves the difference equation.
Summing over the r conjugates and rescaling by the inverse of n*r makes
its right hand side exactly the specified class, with all fixed local
restrictions removed. No primality of r is needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitDefectAverage
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

structure Weights (q r a b : ℕ) : Prop where
  inv : b*a ≡ 1 [MOD q]
  period : a^r ≡ 1 [MOD q]
  pos : 0 < b
  cop : (b-1).Coprime q
  scale : ¬(q:ℤ) ∣ (r:ℤ)

variable {C : Type*} [CommGroup C] (S : C →* C) (a : ℕ)

def twist : C →* C := (powMonoidHom a).comp S
def trace : ℕ → C →* C
  | 0 => 1
  | n+1 => MonoidHom.id C * (twist S a).comp (trace n)

theorem step (n : ℕ) (x : C) :
    trace S a (n+1) x = x * twist S a (trace S a n x) := by rw [trace]; rfl

theorem iter (x : C) (n : ℕ) :
    (twist S a)^[n] x = (S^[n] x)^(a^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    change (S (_^_))^a = _
    rw [map_pow,←pow_mul,pow_succ]

theorem shift (x : C) (n : ℕ) :
    x * twist S a (trace S a n x) = trace S a n x * (twist S a)^[n] x := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [step,ih,map_mul,Function.iterate_succ_apply',←mul_assoc,ih]

theorem stable (H : C → Prop) (one : H 1) (mul : ∀ x y, H x → H y → H (x*y))
    (next : ∀ x, H x → H (twist S a x)) (n : ℕ) {x : C} (hx : H x) :
    H (trace S a n x) := by
  induction n with
  | zero => exact one
  | succ n ih => rw [step]; exact mul _ _ hx (next _ ih)

theorem commute (J : C →* C) (comm : Function.Commute J S) (x : C) (n : ℕ) :
    J (trace S a n x) = trace S a n (J x) := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [step,step,map_mul]
    change J x * J ((S _)^a) = _
    rw [map_pow,comm _,ih]
    rfl

variable {q r a b : ℕ} (h : Weights q r a b)
  (tors : ∀ x : C, x^q=1) (order : ∀ x : C, S^[r] x=x)

include h in
theorem trivial {x : C} (u : x^q=1) (v : x=x^b) : x=1 := by
  have hb : x^(b-1)=1 := by
    apply mul_right_cancel (b:=x)
    rw [←pow_succ,Nat.sub_add_cancel h.pos,one_mul,v.symm]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h.cop
    (orderOf_dvd_of_pow_eq_one hb) (orderOf_dvd_of_pow_eq_one u))

include h tors order in
theorem eigen (x : C) : S (trace S a r x) = trace S a r x ^ b := by
  have u := shift S a x r
  rw [iter,order,pow_eq_pow_of_modEq h.period (tors x),pow_one,mul_comm _ x] at u
  have f : (S (trace S a r x))^a = trace S a r x := mul_left_cancel u
  conv_rhs =>
    rw [←f,←pow_mul,mul_comm a b,pow_eq_pow_of_modEq h.inv (tors _),pow_one]

include h tors order in
theorem kill {x : C} (fix : S x=x) : trace S a r x=1 := by
  apply trivial h (tors _)
  rw [←eigen S h tors order,commute S a S (Function.Commute.refl S),fix]

include h tors order in
theorem negative (J : C →* C) (comm : Function.Commute J S)
    {x : C} (fix : S (x * J x) = x * J x) :
    J (trace S a r x) = (trace S a r x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [commute S a J comm,←map_mul,kill S h tors order fix]

include h tors order in
theorem local_zero {D : Type*} [CommGroup D] (f : C →* D) (g : D →* D)
    (comm : ∀ x, f (S x)=g (f x)) {x : C} (fix : f (S x) = f x) :
    f (trace S a r x)=1 := by
  have inv : f (S (trace S a r x))=f (trace S a r x) := by
    refine stable S a (fun y => f (S y) = f y) (by simp) ?_ ?_ _ fix
    · intro y z hy hz
      rw [map_mul,map_mul,map_mul,hy,hz]
    · intro y hy
      change f (S ((S y)^a))=f ((S y)^a)
      rw [map_pow,map_pow,map_pow,comm (S y),hy,←comm,hy]
  apply trivial h (by rw [←map_pow,tors,map_one])
  rw [←map_pow,←eigen S h tors order,inv]

variable (t : C →* C)

include h tors in
theorem defect (conj : ∀ z, t (S z)=S (t^[b] z))
    {x e : C} (fixed : t e=e) (fix : S e=e) (eq : t x/x=e) (n : ℕ) :
    t (trace S a n x)/trace S a n x=e^n := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [step,map_mul,mul_div_mul_comm,eq,pow_succ']
    congr 1
    change t ((S _)^a) / (S _)^a=_
    rw [map_pow,←div_pow,VariableOrbitCubicTrace.rotated S t conj
      (show t (e^n)=e^n by rw [map_pow,fixed]) ih,
      map_pow,fix,←pow_mul,pow_eq_pow_of_modEq h.inv (tors _),pow_one]

include h in
theorem normalize [hp : Fact q.Prime] {n : ℤ} (hn : ¬ (q:ℤ) ∣ n) {x e : C} (he : e^q=1)
    (eq : t x / x = (e^n)^r) :
    ∃ m : ℤ, t (x^m)/x^m=e := by
  have prime : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have cop := prime.coprime_iff_not_dvd.mpr
    (show ¬(q:ℤ) ∣ n*(r:ℤ) from fun hnr => (prime.dvd_or_dvd hnr).elim hn h.scale)
  obtain ⟨u,v,uv⟩ := cop
  refine ⟨v,?_⟩
  rw [map_zpow,←div_zpow,eq,←zpow_natCast,←zpow_mul,←zpow_mul,←mul_assoc,mul_comm _ v,
    show v*(n*r)=1-u*q by linear_combination uv,zpow_sub,zpow_one,mul_comm u (q:ℤ),
    zpow_mul,zpow_natCast,he,one_zpow,inv_one,mul_one]

#print axioms normalize
#print axioms eigen
#print axioms negative
#print axioms defect
#print axioms local_zero

end
end Proofs.Beal.VariableOrbitDefectAverage
