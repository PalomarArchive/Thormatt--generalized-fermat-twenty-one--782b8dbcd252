module

public import Proofs.Beal.VariableOrbitLocalMap
public import Proofs.Beal.VariableOrbitJacobi
import Mathlib.Tactic

/-! # The logarithmic derivative of a weighted Jacobi product -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiLog
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open TrivSqZeroExt VariableOrbitUnits VariableOrbitJacobi VariableOrbitLocalMap

variable {q : ℕ} [Fact q.Prime]

def Log (x : D q) (k : B q) : Prop := x.snd = x.fst * k

theorem Log.mul {x z : D q} {k l : B q} (hx : Log x k) (hz : Log z l) :
    Log (x*z) (k+l) := by
  unfold Log at *
  rw [snd_mul,fst_mul,hx,hz,op_smul_eq_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem Log.pow {x : D q} {k : B q} (h : Log x k) (n : ℕ) :
    Log (x^n) (n*k) := by
  induction n with
  | zero => simp [Log]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

variable {N : ℕ} [NeZero N] (coeff : ZMod N → ℕ)

omit [NeZero N] in
theorem Log.prod (x : ZMod N → D q) (k : ZMod N → B q)
    (h : ∀ i, Log (x i) (k i)) (s : Finset (ZMod N)) :
    Log (∏ i ∈ s, x i) (∑ i ∈ s, k i) := by
  induction s using Finset.induction_on with
  | empty => simp [Log]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i).mul ih

theorem fstJ (z : D q) : (J coeff z).fst = J coeff z.fst := by
  simp only [J,fst_sum,fst_mul,fst_natCast,fst_pow]

theorem sndJ {z : D q} {k : B q} (h : Log z k) :
    (J coeff z).snd =
      (∑ i : ZMod N, (i.val:B q)*coeff i * z.fst^i.val) * k := by
  rw [J,snd_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := h.pow i.val
  unfold Log at he
  rw [snd_mul,snd_natCast,smul_zero,add_zero,smul_eq_mul,he,fst_natCast,fst_pow]
  ring

variable (moment : ZMod N → ZMod q) (moment_eq : ∀ d : ZMod N, moment d =
    ↑(∑ i : ZMod N, (d+i).val * coeff (d+i) * coeff i : ℕ))

include moment_eq in
theorem shift_moment {z v : B q} (hz : z^N=1) (hv : z*v=1) :
    (∑ i : ZMod N, (i.val:B q)*coeff i * z^i.val) * J coeff v =
      ∑ d : ZMod N, algebraMap (ZMod q) (B q) (moment d) * z^d.val := by
  rw [J,shift hz hv]
  simp only [moment_eq,map_natCast]
  simp only [Nat.cast_sum,Nat.cast_mul]


variable {z : ZMod q} (f : O N →+* D q) (hf : f (gen N) = y z)
  {L ℓ : ℕ} (hN : 1<N)
  (correlation : ∀ d : ZMod N,
      (∑ i : ZMod N, coeff (d+i) * coeff i) = L + if d = 0 then ℓ else 0)
  (hl : (ℓ : ZMod q) = 1)

include hN correlation hf hl in
theorem factors (i : ZMod N) (hi : i.val.Coprime N) :
    J coeff (((y z)^i.val).fst) * J coeff (((y z)^(-i).val).fst) = 1 := by
  have he : J coeff (gen N^i.val) * J coeff (gen N^(-i).val) = (ℓ:O N) := by
    refine pair coeff hN correlation ((primitive N).pow_of_coprime i.val hi) ?_
    rw [←pow_add,pow_eq_pow_mod _ (primitive N).pow_eq_one,←ZMod.val_add,add_neg_cancel,
      ZMod.val_zero,pow_zero]
  apply_fun (fun a => (f a).fst) at he
  simp only [map_mul,map_J,map_pow,hf,fst_mul,fstJ,map_natCast,fst_natCast] at he
  rw [he,←map_natCast (algebraMap (ZMod q) (B q)),hl,map_one]

def atom (z : ZMod q) (i : ZMod N) : B q :=
  (∑ d : ZMod N, algebraMap (ZMod q) (B q) (moment d) * ((y z).fst^i.val)^d.val) *
    (i.val*(T q-1))

include hN correlation hf hl moment_eq
theorem log_atom (i : ZMod N) (hi : i.val.Coprime N) :
    Log (J coeff ((y z)^i.val)) (atom moment z i) := by
  let t := ((y z)^i.val).fst
  let v := ((y z)^(-i).val).fst
  have h : (y z).fst^N = 1 := by
    rw [←fst_pow,←hf,←map_pow,(primitive N).pow_eq_one,map_one,fst_one]
  have ht : t^N=1 := by
    rw [show t = _ from fst_pow (y z) i.val,←pow_mul,mul_comm i.val,pow_mul,h,one_pow]
  have hv : t*v=1 := by
    rw [show t = _ from fst_pow (y z) i.val,show v = _ from fst_pow (y z) (-i).val,←pow_add,
      pow_eq_pow_mod _ h,←ZMod.val_add,add_neg_cancel,ZMod.val_zero,pow_zero]
  have eq : atom moment z i = ((∑ d : ZMod N, (d.val:B q)*coeff d * t^d.val) * J coeff v) *
      (i.val*(T q-1)) := by
    rw [shift_moment coeff moment moment_eq ht hv,atom]
    simp only [t,fst_pow]
  rw [Log,eq,sndJ coeff (Log.pow (show Log (y z) (T q-1) from y_snd z) _),fstJ]
  change _ * _ = J coeff t * (_ * J coeff v * _)
  rw [←mul_assoc (J coeff t),mul_left_comm (J coeff t),
    show J coeff t * J coeff v = 1 from factors coeff f hf hN correlation hl i hi,mul_one]

theorem product (weight : ZMod N → ℕ) (cop : ∀ i, weight i ≠ 0 → i.val.Coprime N) :
    Log (f (A coeff weight)) (∑ i : ZMod N, (weight i:B q) * atom moment z i) := by
  simp only [A,map_prod,map_pow,map_J,hf]
  apply Log.prod
  intro i
  by_cases h : weight i = 0
  · simp [h,Log]
  exact (log_atom coeff moment moment_eq f hf hN correlation hl i (cop i h)).pow _

#print axioms product

end
end Proofs.Beal.VariableOrbitJacobiLog
