module

public import Proofs.Beal.VariableR203JacobiDigits
public import Proofs.Beal.VariableR203LocalMap
import Mathlib.Tactic

/-! # Detection of the weighted Jacobi product by a local logarithm

The derivative in the dual number algebra over F₂₉[T]/Φ₂₉(T)
is multiplied by T−1 so that it descends to the quotient.
The difference of its second and third coordinates annihilates
the differential of the torsion generator.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203JacobiLocal

open NumberField TrivSqZeroExt VariableR203OrbitUnits VariableR203Jacobi
open VariableR203JacobiDigits VariableR203LocalMap
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def Log (x : D) (k : B) : Prop := x.snd = x.fst * k

theorem Log.mul {x z : D} {k l : B} (hx : Log x k) (hz : Log z l) :
    Log (x*z) (k+l) := by
  unfold Log at *
  rw [snd_mul,fst_mul,hx,hz,op_smul_eq_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem Log.pow {x : D} {k : B} (h : Log x k) (n : ℕ) :
    Log (x^n) (n*k) := by
  induction n with
  | zero => simp [Log]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem Log.prod (x : Conductor → D) (k : Conductor → B)
    (h : ∀ i, Log (x i) (k i)) (s : Finset Conductor) :
    Log (∏ i ∈ s, x i) (∑ i ∈ s, k i) := by
  induction s using Finset.induction_on with
  | empty => simp [Log]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i).mul ih

theorem fstJ (z : D) : (J z).fst = J z.fst := by
  simp only [J,fst_sum,fst_mul,fst_natCast,fst_pow]

theorem sndJ {z : D} {k : B} (h : Log z k) :
    (J z).snd =
      (∑ i : Conductor, (i.val:B)*coeff i * z.fst^i.val) * k := by
  rw [J,snd_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := h.pow i.val
  unfold Log at he
  rw [snd_mul,snd_natCast,smul_zero,add_zero,smul_eq_mul,he,fst_natCast,fst_pow]
  ring

theorem shift_moment {z v : B} (hz : z^203=1) (hv : z*v=1) :
    (∑ i : Conductor, (i.val:B)*coeff i * z^i.val) * J v =
      ∑ d : Conductor, algebraMap F B (moment d) * z^d.val := by
  rw [J,shift hz hv]
  simp only [moment_eq,map_natCast]
  simp only [Nat.cast_sum,Nat.cast_mul]

theorem const_eq : (2437:B) = 1 := by
  have h := congrArg (algebraMap F B) (by decide : (2437:F) = 1)
  simpa only [map_ofNat,map_one] using h

theorem factors (i : Conductor) (hi : i.val.Coprime 203) :
    J ((y^i.val).fst) * J ((y^(-i).val).fst) = 1 := by
  have he : J (gen^i.val) * J (gen^(-i).val) = 2437 := by
    refine pair (primitive.pow_of_coprime i.val hi) ?_
    rw [←pow_add,pow_eq_pow_mod _ primitive.pow_eq_one,←ZMod.val_add,add_neg_cancel,
      ZMod.val_zero,pow_zero]
  apply_fun (fun a => (f a).fst) at he
  simp only [map_mul,map_J,map_pow,f_gen,fst_mul,fstJ,map_ofNat] at he
  exact he.trans const_eq

def atom (i : Conductor) : B :=
  (∑ d : Conductor, algebraMap F B (moment d) * (y.fst^i.val)^d.val) * (i.val*(T-1))

theorem log_atom (i : Conductor) (hi : i.val.Coprime 203) :
    Log (J (y^i.val)) (atom i) := by
  let z := (y^i.val).fst
  let v := (y^(-i).val).fst
  have h : y.fst^203 = 1 := by
    rw [y_fst,mul_pow,←map_pow,show (7:F)^203=1 by decide,map_one,one_mul,
      show 203=29*7 by decide,pow_mul,T_pow,one_pow]
  have hz : z^203=1 := by
    rw [show z = _ from fst_pow y i.val,←pow_mul,mul_comm i.val,pow_mul,h,one_pow]
  have hv : z*v=1 := by
    rw [show z = _ from fst_pow y i.val,show v = _ from fst_pow y (-i).val,←pow_add,
      pow_eq_pow_mod _ h,←ZMod.val_add,add_neg_cancel,ZMod.val_zero,pow_zero]
  have eq : atom i = ((∑ d : Conductor, (d.val:B)*coeff d * z^d.val) * J v) *
      (i.val*(T-1)) := by
    rw [shift_moment hz hv,atom]
    simp only [z,fst_pow]
  rw [Log,eq,sndJ (Log.pow (show Log y (T-1) from y_snd) _),fstJ]
  change _ * _ = J z * (_ * J v * _)
  rw [←mul_assoc (J z),mul_left_comm (J z),show J z * J v = 1 from factors i hi,mul_one]

theorem delta_eq (n : ℕ) : ell 2 3 (y.fst^n*(T-1)) = delta n := by
  rw [y_fst,mul_pow,←map_pow,mul_assoc,←Algebra.smul_def,map_smul,smul_eq_mul,
    mul_sub,mul_one,←pow_succ,map_sub,ell_power,ell_power,delta,
    ←pow_eq_pow_mod n (by decide : (7:F)^7=1)]
  rfl

theorem torsion_zero : ell 2 3 (T-1) = 0 := by
  have ht := delta_eq 0
  simpa only [pow_zero,one_mul,show delta 0 = 0 by decide] using ht

theorem atom_eq (i : Conductor) :
    ell 2 3 ((weight i:B) * atom i) = row i := by
  have eq : (weight i:B) * atom i = ((weight i:F)*i.val) •
      ∑ d : Conductor, moment d • (y.fst^(i.val*d.val) * (T-1)) := by
    simp only [atom,Algebra.smul_def,map_mul,map_natCast,pow_mul,←mul_assoc,←Finset.sum_mul]
    ring
  rw [eq,map_smul,smul_eq_mul,map_sum,row_eq]
  simp only [map_smul,smul_eq_mul,delta_eq]

theorem detect : ∃ k : B, Log (f A) k ∧ ell 2 3 k = 6 := by
  refine ⟨∑ i : Conductor, (weight i:B) * atom i, ?_, ?_⟩
  · simp only [A,map_prod,map_pow,map_J,f_gen]
    apply Log.prod
    intro i
    by_cases h : weight i = 0
    · simp [h,Log]
    exact (log_atom i (weight_coprime i h)).pow _
  · simp only [map_sum,atom_eq,row_eq]
    exact digit

#print axioms detect

end
end Proofs.Beal.VariableR203JacobiLocal
