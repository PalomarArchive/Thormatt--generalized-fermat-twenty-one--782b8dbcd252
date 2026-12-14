module

public import Proofs.Beal.VariableR203Detect
public import Proofs.Beal.VariableR203LocalMap
import Mathlib.Tactic

/-! # From invisible power classes to the relative unit kernel

Only reduction modulo 29 is used. If a nonzero multiple of an
invisible class differed from the Jacobi class by a unit, then the
Jacobi product would have to be a unit times a 29th power modulo 29.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203Invisible
open NumberField Polynomial VariableR203OrbitUnits VariableR203Jacobi
open VariableR203LocalMap VariableDetection VariableCover
open VariableExclusion (powerClass Admissible)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1200000

/-- Reduction property for integral representatives of the whole line. -/
def Invisible (v : PowerClasses 29 E) : Prop :=
  ∀ (k : ℕ) (w : O) (a : Eˣ), (a:E) = (w:E) → powerClass 29 a = v^k →
    ∃ t : O, (29:O) ∣ w - t^29

private instance : CharP B 29 := by
  apply charP_of_injective_ringHom (f:=AdjoinRoot.of (cyclotomic 29 F))
  apply AdjoinRoot.of.injective_of_degree_ne_zero
  rw [degree_eq_natDegree (cyclotomic_ne_zero 29 F),natDegree_cyclotomic]
  exact_mod_cast (by decide : Nat.totient 29 ≠ 0)

theorem constants (x : B) : ∃ c : F, x^29 = algebraMap F B c := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      exact ⟨a+b,by rw [map_add,add_pow_char,ha,hb,map_add]⟩
    | monomial n a =>
      refine ⟨a^29,?_⟩
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
        mul_pow,pow_right_comm (AdjoinRoot.root _),←show T = AdjoinRoot.root _ from rfl,T_pow,one_pow,mul_one,←map_pow]
      rfl

theorem flat_of_congruence {w t : O} (h : (29:O) ∣ w-t^29) : Flat w := by
  intro φ
  obtain ⟨c,hc⟩ := constants (φ t)
  obtain ⟨u,hu⟩ := h
  have r := congrArg φ hu
  rw [map_sub,map_pow,map_mul,map_ofNat,show (29:B)=0 by exact_mod_cast (CharP.cast_eq_zero B 29),
    zero_mul,sub_eq_zero] at r
  exact ⟨c,r.trans hc⟩

theorem invert {k : ℕ} (hk : k < 29) (ne : k ≠ 0) :
    ∃ m : ℕ, k*m ≡ 1 [MOD 29] := by
  have co := (show Nat.Prime 29 by decide).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) hk)
  obtain ⟨m,_,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime co.symm (by decide)
  exact ⟨m,hm⟩

variable {j : E ≃+* E} {x : Eˣ}

/-- Eliminate the Jacobi component without imposing a character on x. -/
theorem as_unit {I : Ideal O} (base : Ideal.span {A} = I^29) (bad : ¬ I.IsPrincipal)
    (visible : ∀ (u : U) (t : O), ¬ (29:O) ∣ A - (u:O)*t^29)
    (good : Admissible 29 j x) (inv : Invisible (powerClass 29 x)) :
    ∃ u : U, powerClass 29 x = powerClass 29 (asUnit E u) := by
  let a := Units.mk0 (A:E) (show (A:E) ≠ 0 by exact_mod_cast nonzero)
  obtain ⟨k,hk,u,h⟩ := VariableR203Principal.decompose_class
    VariableR203ClassNumber.exact_part.2 nonzero base bad (a:=a) rfl good
  by_cases z : k = 0
  · exact ⟨u,by rw [h,z,pow_zero,mul_one]⟩
  obtain ⟨m,hm⟩ := invert hk z
  let v := u^m
  have rep : powerClass 29 (asUnit E v * a) = powerClass 29 x ^ m := by
    rw [h,mul_pow (powerClass 29 (asUnit E u)) (powerClass 29 a ^ k),←pow_mul,pow_eq_pow_of_modEq hm (VariableKernel.classes_exponent _),
      pow_one,map_mul]
    simp only [v,map_pow]
  obtain ⟨t,ht⟩ := inv m ((v:O)*A) (asUnit E v * a) (by
    change _ = (algebraMap O E) ((v:O)*A)
    rw [map_mul]; rfl) rep
  apply False.elim
  apply visible v⁻¹ t
  simpa only [mul_sub,←mul_assoc,Units.inv_mul,one_mul] using
    (dvd_mul_of_dvd_right ht (↑(v⁻¹) : O))

def relUnit (j : E ≃+* E) (u : U) : U :=
  u / Units.map (RingOfIntegers.mapRingEquiv j).toMonoidHom u

theorem relative_flat (good : Admissible 29 j x) (inv : Invisible (powerClass 29 x))
    {u : U} (hu : powerClass 29 x = powerClass 29 (asUnit E u)) :
    ∃ v : U, powerClass 29 x = relativeClass 29 j v ∧ Flat (relUnit j v : O) := by
  let v := u^15
  have hv := VariableR203Detect.relative_of_unit good u hu
  have h : powerClass 29 (asUnit E (relUnit j v)) = powerClass 29 x ^ 1 := by
    rw [pow_one,hv]
    change powerClass 29 (asUnit E (relUnit j v)) = powerClass 29 (relative j v)
    apply congrArg _
    rw [relUnit,_root_.map_div (asUnit E),relative,MonoidHom.div_apply]
    rfl
  obtain ⟨t,ht⟩ := inv 1 (relUnit j v : O) _ rfl h
  exact ⟨v,hv,flat_of_congruence ht⟩

#print axioms constants
#print axioms flat_of_congruence
#print axioms as_unit
#print axioms relative_flat
end
end Proofs.Beal.VariableR203Invisible
