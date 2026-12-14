module

public import Proofs.Beal.VariableR203JacobiVirtual
public import Proofs.Beal.VariableR203JacobiLocal
import Mathlib.Tactic

/-! # A nonprincipal twenty-ninth root at conductor 203

If A is congruent to a unit times a 29th power, divide the two
conjugate expressions and square. The unit ratio squared is a power
of the conductor root. Its local logarithm has equal coordinates
two and three, contradicting the computed difference for A.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203JacobiClass

open NumberField VariableR203OrbitUnits VariableR203Jacobi
open VariableR203JacobiLocal VariableR203LocalMap TrivSqZeroExt

noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem ratio (u : U) : ∃ k : ℕ, (u:O)^2 = gen^k * (starO u)^2 := by
  let v := IsCMField.unitsComplexConj E u
  let w := IsCMField.unitsMulComplexConjInv E u
  have order : NumberField.Units.torsionOrder E = 406 :=
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n := 203) (K := E)).trans (by decide)
  have hw : w ^ 406 = 1 := by rw [← order]; exact pow_card_eq_one'
  have pow : ((u * v⁻¹)^2 : U)^203 = 1 := by
    rw [←pow_mul]
    exact congrArg Subtype.val hw
  obtain ⟨k, _, hk⟩ := primitive.eq_pow_of_pow_eq_one
    (show (((u * v⁻¹)^2 : U) : O)^203 = 1 by rw [← Units.val_pow_eq_pow_val,pow,Units.val_one])
  refine ⟨k,?_⟩
  rw [hk]
  change ((u:O)^2) = _ * (v:O)^2
  rw [←Units.val_pow_eq_pow_val,←Units.val_pow_eq_pow_val,←Units.val_mul,←mul_pow,
    mul_assoc,inv_mul_cancel,mul_one]

theorem power_log (z : D) : Log (z^29) 0 := by
  rw [Log,snd_pow,nsmul_eq_mul,mul_zero]
  rw [←map_natCast (algebraMap F B),show ((29:ℕ):F)=0 by decide,map_zero,zero_mul]

theorem unique {x z : D} {k l : B} (inv : x*z=1) (h : Log x k) (g : Log x l) :
    k = l := by
  have hh : x.fst*z.fst=1 := by rw [←fst_mul,inv,fst_one]
  rw [←one_mul k,←one_mul l,←hh,mul_comm x.fst,mul_assoc,mul_assoc,← h,← g]

theorem mod29 {x : O} (h : (29:O) ∣ x) : f x = 0 := by
  obtain ⟨z,rfl⟩ := h
  rw [map_mul,map_ofNat]
  have hz : (29:D)=0 := by
    change (↑(29:ℕ) : D) = 0
    apply TrivSqZeroExt.ext
    · rw [fst_natCast,←map_natCast (algebraMap F B),show ((29:ℕ):F)=0 by decide,
        map_zero,fst_zero]
    · rw [snd_natCast,snd_zero]
  rw [hz,zero_mul]

theorem anti_local : f A * f (starO A) = 1 := by
  rw [←map_mul,anti,map_pow,map_pow,map_ofNat]
  have h : (2437:D)=1 := by
    change (↑(2437:ℕ) : D) = 1
    apply TrivSqZeroExt.ext
    · rw [fst_natCast,fst_one]; exact const_eq
    · rw [snd_natCast,snd_one]
  rw [h,one_pow,one_pow]

theorem local_nonunit (u : U) (x : O) : ¬ (29:O) ∣ A - (u:O)*x^29 := by
  intro h
  have e1 := mod29 h
  rw [map_sub,map_mul,map_pow,sub_eq_zero] at e1
  have h2 : (29:O) ∣ starO (A - (u:O)*x^29) := by
    simpa only [map_ofNat] using map_dvd starO h
  have e2 := mod29 h2
  rw [map_sub,map_mul,map_pow,map_sub,map_mul,map_pow,sub_eq_zero] at e2
  obtain ⟨k,hk⟩ := ratio u
  apply_fun f at hk
  rw [map_pow,map_mul,map_pow,f_gen,map_pow] at hk
  let b := f (starO x)^29
  let v := f (starO u)
  have unit : f A * (v * b) = 1 := by rw [← show f (starO A) = v*b from e2,anti_local]
  have eq : (f A ^ 2 * b)^2 = y^k * ((f x)^29)^2 := by
    calc
      _ = (f (u:O))^2 * ((f x)^29)^2 * (f A * b)^2 := by
        conv_lhs => rw [sq (f A),e1]
        rw [e1]
        ring
      _ = y^k * ((f x)^29)^2 * (f A * (v*b))^2 := by
        rw [hk]; unfold v; ring
      _ = _ := by rw [unit,one_pow,mul_one]
  have inv : (f A ^ 2 * b)^2 * (v * f (starO A))^2 = 1 := by
    rw [←mul_pow,show f A ^ 2 * b * (v * f (starO A)) =
      (f A * (v*b)) * (f A * f (starO A)) by ring, unit,anti_local,one_mul,one_pow]
  obtain ⟨l,hl,he⟩ := detect
  have hy : Log y (T-1) := y_snd
  have left := ((hl.pow 2).mul (power_log (f (starO x)))).pow 2
  have right := (hy.pow k).mul ((power_log (f x)).pow 2)
  rw [←eq] at right
  have bad := congrArg (ell 2 3) (unique inv left right)
  simp only [←nsmul_eq_mul,map_nsmul,he,torsion_zero,smul_zero,add_zero] at bad
  exact (by decide : (2:ℕ) • ((2:ℕ) • (6:F)) ≠ 0) bad

theorem nonprincipal {I : Ideal O} (h : Ideal.span {A} = I^29) : ¬ I.IsPrincipal := by
  rintro ⟨x,hx⟩
  rw [hx,Ideal.span_singleton_pow] at h
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
  exact local_nonunit u x (by rw [mul_comm,hu,sub_self]; exact dvd_zero _)

#print axioms local_nonunit
#print axioms nonprincipal

end
end Proofs.Beal.VariableR203JacobiClass
