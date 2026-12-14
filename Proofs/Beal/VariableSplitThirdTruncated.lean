module

public import Proofs.Beal.VariableSplitThirdNonpower
public import Proofs.Beal.VariableIntegral
import Mathlib.Tactic

/-! # The depth-26 obstruction survives every unramified residue extension -/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdTruncated

noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {k : Type*} [Field k]

open PowerSeries VariableLocalMatrix
open scoped PowerSeries

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {L : Type*} [Field L] [CharP L 29]
local notation "R" => Truncated 29 L
local notation "t" => T 29 L

theorem constant (z : R) : ∃ a : L, z^29 = scalar 29 a := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
  have : CharP L⟦X⟧ 29 := charP_of_injective_ringHom (C: L →+* L⟦X⟧).injective 29
  have k : X ∣ f - C (constantCoeff f) := X_dvd_iff.mpr (by simp)
  obtain ⟨g,hg⟩ := k
  refine ⟨constantCoeff f ^ 29,?_⟩
  change reduce 29 L f ^ 29 = reduce 29 L (C _)
  rw [←map_pow (reduce 29 L),map_pow C,←sub_eq_zero,←map_sub,←sub_pow_char,hg,mul_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _)

theorem nonconstant (a : L) : scalar 29 a ≠ 1+11*t^26+2*t^27 := by
  intro e
  have h : reduce 29 L (C a) = reduce 29 L (1+11*X^26+2*X^27) := by
    rw [map_add,map_add,map_one,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat]
    exact e
  have d : (X:L⟦X⟧)^28 ∣ C a-(1+11*X^26+2*X^27) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have u := (X_pow_dvd_iff.mp d) 26 (by decide)
  have x : (11:L) ≠ 0 := by
    rw [show (11:L)=((11:ℕ):L) by norm_num,Ne,CharP.cast_eq_zero_iff L 29]
    decide
  simp [coeff_X_pow,x] at u

open VariableSplitThirdNonpower

theorem nzd :
    N (1+t) ≠ 0 ∧ D (1+t) ≠ 0 := by
  have h := VariableSplitThirdResultant.inverse t (nilpotent 29 L)
  have : Nontrivial (Truncated 29 L) := Function.Injective.nontrivial
    (scalar_injective (K:=L) (q:=29))
  exact ⟨right_ne_zero_of_mul (ne_of_eq_of_ne h one_ne_zero),left_ne_zero_of_mul (ne_of_eq_of_ne h one_ne_zero)⟩

theorem obstruction (z : R) : z^29 ≠ N (1+t) * D (1+t)^28 := by
  intro e
  have h := VariableSplitThirdResultant.ratio t (nilpotent 29 L)
  change N (1+t) = _ * D (1+t) at h
  obtain ⟨u,hu⟩ : IsUnit (D (1+t)) := VariableSplitThirdResultant.denominator_unit t (nilpotent 29 L)
  have b : (z*↑u⁻¹)^29 = 1+11*t^26+2*t^27 := by
    rw [mul_pow,e,h,mul_assoc _ (D (1+t)) (D (1+t)^28),←pow_succ',←hu,mul_assoc,←mul_pow,Units.mul_inv,one_pow,mul_one]
  obtain ⟨a,ha⟩ := constant (L:=L) (z*(↑u⁻¹:R))
  exact nonconstant a (ha.symm.trans b)

#print axioms constant
#print axioms nonconstant
#print axioms obstruction

end
end Proofs.Beal.VariableSplitThirdTruncated
