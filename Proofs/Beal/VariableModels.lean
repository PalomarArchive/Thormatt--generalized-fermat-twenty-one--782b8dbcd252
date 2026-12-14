module

public import Proofs.Beal.VariableAssembly
public import Proofs.Beal.VariableWittDisk
public import Proofs.Beal.VariableLocalizationTest
public import Proofs.Beal.VariableMatrix
import Mathlib.Tactic

/-! # Cyclotomic family criterion

The residue field supplies both the relative unit matrix and the three
tangent tests. The global hypotheses consist of scalar congruences, a
real unit certificate, and class group conditions. The last can all be
discharged by one class number test at conductor pq.
-/

@[expose] public section
namespace Proofs.Beal.VariableModels

open NumberField VariableWitt VariableAmbient VariableDescent VariableDetection
open VariableRealFactor VariableCusp VariableAssembly
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] {w : L} {j : L →+* L}
variable (h : q < p) (hw : IsPrimitiveRoot w p) (hneg : j w = w⁻¹)
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B} (hv : IsPrimitiveRoot v p)

/-- At each scale the test depends only on the finite residue data
and the first correction digit of the normalized Teichmüller lifts. -/
def Tests (ho : Odd q) : Prop :=
  ∀ (br : Branch) (δ : K j), (δ : L) = 2 - (w^q+(w^q)⁻¹) →
    (VariableWittDisk.disk h ho hw hneg br).Test
      (br.target (q/2) δ (π q j (VariableWittDisk.origin h ho hw hneg br)))

section Models
variable [IsCMField E] (ho : Odd q) (minus : NoInvertedClasses q (VariableFields.j E h))
  (units : LocalUnits E h hw)

def model (br : Branch) : (place E h hw hneg hv ho minus units).Model br (π q j) (ρ q L) where
  x := VariableWittDisk.origin h ho hw hneg br
  d := VariableWittDisk.constant h ho hw hneg br
  disk := VariableWittDisk.disk h ho hw hneg br
  square := VariableWittDisk.square h ho hw hneg br
  sign := (VariableAssembly.sign E h hw hneg hv ho minus units br).trans
    (VariableWittDisk.sign h ho hw hneg br).symm
  nonsquare := VariableWittDisk.nonsquare h ho hw hneg br

theorem passes (tests : Tests h hw hneg ho) :
    Passes (place E h hw hneg hv ho minus units) (π q j) (ρ q L) :=
  fun br => ⟨model E h hw hneg hv ho minus units br, tests br _ (delta_residue E h hw hneg hv)⟩
end Models

variable [ho : Fact (Odd q)] [Algebra (ZMod q) L]

theorem local_units (rank : VariableLocalMatrix.FullRank p q w) : LocalUnits E h hw := by
  have hz := VariableFields.z_primitive E h
  have ht := VariableFields.xi_primitive E h
  exact VariableLocalizationTest.units hz ht ((Nat.coprime_primes hq.out hp.out).mpr h.ne)
    (VariableFields.primitive E h) (hp.out.odd_of_ne_two (hq.out.two_le.trans_lt h).ne')
    (VariableFields.degree E h) (VariableFields.j E h) (VariableFields.j_z E h hz.pow_eq_one)
    (VariableFields.j_xi E h ht.pow_eq_one) (VariableFields.fixed E h)
    (f E h hw) hw (f_z E h hw) (f_xi E h hw) rank

variable (rank : VariableLocalMatrix.FullRank p q w) (tests : Tests h hw hneg ho.out)
  (scalar : VariableSlope.ScalarTests p q) (cert : VariableMatrix.Certificate p q)
  {a b c : ℤ}

include hv rank tests scalar cert in
/-- It suffices to check the inverted classes at conductor pq and the
norm classes at conductor p. -/
theorem integer_excluded_of_minus [IsCMField E]
    (minus : NoInvertedClasses q (VariableFields.j E h)) (norm : NormClasses q B)
    (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) : a^p+b^p ≠ c^q := by
  have hl : 2 < q := by
    have := hq.out.two_le
    obtain ⟨g,hg⟩ := ho.out
    omega
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  exact VariableDescent.integer_excluded
    (passes E h hw hneg hv ho.out minus (local_units E h hw rank) tests)
    scalar (VariableFields.minus E h minus) norm (VariableMatrix.unit_detection h hl cert)
    ha hb hc prim

include rank tests scalar cert in
/-- A single class number test at conductor pq suffices. -/
theorem integer_excluded (classes : ¬q ∣ classNumber (CyclotomicField (p*q) ℚ))
    (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) : a^p+b^p ≠ c^q := by
  have lt := hq.out.two_le.trans_lt h
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ : IsCyclotomicExtension {p*q} ℚ (CyclotomicField (p*q) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p*q) ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p,rfl,lt⟩
  let _ := IsCyclotomicExtension.Rat.isCMField (CyclotomicField (p*q) ℚ) (S := {p*q})
    ⟨p*q,rfl,lt.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  have cop := hq.out.coprime_iff_not_dvd.mpr classes
  exact integer_excluded_of_minus (CyclotomicField (p*q) ℚ) h hw hneg
    (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)) rank tests scalar cert
    (NoInvertedClasses.of_coprime _ cop)
    (NormClasses.of_full (VariableFields.classNumber_coprime _ h cop)) nz prim

#print axioms model
#print axioms passes
#print axioms local_units
#print axioms integer_excluded_of_minus
#print axioms integer_excluded

end
end Proofs.Beal.VariableModels
