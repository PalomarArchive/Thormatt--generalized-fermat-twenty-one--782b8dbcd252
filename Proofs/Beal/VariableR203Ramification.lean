module

public import Proofs.Beal.VariableR203OrbitUnits
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # Normalized valuation of 29 at conductor 203 -/

@[expose] public section
namespace Proofs.Beal.VariableR203Ramification

open NumberField VariableR203OrbitUnits
noncomputable section
set_option maxHeartbeats 900000

local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
local instance : IsGalois ℚ E := IsCyclotomicExtension.isGalois {203} ℚ E
private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem value (v : IsDedekindDomain.HeightOneSpectrum O) (h : (29:O) ∈ v.asIdeal) :
    v.intValuation 29 = WithZero.exp (-28 : ℤ) := by
  let p := Ideal.span {((29:ℕ):ℤ)}
  have : v.asIdeal.LiesOver p := by
    apply (Ideal.liesOver_span_iff v.2.ne_top
      (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 29))).mpr
    rw [map_natCast]
    exact h
  have he : p.map (algebraMap ℤ O) = Ideal.span {(29:O)} := by
    unfold p
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
    rfl
  have hn : p.map (algebraMap ℤ O) ≠ ⊥ := by
    rw [he,Ne,Ideal.span_singleton_eq_bot]; norm_num
  have idx : p.ramificationIdxIn O = 28 := by
    simpa only [p,pow_zero,one_mul,show 29-1 = (28:ℕ) by decide] using
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq 203 E (p:=29) (m:=7) (k:=0)
        (by decide) (by decide)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p v.asIdeal Gal(E/ℚ),
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p v.asIdeal hn,he] at idx
  rw [v.intValuation_eq_exp_neg_multiplicity (by norm_num : (29:O) ≠ 0),idx]
  norm_cast

#print axioms value

end
end Proofs.Beal.VariableR203Ramification
