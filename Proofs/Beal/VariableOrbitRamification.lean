module

public import Proofs.Beal.VariableOrbitUnits
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-! # The normalized value of the exponent at cyclotomic level divisible by q exactly once -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRamification
open NumberField VariableOrbitUnits
noncomputable section
set_option maxHeartbeats 900000

variable {N p q : ℕ} [NeZero N] [hq : Fact q.Prime]
local instance : IsGalois ℚ (E N) := IsCyclotomicExtension.isGalois {N} ℚ (E N)

theorem value (hN : N=p*q) (hn : ¬q ∣ p)
    (v : IsDedekindDomain.HeightOneSpectrum (O N)) (h : (q:O N) ∈ v.asIdeal) :
    v.intValuation q = WithZero.exp (1-(q:ℤ)) := by
  let P := Ideal.span {(q:ℤ)}
  have : v.asIdeal.LiesOver P := by
    apply (Ideal.liesOver_span_iff v.2.ne_top (Nat.prime_iff_prime_int.mp hq.out)).mpr
    rw [map_natCast]
    exact h
  have he : P.map (algebraMap ℤ (O N)) = Ideal.span {(q:O N)} := by
    unfold P
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  have nz : (q:O N) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
  have ne : P.map (algebraMap ℤ (O N)) ≠ ⊥ := by
    rw [he,Ne,Ideal.span_singleton_eq_bot]
    exact nz
  have idx : P.ramificationIdxIn (O N) = q-1 := by
    simpa only [P,pow_zero,one_mul] using
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq N (E N) (p:=q) (m:=p) (k:=0)
        (by rw [hN,pow_one,mul_comm]) hn
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx P v.asIdeal Gal((E N)/ℚ),
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P v.asIdeal ne,he] at idx
  rw [v.intValuation_eq_exp_neg_multiplicity nz,idx]
  congr 1
  have := hq.out.one_lt
  omega

#print axioms value
end
end Proofs.Beal.VariableOrbitRamification
