module

public import Proofs.Beal.VariableOrbitRamification
public import Proofs.Beal.VariableOrbitInvisible
public import Proofs.Beal.VariableAwayAssembly
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic

/-! # Normalized exponent places on an unramified Witt extension -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWittPlaces
open NumberField IsDedekindDomain VariableAmbient VariableWitt
open VariableOrbitUnits (E O)
open VariableOrbitInvisible (Γ)
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8500

variable (q : ℕ) [hq : Fact q.Prime] (M : Type) [Field M] [Finite M] [CharP M q]
abbrev A := integralClosure (W q M) (T q M)

scoped instance fd : FiniteDimensional (U q M) (T q M) :=
  FiniteDimensional.of_finrank_pos (by rw [degree];have := hq.out.one_lt;omega)
scoped instance tors : Module.IsTorsionFree (W q M) (T q M) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (incl_injective q M)

scoped instance frac : IsFractionRing (A q M) (T q M) :=
  integralClosure.isFractionRing_of_finite_extension (A:=W q M) (U q M) (T q M)

local instance finite : Module.Finite (W q M) (A q M) :=
  IsIntegralClosure.finite (W q M) (U q M) (T q M) (A q M)

theorem ramification_le (v : HeightOneSpectrum (W q M))
    (w : HeightOneSpectrum (A q M)) [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx (W q M) ≤ q-1 := by
  let _ : Fintype (v.asIdeal.primesOver (A q M)) :=
    (Algebra.QuasiFinite.finite_primesOver _).fintype
  let a : v.asIdeal.primesOver (A q M) := ⟨w.asIdeal,w.2,inferInstance⟩
  let _ := frac q M
  have eq := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (A q M)
  rw [←IsFractionRing.finrank_eq (W q M) (U q M) (A q M) (T q M),degree] at eq
  refine (Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos w.asIdeal (W q M))).trans ?_
  rw [←eq]
  exact Finset.single_le_sum (f:=fun a : v.asIdeal.primesOver (A q M) =>
    a.1.ramificationIdx (W q M) * a.1.inertiaDeg (W q M)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)

theorem exists_place : ∃ w : HeightOneSpectrum (A q M), (q:A q M) ∈ w.asIdeal ∧
    ∃ e : ℕ, e ≤ q-1 ∧ w.intValuation (q:A q M) = WithZero.exp (-(e:ℤ)) := by
  let v : HeightOneSpectrum (W q M) := ⟨Ideal.span {(q:W q M)},
    (Ideal.span_singleton_prime (prime_q q M).ne_zero).mpr (prime_q q M),
    mt Ideal.span_singleton_eq_bot.mp (prime_q q M).ne_zero⟩
  let _ : v.asIdeal.IsPrime := v.2
  obtain ⟨a⟩ := Ideal.nonempty_primesOver (S:=A q M) v.asIdeal
  let w : HeightOneSpectrum (A q M) := ⟨a.1,a.2.1,Ideal.ne_bot_of_mem_primesOver v.ne_bot a.2⟩
  let _ : w.asIdeal.LiesOver v.asIdeal := a.2.2
  refine ⟨w,?_,_,ramification_le q M v w,?_⟩
  · have hv : (q:W q M) ∈ v.asIdeal := Ideal.subset_span rfl
    rw [Ideal.over_def w.asIdeal v.asIdeal] at hv
    rw [←map_natCast (algebraMap (W q M) (A q M))]
    exact hv
  · have one : v.intValuation (q:W q M) = WithZero.exp (-1:ℤ) := by
      rw [v.intValuation_eq_exp_neg_multiplicity (prime_q q M).ne_zero]
      change WithZero.exp (-(multiplicity v.asIdeal v.asIdeal:ℤ)) = _
      rw [multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.ne_bot)]
      rfl
    have eq := HeightOneSpectrum.intValuation_liesOver v w (q:W q M)
    rw [map_natCast (algebraMap (W q M) (A q M)),one,←WithZero.exp_nsmul,nsmul_eq_mul,mul_neg_one] at eq
    exact eq.symm

#print axioms exists_place
end
end Proofs.Beal.VariableOrbitWittPlaces
