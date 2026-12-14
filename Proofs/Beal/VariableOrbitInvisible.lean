module

public import Proofs.Beal.VariableOrbitLocalMap
public import Proofs.Beal.VariableDetection
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.Tactic

/-! # Power classes and constant reductions

An invisible power class has an integral qth power reduction for
every integral representative of every multiple. The weaker first
derivative test only needs constancy at every truncated local map.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitInvisible
open NumberField Polynomial IsDedekindDomain VariableOrbitUnits
open VariableOrbitLocalMap VariableCover VariableLocalization
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 700000

abbrev Γ := WithZero (Multiplicative ℤ)

def Invisible (q : ℕ) {N : ℕ} [NeZero N] (v : PowerClasses q (E N)) : Prop :=
  ∀ (k : ℕ) (w : O N) (a : (E N)ˣ), (a:E N) = (w:E N) → powerClass q a = v^k →
    ∃ t : O N, (q:O N) ∣ w - t^q

/-- The class dies at each prime over q in some valued extension preserving
the normalized valuation at that prime. -/
def LocallyTrivial (q : ℕ) {N : ℕ} [NeZero N] (c : PowerClasses q (E N)) : Prop :=
  ∀ v : HeightOneSpectrum (O N), (q:O N) ∈ v.asIdeal →
    ∃ (L : Type) (_ : Field L) (f : E N →+* L) (ν : Valuation L Γ),
      (∀ x, ν (f x) = v.valuation (E N) x) ∧ powerMap q f c = 1

variable {q : ℕ} [hq : Fact q.Prime]

private instance : CharP (B q) q := by
  apply charP_of_injective_ringHom (f:=AdjoinRoot.of (cyclotomic q (ZMod q)))
  apply AdjoinRoot.of.injective_of_degree_ne_zero
  rw [degree_eq_natDegree (cyclotomic_ne_zero q _),natDegree_cyclotomic]
  exact_mod_cast (Nat.totient_pos.mpr hq.out.pos).ne'

theorem constants (x : B q) : ∃ c : ZMod q, x^q = algebraMap (ZMod q) (B q) c := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p s hp hs =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hs
      exact ⟨a+b,by rw [map_add,add_pow_char,ha,hb,map_add]⟩
    | monomial n a =>
      refine ⟨a^q,?_⟩
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
        mul_pow,pow_right_comm (AdjoinRoot.root _),←show T q = AdjoinRoot.root _ from rfl,
        T_pow,one_pow,mul_one,←map_pow]
      rfl

theorem flat_of_congruence {N : ℕ} [NeZero N] {w t : O N}
    (h : (q:O N) ∣ w-t^q) : Flat q w := by
  intro φ
  obtain ⟨c,hc⟩ := constants (φ t)
  obtain ⟨u,hu⟩ := h
  have r := congrArg φ hu
  rw [map_sub,map_pow,map_mul,map_natCast,CharP.cast_eq_zero (B q) q,
    zero_mul,sub_eq_zero] at r
  exact ⟨c,r.trans hc⟩

#print axioms constants
#print axioms flat_of_congruence
end
end Proofs.Beal.VariableOrbitInvisible
