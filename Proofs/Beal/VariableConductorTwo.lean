module

public import Proofs.Beal.VariableConductorTransfer
public import Proofs.Beal.VariableConductorKlein
public import Proofs.Beal.VariableConductorTame
import Mathlib.Tactic

/-! # The two tests in degree q−1 for a safe prime

Use two quadratic subfields over the maximal real subfield of the
q-th cyclotomic field. The remaining cyclotomic class number cancels.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorTwo
open NumberField VariableAwayFields VariableConductorGenerator
open VariableConductorFields VariableConductorTame VariableConductorKlein
open VariableConductorSubfields VariableMultiples VariableConductorCases
open VariableConductorCriterion (Certificate)
open scoped VariableConductorNormData
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q) (g : IsPrimitiveRoot (4:ZMod p) q) (safe : p=2*q+1)
variable {ℓ : ℕ} [Fact ℓ.Prime] (N : VariableConductorNormData.Certificate p q ℓ) (odd : Odd q)

abbrev realField := Fixed (C E h odd)
abbrev imaginaryField := Fixed (J E h * C E h odd)

def Tests : Prop := q.Coprime (classNumber (realField E h odd)) ∧
    q.Coprime (classNumber (imaginaryField E h odd))

include g safe N in
theorem no_inverted (test : Tests E h odd) :
    VariableDetection.NoInvertedClasses q (j E h) := by
  let L := CyclotomicField q ℚ
  let _ : IsCyclotomicExtension {q} ℚ L := CyclotomicField.isCyclotomicExtension q ℚ
  let _ : Algebra L (K E h) := (incl E h L).toAlgebra
  let _ : IsScalarTower ℚ L (K E h) := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [eq_ratCast,map_ratCast]
  let _ : FiniteDimensional L (K E h) := Module.Finite.of_restrictScalars_finite ℚ L _
  let _ : IsGalois ℚ E := IsCyclotomicExtension.isGalois {p*q} ℚ E
  let _ : IsGalois (K E h) E := IsGalois.tower_top_of_isGalois ℚ (K E h) E
  have hz := z_primitive E h
  have hξ := xi_primitive E h
  have fix := j_xi E h hξ.pow_eq_one
  have norms := VariableConductorUnitSpan.unitNorms N hz hξ
    ((Nat.coprime_primes hq.out hp.out).mpr h.ne) odd (deg₂ E h g safe L)
    (degq E h g) (τ E h) (gen E h) (tau_z E h) (tau_xi E h) (j E h)
    (j_z E h hz.pow_eq_one) fix (j₀ E h) (fixes E h L) (compat E h)
  have power : hz.toInteger ^ p = 1 := Subtype.ext hz.pow_eq_one
  have inverse : hz.toInteger ^ (p-1) * hz.toInteger = 1 := by
    rw [←pow_succ,Nat.sub_add_cancel hp.out.one_le,power]
  have classes := bound_coprime (J E h) (C E h odd) odd test.1 test.2
  have sq : j₀ E h ^ 2 = 1 := by
    rw [pow_two]
    apply RingEquiv.ext
    exact VariableConductorFields.square E h
  refine VariableConductorTransfer.no_inverted (τ E h) (gen E h) (j E h)
    (j₀ E h) (compat E h) sq (tame_power E h odd) (tau_comm E h)
    (j_sq E h) power inverse ?_ odd (period E h g) hξ fix norms classes
  intro σ eq
  exact sep E h σ (congrArg (fun a : 𝓞 E => (a:E)) eq)

variable [ho : Fact (Odd q)] (D : Certificate p q) (cover : D.Coverage)
include safe N cover in
theorem excluded [IsCMField E] (test : Tests E D.range ho.out) : Excluded p q := by
  let B := CyclotomicField p ℚ
  let _ : IsCyclotomicExtension {p} ℚ B := CyclotomicField.isCyclotomicExtension p ℚ
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  have no := no_inverted E D.range (generator safe) safe N ho.out test
  intro a b c nz prim
  exact D.excluded_of_minus cover E no (VariableConductorReal.norm_classes B safe ho.out) nz prim

theorem case253 (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {23*11} ℚ L]
    [IsCMField L] (test : Tests L cert23.range (by decide)) :
    Excluded 23 11 := by
  intro a b c nz prim
  exact excluded L (by decide : 23=2*11+1) VariableConductorNormData.cert23
    cert23 cover23 test nz prim

theorem case55 (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {11*5} ℚ L]
    [IsCMField L] (test : Tests L cert11.range (by decide)) :
    Excluded 11 5 := by
  intro a b c nz prim
  exact excluded L (by decide : 11=2*5+1) VariableConductorNormData.cert11
    cert11 cover11 test nz prim

#print axioms no_inverted
#print axioms excluded
#print axioms case253
#print axioms case55
end
end Proofs.Beal.VariableConductorTwo
