module

public import Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # Arithmetic data for descent at one place

The tests are on the fields and on their units. They make no reference
to a solution of the integer equation or to a division point.
-/

@[expose] public section
namespace Proofs.Beal.VariableDescent
open VariableCover VariableLocalization VariableDetection VariableExceptional
open NumberField
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact (Odd q)]
variable {k E l T : Type*} [Field k] [Field E] [NumberField E] [IsCMField E]
    [Algebra k E] [FiniteDimensional k E] [IsCyclotomicExtension {p*q} ℚ E]
    [Field l] [Field T] [Algebra l T]

structure Setup (p q : ℕ) (k E l T : Type*) [Field k] [Field E] [NumberField E]
    [IsCMField E] [Algebra k E] [Field l] [Field T] [Algebra l T] where
  j : E ≃+* E
  fixed : ∀ a : k, j (algebraMap k E a) = algebraMap k E a
  r : k
  primitive : IsPrimitiveRoot r q
  coprime : (Module.finrank k E).Coprime q
  i : k →+* l
  f : E →+* T
  square : f.comp (algebraMap k E) = (algebraMap l T).comp i
  H : T →+* T
  compat : ∀ x, H (f x) = f (IsCMField.complexConj E (j x))
  minus : NoInvertedClasses q j
  units : ∀ u, powerMap q f (relativeClass q j u) = 1 → relativeClass q j u = 1
  conductor : q < p

namespace Setup
variable (C : Setup p q k E l T)

theorem restriction {d : k} {e : l} [IsDedekindDomain (Cover q d)]
    [IsDedekindDomain (Cover q e)] [Fact (Irreducible (branchPoly d))]
    [Fact (Irreducible (branchPoly e))] (hi : C.i d=e)
    {s w β : E} (hw : IsPrimitiveRoot w p) (hs : Scale p q w s)
    (hb : β = s * ((1+w)/(1-w))) (hβ : β^2=algebraMap k E d)
    (neg : C.j β = -β)
    {b : T} (hb' : b^2=algebraMap l T e) (sign : C.f β=b)
    (m : ℕ) (Q : ClassGroup (Cover q e))
    (power : Q^(q^m:ℕ) ∈ Set.range (classMap q C.i hi))
    (fixed : powerMap q C.H (signedCharacter q b hb' Q) = signedCharacter q b hb' Q) :
    signedCharacter q b hb' Q = 1 := by
  have hp := (Fact.out : p.Prime)
  have hq := (Fact.out : q.Prime)
  have odd := hp.odd_of_ne_two (lt_of_le_of_lt hq.two_le C.conductor).ne'
  have cp := (Nat.coprime_primes hq hp).mpr C.conductor.ne
  have hξ := C.primitive.map_of_injective (algebraMap k E).injective
  have fj := C.fixed C.r
  have reps := VariableExclusion.representatives C.j hξ fj odd hw hs hb hβ C.fixed neg
  exact VariableExclusion.exclusion C.r C.primitive β hβ C.coprime C.j reps
    C.i hi C.f C.square b hb' sign (detect_class C.j C.minus C.f C.units) C.H
    (inverted C.j hξ fj odd cp C.minus C.f C.H C.compat) m Q power fixed

#print axioms restriction
end Setup
end
end Proofs.Beal.VariableDescent
