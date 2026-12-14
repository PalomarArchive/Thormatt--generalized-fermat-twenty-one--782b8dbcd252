module

public import Proofs.Beal.VariablePlace
import Mathlib.Tactic

/-! # A family criterion for the signed equation a^p+b^p=c^q

All arithmetic data in the criterion are specified before a, b or c
is chosen. The rational sieve works for every pair of odd primes p>q.
Each scale has its own residue-field nonvanishing test. In this version
one place detects the relative units of the conductor-pq field.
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
open VariableCusp VariableRealFactor VariableSubstitution
variable [CharZero k] [CharZero l]
    {B : Type*} [Field B] [NumberField B] [IsCMField B]
    {R W K L M : Type*} [CommRing R] [CommRing W] [Field K] [Field L] [Field M]
    [Algebra W M] [Algebra M T]
    {π : R →+* K} {ρ : W →+* L} {z : B} {hz : IsPrimitiveRoot z p}
    {C : Setup p q k E l T}
variable [IsDomain R] [CharZero R] [IsAdicComplete (Ideal.span {(q:R)}) R]
    [IsDomain W] [CharZero W] [IsAdicComplete (Ideal.span {(q:W)}) W]
    [IsIntegrallyClosed W] [IsFractionRing W M]
    [CharP K q] [CharP L q] [Finite L]
    {A : Place hz C R W M}

namespace Place.Model
variable {br : Branch}

theorem exclude (V : A.Model br π ρ) (test : V.Test)
    {a b : ℤ} {P P₀ : Option (F B × F B)}
    (global : Global hz q a b br P P₀) : False := by
  have hq := (Fact.out : q.Prime).two_le
  have odd : Odd q := Fact.out
  have hg : 2*(q/2)+1=q := by obtain ⟨g,h⟩ := odd; omega
  have pos : 0 < q/2 := by omega
  have hd := V.disk.origin_dvd odd
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg V.disk.kernel hd
  obtain ⟨t,t₀,r,m,a',pair⟩ := global.parameters hg pos C.conductor V.disk.onto V.disk.kernel
    A.localReal A.inject (C.i.comp A.real) A.integral hd V.curve_map hs hr
  let : Fact (Irreducible (branchPoly (A.ι V.d))) :=
    ⟨irreducible_X_pow_sub_C_of_prime (by decide) V.nonsquare⟩
  let : Fact (Irreducible (branchPoly (A.curve br))) :=
    ⟨irreducible_X_pow_sub_C_of_prime (by decide) V.global_nonsquare⟩
  let : IsDedekindDomain (Cover q (A.ι V.d)) := cover_dedekind q V.local_ne
  let : IsDedekindDomain (Cover q (A.curve br)) := cover_dedekind q V.global_ne
  obtain ⟨U,e,hfix,hne⟩ := V.disk.obstruction hg pos A.inject V.square hs hr pair.positive
    pair.difference pair.scalar pair.moments test A.cop C.H A.fix
  apply hne
  apply C.restriction V.curve_map A.root (A.scale br) (show A.beta br = _ from rfl)
    (A.beta_square br) (A.beta_neg br) (V.disk.beta_square V.square) V.sign m U _ hfix
  obtain ⟨P₁,P₂⟩ := global.onCurve odd
  obtain ⟨D₁,d₁⟩ := point_in_range A.real C.i A.inject V.curve_map hs P₁ pair.point
  obtain ⟨D₂,d₂⟩ := point_in_range A.real C.i A.inject V.curve_map hs P₂ pair.point₀
  exact ⟨D₁/D₂,by rw [map_div,d₁,d₂,e]⟩
end Place.Model

/-- Three finite tests on the normalized branch tangents. -/
def Passes (A : Place hz C R W M) (π : R →+* K) (ρ : W →+* L) : Prop :=
  ∀ br : Branch, ∃ V : A.Model br π ρ, V.Test

theorem excludes_points (test : Passes A π ρ) {a b : ℤ} (hn : a*b ≠ 0)
    (points : Points hz q a b) : False := by
  obtain ⟨br,P,P₀,h⟩ := choose_points hz hn points
  obtain ⟨V,u⟩ := test br
  exact V.exclude u h

variable [IsCyclotomicExtension {p} ℚ B]

/-- No primitive solution in nonzero signed integers. The minus-class
condition on B only controls inverted classes. The other ideal test
requires principality only after taking the norm to the real subfield. -/
theorem integer_excluded (test : Passes A π ρ)
    (scalar : VariableSlope.ScalarTests p q)
    (minus : VariableQuotient.NoInvertedClasses q B)
    (norm : NormClasses q B) (units : VariableRealUnit.UnitDetection q B)
    {a b c : ℤ} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (prim : Int.gcd (Int.gcd a b) c = 1) (eq : a^p+b^p=c^q) : False := by
  have hl : 2 < q := by
    have := (Fact.out : q.Prime).two_le
    obtain ⟨g,hg⟩ := (Fact.out : Odd q)
    omega
  exact excludes_points test (mul_ne_zero ha hb)
    (descent hz C.conductor hl scalar minus norm units prim eq hc)

/-- A convenient specialization when q does not divide the class
number of the field of p-th roots. -/
theorem integer_excluded_of_classNumber (test : Passes A π ρ)
    (scalar : VariableSlope.ScalarTests p q)
    (classes : ¬ q ∣ classNumber B) (units : VariableRealUnit.UnitDetection q B)
    {a b c : ℤ} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (prim : Int.gcd (Int.gcd a b) c = 1) (eq : a^p+b^p=c^q) : False := by
  have cop := (Fact.out : q.Prime).coprime_iff_not_dvd.mpr classes
  exact integer_excluded test scalar (VariableQuotient.NoInvertedClasses.of_coprime cop)
    (NormClasses.of_full cop) units ha hb hc prim eq

#print axioms Place.Model.exclude
#print axioms excludes_points
#print axioms integer_excluded
#print axioms integer_excluded_of_classNumber
end
end Proofs.Beal.VariableDescent
