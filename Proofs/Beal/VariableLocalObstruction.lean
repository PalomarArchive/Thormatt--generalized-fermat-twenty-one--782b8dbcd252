module

public import Proofs.Beal.VariableLocal
public import Proofs.Beal.VariableLocalization
import Mathlib.Tactic

/-! # The local obstruction to global divisibility

A tangent satisfying the finite residue test gives a division point whose
character is fixed by the specified automorphism and nontrivial. The
automorphism only needs to fix the image of integral coefficients.
-/

@[expose] public section
namespace Proofs.Beal.VariableCusp
open Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g n m r : ℕ}
open VariableCover VariableCharacter
variable {W L : Type*} [CommRing W] [Field L] {ρ : W →+* L} {x d : R}
open VariableLocalization

variable [Fact q.Prime] [Fact (Odd q)] [CharP L q] [Finite L]
    {k T F : Type*} [Field k] [CharZero k] [Field T] [Algebra k T]
    [Field F] [Algebra W F] [IsFractionRing W F] [Algebra F T]
    {ι : R →+* k} {S : R → R}
    [IsDomain R] [CharZero R] [IsAdicComplete (Ideal.span {(q:R)}) R] [CharP K q]
    [IsDomain W] [CharZero W] [IsAdicComplete (Ideal.span {(q:W)}) W] [IsIntegrallyClosed W]
    [IsDedekindDomain (Cover q (ι d))] [Fact (Irreducible (branchPoly (ι d)))]
    {t t₀ u : R} {v : ℕ → K} {a : K}

abbrev through (W F T : Type*) [CommRing W] [Field F] [Field T] [Algebra W F] [Algebra F T] :=
  (algebraMap F T).comp (algebraMap W F)

theorem Disk.obstruction (D : Disk q π ρ x d)
    (hg : 2*g+1=q) (hgpos : 0<g) (hι : Function.Injective ι)
    (square : ∀ b, algebraMap k T (ι b) = through W F T (D.lift b))
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1)
    (hm : 1 ≤ m) (diff : t-t₀=(q:R)^m*u)
    (ha : a^(q-1)=1) (mom : ∀ j < g, π u * π t₀^(2*j) = a * v j)
    (test : D.Test v) (cop : (Module.finrank F T).Coprime q)
    (H : T →+* T) (fix : ∀ z, H (through W F T z)=through W F T z) :
    let χ := signedCharacter q (through W F T D.β) (D.beta_square square)
    ∃ U : ClassGroup (Cover q (ι d)),
      pointClass hι hs t / pointClass hι hs t₀ = U^(q^m:ℕ) ∧
      powerMap q H (χ U) = χ U ∧ χ U ≠ 1 := by
  intro χ
  obtain ⟨U,b,eq,read,nonzero⟩ := D.division hg hgpos hι square hs hr hm diff ha mom
  refine ⟨U,eq,read.fixed ?_,?_⟩
  · intro z hz
    obtain ⟨w,hw⟩ := hz
    change QuotientGroup.mk' (powers q T) (Units.map H.toMonoidHom z) = _
    apply congrArg (QuotientGroup.mk' (powers q T))
    apply Units.ext
    change H (z:T) = (z:T)
    rw [←hw,fix]
  · intro one
    apply nonzero test
    change Reads q ρ (through W F T) (χ U) b at read
    rw [one] at read
    exact read.detect D.kernelW Fact.out cop

#print axioms Disk.obstruction
end
end Proofs.Beal.VariableCusp
