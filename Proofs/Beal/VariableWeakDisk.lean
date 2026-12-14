module

public import Proofs.Beal.VariableAwayJointDisk
public import Proofs.Beal.VariableCommonDepth
import Mathlib.Tactic

/-! # Division without requiring every conjugate to pass

The division construction produces a fixed class at every place.
Nontriviality is conditional on the tangent test at that particular
place. All divisions have the same depth from the global integer data.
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

theorem Disk.weak_obstruction (D : Disk q π ρ x d)
    (hg : 2*g+1=q) (hgpos : 0<g) (hι : Function.Injective ι)
    (square : ∀ b, algebraMap k T (ι b) = through W F T (D.lift b))
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1)
    (hm : 1 ≤ m) (diff : t-t₀=(q:R)^m*u)
    (ha : a^(q-1)=1) (mom : ∀ j < g, π u * π t₀^(2*j) = a * v j)
    (cop : (Module.finrank F T).Coprime q)
    (H : T →+* T) (fix : ∀ z, H (through W F T z)=through W F T z) :
    let χ := signedCharacter q (through W F T D.β) (D.beta_square square)
    ∃ U : ClassGroup (Cover q (ι d)),
      pointClass hι hs t / pointClass hι hs t₀ = U^(q^m:ℕ) ∧
      powerMap q H (χ U) = χ U ∧ (D.Test v → χ U ≠ 1) := by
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
  · intro test one
    apply nonzero test
    change Reads q ρ (through W F T) (χ U) b at read
    rw [one] at read
    exact read.detect D.kernelW Fact.out cop

#print axioms Disk.weak_obstruction
end
end Proofs.Beal.VariableCusp

namespace Proofs.Beal.VariableWeakDisk
open VariableAwayJointDisk
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableAwayAssembly VariableCover
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] {w : L} {j : L →+* L}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)

def TestAt (hw : IsPrimitiveRoot w p) (hneg : j w = w⁻¹) (ho : Odd q) : Prop :=
  ∀ (δ : K j), (δ : L) = 2 - (w^q+(w^q)⁻¹) →
    (VariableAwayDisk.disk h.ne h.odd ho hw hneg br).Test
      (br.target (q/2) δ (π q j (VariableAwayDisk.origin h.ne h.odd ho hw hneg br)))

variable (odd : Odd q) (hw : IsPrimitiveRoot w p) (hneg : j w = w⁻¹)

variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}

theorem division
    [IsDedekindDomain (Cover q (curve E h hv br))]
    [IsDedekindDomain (Cover q (localCurve h br odd hw hneg))]
    [Fact (Irreducible (branchPoly (localCurve h br odd hw hneg)))]
    (global : Global hv q a b br P P₀) :
    let D := globalPointClass (real E h hv) (global.onCurve odd).1 /
      globalPointClass (real E h hv) (global.onCurve odd).2
    let χ := signedCharacter q (localBeta h br odd hw hneg) (localSquare h br odd hw hneg)
    ∃ (u : ClassGroup (Cover q (localCurve h br odd hw hneg))),
      classMap q (baseMap E h hw hneg) (curve_map E h hv br odd hw hneg) D = u^(q^(br.depth q a b) : ℕ) ∧
      powerMap q (H q L) (χ u) = χ u ∧ (TestAt h br hw hneg odd → χ u ≠ 1) := by
  intro D χ
  have two := hq.out.two_le
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  have pos : 0 < q/2 := by omega
  let A := VariableAwayDisk.disk h.ne h.odd odd hw hneg br
  have hd := A.origin_dvd odd
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg A.kernel hd
  have hc := curve_map E h hv br odd hw hneg
  obtain ⟨t,t₀,r,l,pair⟩ := global.common_parameters hg pos h.ne A.onto A.kernel
    (localReal E h hw hneg hv) (ι_injective q j)
    ((baseMap E h hw hneg).comp (real E h hv)) (integral E h hw hneg hv) hd hc hs hr
  obtain ⟨u,eq,hfix,hne⟩ := A.weak_obstruction hg pos (ι_injective q j)
    (VariableAwayDisk.square h.ne h.odd odd hw hneg br) hs hr pair.positive pair.difference pair.scalar
    pair.moments (degree_coprime q L)
    (H q L) (H_incl q)
  refine ⟨u,?_,hfix,fun test => hne (test _ (VariableAwayAssembly.delta_residue E h hw hneg hv))⟩
  dsimp only [D]
  rw [map_div,globalPointClass_map _ _ (ι_injective q j) hc hs _ pair.point,
    globalPointClass_map _ _ (ι_injective q j) hc hs _ pair.point₀,eq]

#print axioms division

end
end Proofs.Beal.VariableWeakDisk
