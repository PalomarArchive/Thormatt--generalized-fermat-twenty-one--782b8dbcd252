module

public import Proofs.Beal.VariableSplitSymbolJetTail
public import Proofs.Beal.VariableSplitSymbolJetSum
public import Proofs.Beal.VariableSplitFiltrationCharacters
public import Proofs.Beal.VariableSplitPlaceBase
import Mathlib.Tactic

/-! # The base and logarithmic deep evaluations

All lifts for the different weights use the same precision. The
principal-unit logarithm and the alternating sum therefore have a
common residue polynomial even if the representative has high degree.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetHigh
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationLift
  VariableSplitFiltrationCoordinates VariableSplitFiltrationLog
  VariableSplitFiltrationCancel VariableSplitSymbolJetBound
  VariableSplitSymbolJetFirst VariableSplitSymbolJetSum
  VariableSplitFiltrationLFamily VariableSplitSymbolTorsionLift
noncomputable section
set_option maxHeartbeats 1300000

variable {p h m N M k : ℕ} [Fact p.Prime] {K : Type*} [Field K] {P : Place K p}
  {a : K} {U : (ZMod p)[X]}

omit [Fact p.Prime] in
theorem exponent (i : ℕ) (ha : UnitAt P a) :
    P.v (P.π^(p+i)*a) = (↑((p+i:ℕ):ℤ) : WithTop ℤ) := by
  rw [P.v.map_mul,show P.v a=0 from ha,add_zero,←zpow_natCast,
    VariableSplitFiltrationStep.value]

theorem family (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (i : ℕ) (ha : UnitAt P a) (hu : U.coeff 0=1)
    (r : reduce P a=image p (C (P.r a)*U)) (lo : 2≤k) (hi : k≤m) :
    red (Lchar P j k (P.π^(p+i)*a))=(logarithm U).coeff k := by
  obtain ⟨b,hb⟩ := VariableSplitFiltrationLCharacter.exists_model j P
    (mul_ne_zero (pow_ne_zero (p+i) P.uniform_ne) ha.ne)
  have e : b.v=(p+i:ℕ) := WithTop.coe_injective (hb.value.symm.trans (exponent i ha))
  have q : reduce P (P.π^(p+i)*a/P.π^b.v)=image p (C (P.r a)*U) := by
    rw [e,zpow_natCast,mul_div_cancel_left₀ _ (pow_ne_zero _ P.uniform_ne)]
    exact r
  have t := VariableSplitFiltrationLPrincipal.fits j ram hb q
  rw [VariableSplitFiltrationLPrincipal.model_first j ram hb lo hi]
  exact VariableSplitFiltrationLCoeff.low_eq j b.logs t ha.res hu (by omega) hi

theorem deep (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (i : ℕ) (ha : UnitAt P a) (hu : U.coeff 0=1)
    (r : reduce P a=image p (C (P.r a)*U)) :
    ∃ z : ZMod p, D P j (P.π^(p+i)*a)=up z ∧
      2*z=twice_base (logarithm U) (C (P.r a)*X^i*U) i (m-1) := by
  have z : UnitAt P (1-P.π^(p+i)*a) :=
    ((P.power _).byInt ha.int).shift (by have := j.ram;omega)
  have top : V P (P.π^(p+i)*a)=(↑(p+i:ℕ):ZMod (p^2)) := by
    rw [V,exponent i ha]
    exact Int.cast_natCast _
  have low : V P (1-P.π^(p+i)*a)=0 := by
    simp [V,show P.v (1-P.π^(p+i)*a)=0 from z]
  refine assemble j i (u:=fun k => Lchar P j k (P.π^(p+i)*a))
    (v:=fun k => Lchar P j k (1-P.π^(p+i)*a)) ?_
    (VariableSplitSymbolJetTail.deep j ram i ha hu r) (fun k => family j ram i ha hu r)
    (fun k => VariableSplitFiltrationLDeep.family j ram i ha r)
  rw [double_D,VariableSplitFiltrationStep.wedge,top,low,zero_mul,sub_zero]

variable {Ω : Type*} [Field Ω] [Algebra K Ω]
  {u : VariableSplitSymbolCorrected.Inputs p K Ω}

theorem higher (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (w : Window p h (m-1) M) (eL : u.L=VariableSplitFiltrationLCharacter.L P w)
    (eD : u.D=D P j) : VariableSplitFiltrationCharacters.Higher P u (m-1) := by
  intro i _ a ha U hu r
  dsimp only
  rw [eL,eD]
  exact ⟨VariableSplitFiltrationLDeep.deep w ram i ha r,deep j ram i ha hu r⟩

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem concrete : VariableSplitPlaceLocal.AtDepth VariableSplitPlaceBase.h := by
  intro i _ a ha U hu r
  exact ⟨VariableSplitFiltrationLDeep.deep VariableSplitPlaceBase.low
    VariableSplitPlaceLocal.ram i ha r,deep VariableSplitPlaceBase.main
    VariableSplitPlaceLocal.ram i ha hu r⟩

theorem small : VariableSplitPlaceBase.h.Small VariableSplitPlaceLocal.Ω :=
  VariableSplitPlaceLocal.cutoff VariableSplitPlaceBase.h rfl rfl
    VariableSplitPlaceBase.principal concrete

#print axioms concrete
#print axioms small
#print axioms family
#print axioms deep
#print axioms higher
end
end Proofs.Beal.VariableSplitSymbolJetHigh
