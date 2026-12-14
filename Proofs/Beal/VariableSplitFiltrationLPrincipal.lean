module

public import Proofs.Beal.VariableSplitFiltrationLCoeff
public import Proofs.Beal.VariableSplitFiltrationFirst
import Mathlib.Tactic

/-! # Matching Laurent characters to residue polynomials

For a Laurent entry, normalize its unit by the leading residue c.
The degree-one logarithmic coefficient is the torsion coordinate.
Every higher weight through m reads the corresponding coefficient
of the same formal logarithm on the first block.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLPrincipal
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationReduce
  VariableSplitFiltrationLift VariableSplitFiltrationCoordinates
  VariableSplitFiltrationLog VariableSplitFiltrationLReduction
  VariableSplitFiltrationLCoeff VariableSplitFiltrationLFamily
  VariableSplitSymbolJetPlace VariableSplitSymbolJetPolynomial
  VariableSplitSymbolJetBound
open VariableSplitSymbolJetSymbol (Entry)
open VariableSplitSymbolTorsionLift (red)
noncomputable section
set_option maxHeartbeats 1400000

variable {p h m N k : ℕ} [Fact p.Prime] {K : Type*} [Field K]
  {P : Place K p} {x : K} {U : (ZMod p)[X]} {b : Entry p h N}

theorem fits (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (e : Models P b x) (r : reduce P (x/P.π^b.v)=image p U) :
    Fits p m b.a U := by
  have mn : m≤N := by have := j.cutoff;omega
  have ht : m<p-1 := by rw [degree j];exact j.high
  obtain ⟨hx,F,G,_,hg,eq,near⟩ := e
  let V := G.map (Int.castRingHom (ZMod p))
  have nz : V.coeff 0≠0 := by
    change (G.map _).coeff 0≠0
    rw [coeff_map]
    change (G.coeff 0:ZMod p)≠0
    rw [←res_ev P]
    exact hg.res
  have d := reduce_eq ram (near.lower (show p-1≤2*h by rw [degree j];omega))
  rw [reduce_mul ram hx.int hg.int,r,reduce_ev ram,convert_eq,convert_eq,←map_mul] at d
  apply Fits.cancel (b:=series G) _ (Fits.poly m G) b.logs.integral (series_integral _) mn nz
  rw [eq]
  apply (Fits.poly (p:=p) m F).transfer
  intro i hi
  exact VariableSplitFiltrationTorsion.agree (hi.trans_lt ht) d.symm

theorem model_first (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (e : Models P b x) (lo : 2≤k) (hi : k≤m) :
    red (Lchar P j k x) = res (low j b.logs hi) := by
  rw [model j ram e lo hi]
  exact (res_eq _ _).mpr (modp j b.logs lo hi)

theorem R_models (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (e : Models P b x) :
    VariableSplitFiltrationFirst.R P x =
      res (low (k:=1) j b.logs (by have := j.low;omega)) := by
  obtain ⟨U,u,r⟩ := VariableSplitFiltrationUnit.represent ram e.1
  have h1 : 1≤m := by have := j.low;omega
  have large : 3<p := by have := j.low;have := j.high;have := j.ram;omega
  have f := fits j ram e r
  have t := VariableSplitFiltrationFirst.R_val b.v e.1
  rw [mul_div_cancel₀ _ (zpow_ne_zero _ P.uniform_ne)] at t
  rw [t,VariableSplitFiltrationTorsion.normalized large e.1 r u,
    low_eq j b.logs f e.1.res u (by decide : 0<1) h1]

theorem family (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (hx : UnitAt P x) (r : reduce P x = image p U) (u : U.coeff 0=1)
    (lo : 2≤k) (hi : k≤m) :
    red (Lchar P j k x)=(logarithm U).coeff k := by
  obtain ⟨d,e⟩ := VariableSplitFiltrationLCharacter.exists_model j P hx.ne
  have z : d.v=0 := by
    have t := e.value
    rw [show P.v x=0 from hx] at t
    exact WithTop.coe_injective t.symm
  have f := fits (U:=C 1*U) j ram e (by simpa [z] using r)
  rw [model_first j ram e lo hi,low_eq j d.logs f one_ne_zero u (by omega : 0<k) hi]

theorem principal (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (hx : UnitAt P x) (r : reduce P x=image p U) (u : U.coeff 0=1) :
    red (VariableSplitFiltrationLCharacter.L P j x)=(logarithm U).coeff m := by
  rw [←restrict j j ram le_rfl]
  exact family j ram hx r u (by have := j.low;omega) le_rfl

#print axioms R_models
#print axioms model_first
#print axioms principal
end
end Proofs.Beal.VariableSplitFiltrationLPrincipal
