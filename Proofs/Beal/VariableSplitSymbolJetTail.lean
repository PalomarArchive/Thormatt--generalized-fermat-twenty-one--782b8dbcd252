module

public import Proofs.Beal.VariableSplitSymbolJetDeep
public import Proofs.Beal.VariableSplitSymbolJetRaw
public import Proofs.Beal.VariableSplitFiltrationLDeep
import Mathlib.Tactic

/-! # Deep evaluation on Laurent models of local elements

A single polynomial approximation to the unit gives a compatible
pair presenting the symbol and the two logarithms. Only the normalized
residue of that same unit enters the resulting deep formula.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetTail
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationReduce
  VariableSplitFiltrationLift VariableSplitFiltrationCoordinates
  VariableSplitFiltrationLog VariableSplitFiltrationCancel
  VariableSplitFiltrationLCoeff VariableSplitFiltrationLReduction
  VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetLog
  VariableSplitSymbolJetSymbol VariableSplitSymbolJetPlace VariableSplitSymbolJetPolynomial
  VariableSplitSymbolJetResidue VariableSplitSymbolJetDeep
open VariableSplitSymbolTorsionLift (up)
open VariableSplitFiltrationLDeep (series_U)
noncomputable section
set_option maxHeartbeats 1400000

variable {p h m N i k : ℕ} [Fact p.Prime] {K : Type*} [Field K]
  {P : Place K p} {a : K} {F : ℤ[X]} {U Y : (ZMod p)[X]} {c : ZMod p}
  {u : Entry p h N}

theorem log_fits (j : Window p h m N) (e : Fits p m u.a (C c*U))
    (nz : c≠0) (hu : U.coeff 0=1) : Fits p m u.f (logarithm U) := by
  intro k hk
  rw [digit_res (low j u.logs hk)]
  by_cases z : k=0
  · subst k
    rw [log_zero hu,VariableSplitFiltrationLReduction.res_zero]
    exact u.logs.zero j
  exact low_eq j u.logs e nz hu (by omega) hk

theorem shifted (_j : Window p h m N) (g : Fits p m (series F) (C c*U)) (i : ℕ) :
    Fits p m (series (X^i*F)) (C c*X^i*U) := by
  have d : Fits p m (series (X^i)) (X^i) := by
    simpa using (Fits.poly (p:=p) m (X^i))
  rw [map_mul,show C c*X^i*U = X^i*(C c*U) by ring]
  exact d.mul g (series_integral (N:=m) _) (series_integral _) le_rfl

theorem formal (j : Window p h m N) (i : ℕ)
    (s : Logs p h N (series F) u.f)
    (v : Entry p h N) (l : u.v=(p+i:ℕ)) (r : v.v=0)
    (g : v.f=log h (series (VariableSplitFiltrationLDeep.U p i F)))
    (fp : Fits p m u.f (logarithm U))
    (yp : Fits p m (series (X^i*F)) Y) :
    2*eval j u v = up (base (logarithm U) Y m) := by
  have t := residue j s (series_integral _) fp yp
  obtain ⟨b,e⟩ := t
  have d : At p 0 2 := by simpa using At.nat (p:=p) 2
  have bd : red d=2 := by simpa using red_nat (p:=p) 2
  rw [←e,up_res,←bd,VariableSplitSymbolJetResidue.eval,←red_mul,red_eq]
  have a := primitive j s (VariableSplitFiltrationLDeep.error j i F)
  have y : 2*(PowerSeries.X^(p+i)*series F) - u.f*(PowerSeries.X^(p+i)*series F) =
      PowerSeries.X^p*(2*series (X^i*F)-u.f*series (X^i*F)) := by
    rw [map_mul,map_pow,show series X=PowerSeries.X by simp [series],pow_add]
    ring
  rw [y,shift j] at a
  rw [symbol,l,r,g]
  exact a

theorem deep (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (i : ℕ) (ha : UnitAt P a) (hu : U.coeff 0=1)
    (r : reduce P a=image p (C (P.r a)*U)) :
    2*VariableSplitSymbolJetRaw.D P j (P.π^(p+i)*a) =
      up (base (logarithm U) (C (P.r a)*X^i*U) m) := by
  obtain ⟨F,e⟩ := approximate P (2*h) ha.int
  let G := VariableSplitFiltrationLDeep.U p i F
  have z : UnitAt P (1-P.π^(p+i)*a) :=
    ((P.power _).byInt ha.int).shift (by have := j.ram;omega)
  have f := VariableSplitFiltrationLDeep.near i e
  have qa := (VariableSplitFiltrationLCharacter.poly j 0 ha e).1
  have qb := (VariableSplitFiltrationLCharacter.poly j 0 z f).1
  let u : Entry p h N := ⟨(p+i:ℕ),series F,log h (series F),(unit_of_ev j qa).logs j⟩
  let v : Entry p h N := ⟨0,series G,log h (series G),VariableSplitFiltrationLDeep.logs j i F⟩
  have d : P.π^(p+i)*a/P.π^u.v=a := by
    change _/P.π^((p+i:ℕ):ℤ)=a
    rw [zpow_natCast,mul_div_cancel_left₀ _ (pow_ne_zero _ P.uniform_ne)]
  have sa : Models P u (P.π^(p+i)*a) := by
    apply of_poly j _ qa rfl
    rwa [d]
  have sb : Models P v (1-P.π^(p+i)*a) := by
    apply of_poly j _ qb rfl
    simpa [v] using f
  have sum : u.val+v.val=1 := by
    change inc PowerSeries.X^((p+i:ℕ):ℤ)*inc (series F)+
      inc PowerSeries.X^(0:ℤ)*inc (series (VariableSplitFiltrationLDeep.U p i F))=1
    rw [zpow_natCast,zpow_zero,one_mul,series_U,map_sub,map_one,map_mul,map_pow,
      add_sub_cancel]
  have fit := VariableSplitFiltrationLPrincipal.fits j ram sa (by rw [d];exact r :
    reduce P (P.π^(p+i)*a/P.π^u.v)=image p (C (P.r a)*U))
  rw [VariableSplitSymbolJetRaw.value P j ram sa sb sum]
  exact formal j i (F:=F) (u:=u) u.logs v rfl rfl rfl
    (log_fits j fit ha.res hu) (shifted j fit i)

#print axioms deep
end
end Proofs.Beal.VariableSplitSymbolJetTail
