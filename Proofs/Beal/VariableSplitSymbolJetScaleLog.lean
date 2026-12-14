module

public import Proofs.Beal.VariableSplitSymbolJetScale
public import Proofs.Beal.VariableSplitFiltrationLFamily
public import Proofs.Beal.VariableSplitFiltrationLParity
import Mathlib.Tactic

/-! # Tame transport of local jets

Use a polynomial for a unit and its exact complement for the second
unit. Both after transport and before, the formal series sum to one.
All logarithm weights, including two, use a common three-block bound.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetScaleLog
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetLog
  VariableSplitSymbolJetPlace VariableSplitSymbolJetPolynomial VariableSplitFiltrationTop
  VariableSplitFiltrationReduce VariableSplitFiltrationLCharacter VariableSplitFiltrationLFamily
  VariableSplitFiltrationLScale VariableSplitFiltrationLParity VariableSplitSymbolJetScale
open VariableSplitSymbolJetSymbol (Entry inc)
open Polynomial
noncomputable section
set_option maxHeartbeats 1350000

variable {p h m N : ℕ} {K : Type*} [Field K] {P : Place K p} {x : K}

theorem models (j : Window p h m N) (hx : UnitAt P x) (σ : K ≃+* K) (k : ℤ)
    (sπ : Near P (σ P.π - k*P.π) (2*h)) (sv : ∀ x, 0≤P.v x → 0≤P.v (σ x))
    {F : ℤ[X]} (hF : Near P (x-ev P F) (2*h)) :
    ∃ a b : Entry p h N, Models P a x ∧ Models P b (σ x) ∧ a.v=0 ∧ b.v=0 ∧
      a.a=series F ∧ b.a=PowerSeries.rescale (k:ℚ) a.a ∧ b.f=PowerSeries.rescale (k:ℚ) a.f := by
  have d := transported_approx (by have := j.high;omega) σ k sπ sv hF
  have z := (poly j 0 hx hF).1
  have l := (unit_of_ev j z).logs j
  have u := (poly j 0 (unit_auto σ sv hx) d).1
  have t := unit_of_ev j u
  rw [scaled] at t
  let a : Entry p h N := ⟨0,series F,log h (series F),l⟩
  let b : Entry p h N := ⟨0,PowerSeries.rescale (k:ℚ) a.a,
    PowerSeries.rescale (k:ℚ) a.f,scale_logs _ l t⟩
  refine ⟨a,b,of_poly j a z rfl ?_,of_poly j b u (scaled _ _).symm ?_,rfl,rfl,rfl,rfl,rfl⟩
  · simpa [a] using hF
  · simpa [b] using d

variable [Fact p.Prime]

open VariableSplitSymbolJetResidue in
theorem logarithm (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (hx : UnitAt P x) (σ : K ≃+* K) (k : ℤ) (w : (k:ZMod (p^2))^h=1)
    (sπ : Near P (σ P.π - k*P.π) (2*h)) (sv : ∀ x, 0≤P.v x → 0≤P.v (σ x))
    {i : ℕ} (lo : 2 ≤ i) (hi : i≤m) :
    Lchar P j i (σ x)=(k:ZMod (p^2))^i*Lchar P j i x := by
  obtain ⟨F,hF⟩ := approximate P (2*h) hx.int
  obtain ⟨a,b,u,v,_,_,_,_,s⟩ := models j hx σ k sπ sv hF
  have d : At p 0 ((k:ℚ)^i) := by simpa using (At.int (p:=p) (k^i))
  have e : red d=(k:ZMod (p^2))^i := by
    apply Eq.trans _ (show red (At.int (p:=p) (k^i))=(k:ZMod (p^2))^i by rw [red_int,Int.cast_pow])
    apply (red_eq _ _).mpr
    rw [Int.cast_pow,sub_self]
    exact At.zero
  rw [model j ram u lo hi,model j ram v lo hi,←e,←red_mul,red_eq,s]
  have hN := j.cutoff
  have r := (j.log_bounds a.logs.derivative ((a.logs.zero j).mono (by decide))).1
  exact VariableSplitSymbolJetScale.project (r.plain _ (by omega)) (r.plain _ (by omega)) k w

theorem raw (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (hx : UnitAt P x) (hy : UnitAt P (1-x)) (σ : K ≃+* K) (k : ℤ)
    (w : (k:ZMod (p^2))^h=1)
    (sπ : Near P (σ P.π - k*P.π) (2*h)) (sv : ∀ x, 0≤P.v x → 0≤P.v (σ x)) :
    VariableSplitSymbolJetRaw.D P j (σ x)=(k:ZMod (p^2))^m*VariableSplitSymbolJetRaw.D P j x := by
  obtain ⟨F,hF⟩ := approximate P (2*h) hx.int
  have hG : Near P (1-x-ev P (1-F)) (2*h) := by
    rw [map_sub,map_one,show 1-x-(1-ev P F) = -(x-ev P F) by ring,Near,P.v.map_neg]
    exact hF
  obtain ⟨a,b,u,v,za,zb,fa,fb,s⟩ := models j hx σ k sπ sv hF
  obtain ⟨c,d,r,t,zc,zd,fc,fd,l⟩ := models j hy σ k sπ sv hG
  rw [map_sub,map_one] at t
  have e : a.a+c.a=1 := by rw [fa,fc,map_sub,map_one,add_sub_cancel]
  have ac : a.val+c.val=1 := by
    rw [Entry.val,Entry.val,za,zc,zpow_zero,one_mul,one_mul,←map_add,e,map_one]
  have bd : b.val+d.val=1 := by
    rw [Entry.val,Entry.val,zb,zd,zpow_zero,one_mul,one_mul,←map_add,fb,fd,←map_add,e,map_one,map_one]
  rw [VariableSplitSymbolJetRaw.value P j ram u r ac,VariableSplitSymbolJetRaw.value P j ram v t bd]
  exact eval_scale j a c b d k w (zb.trans za.symm) (zd.trans zc.symm) s l

#print axioms logarithm
#print axioms raw
end
end Proofs.Beal.VariableSplitSymbolJetScaleLog
