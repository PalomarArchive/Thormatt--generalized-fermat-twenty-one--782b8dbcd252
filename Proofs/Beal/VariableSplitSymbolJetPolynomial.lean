module

public import Proofs.Beal.VariableSplitSymbolJetResidue
public import Proofs.Beal.VariableSplitFiltrationJet
import Mathlib.Tactic

/-! # Integer polynomials give logarithmic jets, with a two-block test -/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetPolynomial
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetLog
open VariableSplitSymbolJetLift VariableSplitSymbolJetSymbol VariableSplitSymbolJetProject
open VariableSplitFiltrationTop VariableSplitFiltrationReduce VariableSplitFiltrationJet
open Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def series : ℤ[X] →+* S :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

def form : ℤ[X] →+* L := inc.comp series

theorem coeff_series (F : ℤ[X]) (k : ℕ) :
    PowerSeries.coeff k (series F) = (F.coeff k : ℚ) := by
  simp [series]

theorem const_series (F : ℤ[X]) : PowerSeries.constantCoeff (series F) = (F.coeff 0 : ℚ) := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_series]

theorem form_X : form X = inc PowerSeries.X := by
  simp [form,series]

variable {p h m N : ℕ} {K : Type*} [Field K] {P : Place K p}
  {F G : ℤ[X]}

theorem series_integral (F : ℤ[X]) : Bound p 0 N 0 (series F) := by
  apply Bound.of_plain
  intro k _
  rw [coeff_series]
  exact At.int _

theorem degree (j : Window p h m N) : p-1=h := by have := j.ram; omega

theorem unit_of_res (j : Window p h m N) (e : (F.coeff 0 : ZMod p) ≠ 0) :
    UnitJet p h N (series F) := by
  have : Fact p.Prime := ⟨j.prime⟩
  have n : F.coeff 0 ≠ 0 := fun z => e (by rw [z,Int.cast_zero])
  have d : ¬(p:ℤ) ∣ F.coeff 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e
  have w : (p:ℤ) ∣ F.coeff 0 ^ h - 1 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_one,
      ←degree j,ZMod.pow_card_sub_one_eq_one e,sub_self]
  refine ⟨series_integral _,?_,?_,?_⟩
  · rw [const_series]
    exact Int.cast_ne_zero.mpr n
  · intro _
    rw [const_series,padicValRat.inv,padicValRat.of_int,padicValInt.eq_zero_of_not_dvd d]
    simp
  · obtain ⟨a,ha⟩ := w
    have eq := congrArg (Int.castRingHom ℚ) ha
    simp only [map_sub,map_pow,map_one,map_mul,Int.coe_castRingHom,Int.cast_natCast] at eq
    rw [const_series,eq]
    exact At.prime.mul (At.int a)

theorem unit_of_ev (j : Window p h m N) (e : UnitAt P (ev P F)) :
    UnitJet p h N (series F) := by
  have : Fact p.Prime := ⟨j.prime⟩
  exact unit_of_res j (by rw [←res_ev P]; exact e.res)

theorem jet_blocks (j : Window p h m N) (ram : P.π^(p-1) = -(p:K))
    (e : Near P (ev P F) (2*h)) : Blocks p h (series F) := by
  have : Fact p.Prime := ⟨j.prime⟩
  intro k hk
  have z := jet_zero ram (by rw [degree j]; exact e : Near P (ev P F) (2*(p-1)))
    (by rw [degree j]; exact hk : k < p-1)
  have d : (↑(p^2 : ℕ) : ℤ) ∣ F.coeff k - p * F.coeff (k+h) := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [jet,degree j] using z
  obtain ⟨a,ha⟩ := d
  have eq := congrArg (Int.castRingHom ℚ) ha
  simp only [map_sub,map_pow,map_mul,Int.coe_castRingHom,Int.cast_natCast,Nat.cast_pow] at eq
  rw [coeff_series,coeff_series,eq,sq]
  exact (At.prime.mul At.prime).mul (At.int a)

theorem jet_relative (j : Window p h m N) (ram : P.π^(p-1) = -(p:K))
    (e : Near P (ev P F) (2*h)) : Relative p h N (series F) :=
  of_blocks j (series_integral _) (jet_blocks j ram e)

#print axioms unit_of_res
#print axioms jet_blocks
#print axioms jet_relative
end
end Proofs.Beal.VariableSplitSymbolJetPolynomial
