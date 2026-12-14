module

public import Proofs.Beal.VariableSplitFiltrationLPrincipal
import Mathlib.Tactic

/-! # The lifted logarithm on deep arguments

For x=π^(p+i)a the logarithm of 1−x is −x through weight one.
After projection the minus sign cancels the minus sign in π^h=−p.
The estimate applies to every weight from 2 to m on a common window.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLDeep
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationReduce
  VariableSplitFiltrationLift VariableSplitFiltrationCoordinates
  VariableSplitFiltrationLReduction VariableSplitSymbolJets
  VariableSplitSymbolJetBound VariableSplitSymbolJetLog VariableSplitSymbolJetPolynomial
  VariableSplitSymbolVariation VariableSplitSymbolJetResidue
open VariableSplitSymbolTorsionLift (up up_red)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {p h m N k i : ℕ} {K : Type*} [Field K] {P : Place K p}
  {a : K} {F : ℤ[X]}

def U (p i : ℕ) (F : ℤ[X]) : ℤ[X] := 1-X^(p+i)*F

theorem near (i : ℕ) (e : Near P (a-ev P F) (2*h)) :
    Near P (1-P.π^(p+i)*a-ev P (U p i F)) (2*h) := by
  rw [U,map_sub,map_one,map_mul,map_pow,ev_X,
    show 1-P.π^(p+i)*a-(1-P.π^(p+i)*ev P F)=-(a-ev P F)*P.π^(p+i) by ring]
  exact (VariableSplitFiltrationPower.neg e).byInt (P.power _).int

theorem series_U (p i : ℕ) (F : ℤ[X]) :
    series (U p i F)=1-PowerSeries.X^(p+i)*series F := by
  rw [U,map_sub,map_one,map_mul,map_pow,show series X=PowerSeries.X by simp [series]]

theorem constant (j : Window p h m N) (i : ℕ) (F : ℤ[X]) :
    (U p i F).coeff 0=1 := by
  have := j.ram
  simp [U,show 0≠p+i by omega]

theorem logs (j : Window p h m N) (i : ℕ) (F : ℤ[X]) :
    Logs p h N (series (U p i F)) (log h (series (U p i F))) := by
  have : Fact p.Prime := ⟨j.prime⟩
  exact (unit_of_res j (by simp [constant j])).logs j

theorem positive (j : Window p h m N) (i : ℕ) (F : ℤ[X]) :
    Bound p h N 1 (PowerSeries.X^(p+i)*series F) := by
  intro n _
  rw [PowerSeries.coeff_X_pow_mul']
  split
  · rename_i t
    have := j.high
    have := j.ram
    have e := Nat.div_pos (show h≤n by omega) (show 0<h by omega)
    rw [coeff_series]
    exact (At.int _).mono (by omega)
  · exact At.zero

variable [Fact p.Prime]

theorem error (j : Window p h m N) (i : ℕ) (F : ℤ[X]) :
    Bound p h N 2 (log h (series (U p i F)) + PowerSeries.X^(p+i)*series F) := by
  let A := PowerSeries.X^(p+i)*series F
  let g := log h (series (U p i F))
  have t : PowerSeries.constantCoeff A = 0 := by
    have := j.ram
    simp [A,zero_pow (show p+i ≠ 0 by omega)]
  have u : PowerSeries.constantCoeff (series (U p i F)) = 1 := by
    rw [const_series,constant j,Int.cast_one]
  have v : PowerSeries.constantCoeff g=0 := by
    rw [show g=log h (series (U p i F)) from rfl,log,map_add,PowerSeries.constantCoeff_C,u,
      ←PowerSeries.coeff_zero_eq_constantCoeff_apply (VariableSplitSymbolJetBound.integral _),
      VariableSplitSymbolJetBound.integral,PowerSeries.coeff_mk]
    simp
  have d := logs j i F
  have z : D 0=0 := by simp [D]
  have c : Change p h N 0 g (-A) := by
    refine ⟨by rw [z];intro n _;rw [map_zero];exact At.zero,d.derivative,
      by rw [map_zero];exact At.zero,?_,(positive j i F).neg,?_⟩
    · rw [R,PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [v,t,At.zero]
    · have w : (1-A)*D g=D (1-A) := by
        have s := d.deriv
        rw [series_U] at s
        change _ * D (log h (1-A)) = _ at s
        unfold g
        rw [series_U]
        exact s
      rw [z,sub_zero,←sub_eq_add_neg,w,D_sub,show D 1=0 by simp [D],
        show D (-A)= -D A by rw [D,map_neg,mul_neg,D],zero_sub]
  have r := (c.error j).sub c.positive.sq
  rw [R,add_sub_cancel_right,sub_zero,mul_neg,sub_neg_eq_add,←mul_add] at r
  intro n hn
  have e := r n hn
  rw [PowerSeries.coeff_ofNat_mul,mul_comm] at e
  apply recover (n:=2)
  · have := j.ram
    have := j.low
    have := j.high
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa [A,g] using e

#print axioms logs
#print axioms error

theorem projected (j : Window p h m N) (i : ℕ) (F : ℤ[X])
    (lo : 2≤k) (hi : k≤m) :
    red (VariableSplitFiltrationLFamily.integral j (logs j i F) lo hi) =
      up (((X^i*F).coeff (k-1):ℤ):ZMod p) := by
  have hp := j.ram
  have hm := j.high
  let A := PowerSeries.X^(p+i)*series F
  let g := log h (series (U p i F))
  let c := (X^i*F).coeff (k-1)
  have z : PowerSeries.coeff k A=0 := by
    rw [show A=PowerSeries.X^(p+i)*series F from rfl,PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega)]
  have t : PowerSeries.coeff (k+h) A=(c:ℚ) := by
    have e : A=PowerSeries.X^p*series (X^i*F) := by
      rw [map_mul,map_pow,show series X=PowerSeries.X by simp [series],←mul_assoc,←pow_add]
    rw [e,show k+h=k-1+p by omega,PowerSeries.coeff_X_pow_mul,coeff_series]
  have w : At p 0 (PowerSeries.coeff (k+2*h) A) := by
    rw [show A=PowerSeries.X^(p+i)*series F from rfl,PowerSeries.coeff_X_pow_mul']
    split
    · rw [coeff_series];exact At.int _
    · exact At.zero
  have e := VariableSplitFiltrationLFamily.project j hi (error j i F)
  change At p 2 (J p h k (g+A)) at e
  rw [VariableSplitFiltrationLJet.J_add] at e
  have a := e.sub ((At.prime.mul At.prime).mul w)
  have r : At p 2 (J p h k g-p*c) := by
    rw [show J p h k A=0 - p*c + p*p*PowerSeries.coeff (k+2*h) A by rw [J,z,t,sq]] at a
    convert a using 1
    ring
  have u : up (c:ZMod p)=red ((At.nat p).mul (At.int c)) := by
    rw [←VariableSplitFiltrationLReduction.res_int,up_res]
  rw [u,red_eq]
  exact r

theorem family (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (i : ℕ) (ha : UnitAt P a) {V : (ZMod p)[X]} {c : ZMod p}
    (r : reduce P a=image p (C c*V)) (lo : 2≤k) (hi : k≤m) :
    VariableSplitFiltrationLFamily.Lchar P j k (1-P.π^(p+i)*a)=
      up ((C c*X^i*V).coeff (k-1)) := by
  have hp := j.ram
  have hm := j.high
  obtain ⟨F,e⟩ := approximate P (2*h) ha.int
  have z : UnitAt P (1-P.π^(p+i)*a) := ((P.power _).byInt ha.int).shift (by omega)
  have t := near i e
  let b : VariableSplitSymbolJetSymbol.Entry p h N :=
    ⟨0,series (U p i F),log h (series (U p i F)),logs j i F⟩
  have hb : VariableSplitSymbolJetPlace.Models P b (1-P.π^(p+i)*a) := by
    apply VariableSplitSymbolJetPlace.of_poly j _ (VariableSplitFiltrationLCharacter.poly j 0 z t).1 rfl
    simpa [b] using t
  rw [VariableSplitFiltrationLFamily.model j ram hb lo hi]
  refine (projected j i F lo hi).trans ?_
  apply congrArg up
  have v := reduce_eq ram (e.lower (show p-1≤2*h by omega))
  have y : image p ((X^i*F).map (Int.castRingHom (ZMod p)))=image p (C c*X^i*V) := by
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_mul,
      ←convert_eq,←v,r,←map_mul,show X^i*(C c*V)=C c*X^i*V by ring]
  have m₀ := VariableSplitFiltrationTorsion.agree (show k-1<p-1 by omega) y
  rw [coeff_map] at m₀
  exact m₀

theorem deep (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    (i : ℕ) (ha : UnitAt P a) {V : (ZMod p)[X]} {c : ZMod p}
    (r : reduce P a=image p (C c*V)) :
    VariableSplitFiltrationLCharacter.L P j (1-P.π^(p+i)*a)=
      up ((C c*X^i*V).coeff (m-1)) := by
  rw [←VariableSplitFiltrationLFamily.restrict j j ram le_rfl]
  exact family j ram i ha r (by have := j.low;omega) le_rfl

#print axioms projected
#print axioms family
#print axioms deep
end
end Proofs.Beal.VariableSplitFiltrationLDeep
