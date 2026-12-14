module

public import Proofs.Beal.VariableSplitFiltrationLCharacter
public import Proofs.Beal.VariableSplitFiltrationLScale
import Mathlib.Tactic

/-! # The lifted logarithm under a tame automorphism

The action on the uniformizer is needed only to precision 2h.
An even projection is fixed by inversion of the uniformizer,
and so kills the torsion generator if it is sent to its inverse.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLParity
open Polynomial VariableSplitFiltrationTop VariableSplitFiltrationPower
  VariableSplitFiltrationReduce VariableSplitSymbolJetBound VariableSplitSymbolJetPlace
  VariableSplitSymbolJetPolynomial VariableSplitFiltrationLScale
  VariableSplitFiltrationLCharacter
noncomputable section
set_option maxHeartbeats 1250000

variable {p h l N : ℕ} {K : Type*} [Field K] {P : Place K p} {x : K}

theorem scaled (F : ℤ[X]) (k : ℤ) :
    series (F.comp (C k*X))=PowerSeries.rescale (k:ℚ) (series F) := by
  have c (w : ℤ) : series (C w)=PowerSeries.C (w:ℚ) := by
    rw [show (C w : ℤ[X])=w by simp, map_intCast,map_intCast]
  have t : series X=PowerSeries.X := by simp [series]
  induction F using Polynomial.induction_on with
  | C a => rw [C_comp,show (C a : ℤ[X])=a by simp,map_intCast,map_intCast]
  | add A B hA hB => rw [add_comp,map_add,map_add,map_add,hA,hB]
  | monomial n a ih =>
    let A : ℤ[X] := C a*X^n
    rw [pow_succ,←mul_assoc,mul_comp,X_comp,map_mul,ih,map_mul series A X,
      map_mul (PowerSeries.rescale (k:ℚ)) _ (series X),map_mul series (C k) X,
      c k,t,PowerSeries.rescale_X]

theorem unit_auto (σ : K ≃+* K) (sv : ∀ x, 0≤P.v x → 0≤P.v (σ x))
    (hx : UnitAt P x) : UnitAt P (σ x) := by
  have e := sv _ hx.inv.int
  rw [map_inv₀] at e
  have q := P.v.ne_top_iff.mpr (show σ x≠0 from by simpa using hx.ne)
  obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp q
  have r := sv _ hx.int
  rw [P.v.map_inv,←hz] at e
  rw [UnitAt,←hz]
  rw [←hz] at r
  norm_cast at e r ⊢
  omega

theorem transported {n : ℕ} (σ : K ≃+* K) (k : ℤ)
    (sπ : Near P (σ P.π - k*P.π) n) (sv : ∀ x, 0≤P.v x → 0≤P.v (σ x))
    (F : ℤ[X]) : Near P (σ (ev P F)-ev P (F.comp (C k*X))) n := by
  induction F using Polynomial.induction_on with
  | C a => simp [Near]
  | add A B hA hB =>
    rw [add_comp,map_add,map_add,map_add,add_sub_add_comm]
    exact add hA hB
  | monomial m a ih =>
    let A : ℤ[X] := C a*X^m
    rw [pow_succ,←mul_assoc,mul_comp,X_comp,map_mul (ev P) A X,map_mul σ _ (ev P X),
      map_mul (ev P) _ (C k*X),map_mul (ev P) (C k) X,ev_X,ev_C P k]
    rw [show σ (ev P A)*σ P.π-ev P (A.comp (C k*X))*(k*P.π) =
      (σ (ev P A)-ev P (A.comp (C k*X)))*(k*P.π) + (σ P.π-k*P.π)*σ (ev P A) by ring]
    exact add (ih.byInt (times (int_ok P k) (by rw [P.uniform];simp)))
      (sπ.byInt (sv _ (ev_ok P A)))

theorem transported_approx {n : ℕ} (pos : 0<n) (σ : K ≃+* K) (k : ℤ)
    (sπ : Near P (σ P.π - k*P.π) n) (sv : ∀ x, 0≤P.v x → 0≤P.v (σ x))
    {F : ℤ[X]} (e : Near P (x-ev P F) n) :
    Near P (σ x-ev P (F.comp (C k*X))) n := by
  have s : Near P (σ P.π) 1 := by
    have i : Near P (k*P.π) 1 := by rw [mul_comm];simpa using (P.power 1).byInt (int_ok P k)
    simpa using add (sπ.lower pos) i
  have t : Near P (σ (x-ev P F)) n := by
    obtain ⟨a,ha,e⟩ := factor e
    obtain ⟨b,hb,d⟩ := factor s
    rw [pow_one] at d
    rw [e,map_mul,map_pow,d,mul_pow,mul_assoc]
    exact (P.power n).byInt (times (residue_pow hb n).1 (sv _ ha))
  rw [map_sub] at t
  simpa using add t (transported σ k sπ sv F)

variable [Fact p.Prime]

theorem scale (j : Window p h l N) (ram : P.π^(p-1)= -(p:K))
    (hx : UnitAt P x) (σ : K ≃+* K) (k : ℤ) (hk : (k:ZMod p)≠0)
    (sπ : Near P (σ P.π - k*P.π) (2*h)) (sv : ∀ x, 0≤P.v x → 0≤P.v (σ x)) :
    L P j (σ x)=(k:ZMod (p^2))^l*L P j x := by
  obtain ⟨F,hF⟩ := approximate P (2*h) hx.int
  have d := transported_approx (by have := j.high;omega) σ k sπ sv hF
  have xlog := (unit_of_ev j (poly j 0 hx hF).1).logs j
  have t := unit_of_ev j (poly j 0 (unit_auto σ sv hx) d).1
  rw [scaled] at t
  rw [unit_formula j ram hx hF xlog,←project_scale j xlog k hk t]
  have z := scale_logs _ xlog t
  have eq := scaled F k
  rw [←eq] at z
  exact unit_formula j ram (unit_auto σ sv hx) d z

theorem kill (j : Window p (p-1) l N) (ram : P.π^(p-1)= -(p:K))
    (even : Even l) {ζ : K} (hz : UnitAt P ζ) (σ : K ≃+* K)
    (sπ : σ P.π= -P.π) (sz : σ ζ=ζ⁻¹) (sv : ∀ x, 0≤P.v x → 0≤P.v (σ x)) :
    L P j ζ=0 := by
  have t := scale j ram hz σ (-1) (by simp) (by simp [sπ,Near]) sv
  rw [sz,VariableSplitFiltrationStep.Character.inv (character j ram) hz.ne,Int.cast_neg,
    Int.cast_one,even.neg_one_pow,one_mul] at t
  have hp := j.high
  have hp' := j.low
  have q : IsUnit (2:ZMod (p^2)) := by
    have t := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) (d:=2)
      (Fact.out : p.Prime) (by decide)).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa only [Nat.cast_ofNat] using t
  apply q.mul_right_inj.mp
  rw [two_mul,mul_zero,←neg_eq_iff_add_eq_zero]
  exact t

#print axioms scale
#print axioms kill
end
end Proofs.Beal.VariableSplitFiltrationLParity
