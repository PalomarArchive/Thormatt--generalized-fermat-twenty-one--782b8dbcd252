module

public import Proofs.Beal.VariableSplitSymbolJetApprox
import Mathlib.Tactic

/-! # Transfer Laurent lifts to a local place

An entry models x if its unit series is a ratio of integer polynomials
whose values model the normalized part of x to depth 2h. All comparisons
are made by clearing denominators, so the integer two-block test applies.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetPlace
open VariableSplitFiltrationTop VariableSplitFiltrationReduce
open VariableSplitSymbolJetPolynomial VariableSplitSymbolJetSymbol
open VariableSplitSymbolJetBound VariableSplitSymbolJetLog
open VariableSplitSymbolJetApprox VariableSplitSymbolJetProject
open Polynomial
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

variable {p h m N d : ℕ} {K : Type*} [Field K] {P : Place K p} {x y : K}
    {F G : ℤ[X]} {a b : Entry p h N}

def Models (P : Place K p) (a : Entry p h N) (x : K) : Prop :=
  UnitAt P (x/P.π^a.v) ∧ ∃ F G : ℤ[X], UnitAt P (ev P F) ∧ UnitAt P (ev P G) ∧
    a.a * series G = series F ∧ Near P (x/P.π^a.v * ev P G - ev P F) (2*h)

theorem near_unit {x y : K} {n : ℕ} (u : UnitAt P y)
    (t : Near P (x-y) n) (pos : 0<n) : UnitAt P x := by
  have l : P.v y < P.v (x-y) := lt_of_lt_of_le
    (show P.v y < (n:WithTop ℤ) by rw [show P.v y=0 from u];exact_mod_cast pos) t
  simpa [UnitAt,show P.v y = 0 from u] using P.v.map_add_eq_of_lt_left l

theorem of_poly (j : Window p h m N) (a : Entry p h N)
    (u : UnitAt P (ev P F)) (s : a.a=series F)
    (n : Near P (x/P.π^a.v-ev P F) (2*h)) : Models P a x := by
  exact ⟨near_unit u n (by have := j.high; omega),F,1,u,by simp [UnitAt],
    by rw [map_one,mul_one,s],by rwa [map_one,mul_one]⟩

theorem approx (j : Window p h m N) (u : Approx P h d x F) :
    Models P (u.entry j) x := of_poly j _ u.val rfl u.near

namespace Models
theorem value (e : Models P a x) : P.v x = (a.v : WithTop ℤ) := by
  calc
    P.v x = P.v (x/P.π^a.v * P.π^a.v) := by rw [div_mul_cancel₀ _ (zpow_ne_zero _ P.uniform_ne)]
    _ = _ := by rw [P.v.map_mul,show P.v (x/P.π^a.v) = 0 from e.1,zero_add,
      VariableSplitFiltrationStep.value]

theorem same (j : Window p h m N) (ram : P.π^(p-1) = -(p:K))
    (e : Models P a x) (e' : Models P b x) : a.Same b := by
  have : Fact p.Prime := ⟨j.prime⟩
  have eq : b.v=a.v := WithTop.coe_injective (e'.value.symm.trans e.value)
  refine ⟨eq,?_⟩
  obtain ⟨_,F,G,_,ug,ea,ha⟩ := e
  obtain ⟨_,U,V,_,uv,eb,hb⟩ := e'
  rw [eq] at hb
  have n : Near P (ev P (U*G-F*V)) (2*h) := by
    rw [map_sub,map_mul,map_mul,
      show ev P U * ev P G - ev P F * ev P V =
        (x/P.π^a.v*ev P G-ev P F)*ev P V-(x/P.π^a.v*ev P V-ev P U)*ev P G by ring]
    exact (ha.byInt uv.int).sub (hb.byInt ug.int)
  have r := jet_relative j ram n
  have ge := unit_of_ev j ug
  have ve := unit_of_ev j uv
  have w := VariableSplitSymbolJetLift.mul r (ge.mul ve).inverse_integral
  rw [map_sub,map_mul,map_mul,←ea,←eb,mul_right_comm b.a,
    mul_assoc b.a,mul_assoc a.a,←sub_mul,mul_assoc,
    PowerSeries.mul_inv_cancel _ (ge.mul ve).ne,mul_one] at w
  exact w

variable [Fact p.Prime]

theorem mul (e : Models P a x) (e' : Models P b y) : Models P (a*b) (x*y) := by
  obtain ⟨ux,F,G,uf,ug,ea,ha⟩ := e
  obtain ⟨uy,U,V,uu,uv,eb,hb⟩ := e'
  have z : x*y/P.π^(a*b).v = x/P.π^a.v * (y/P.π^b.v) := by
    change x*y/P.π^(a.v+b.v) = _
    rw [zpow_add₀ P.uniform_ne,div_mul_div_comm]
  rw [Models,z]
  refine ⟨ux.mul uy,F*U,G*V,?_,?_,?_,?_⟩
  · rw [map_mul]; exact uf.mul uu
  · rw [map_mul]; exact ug.mul uv
  · change a.a*b.a*_ = _
    rw [map_mul,map_mul,mul_mul_mul_comm,ea,eb]
  · rw [map_mul,map_mul,
      show x/P.π^a.v*(y/P.π^b.v)*(ev P G*ev P V) - ev P F * ev P U =
        (x/P.π^a.v*ev P G-ev P F)*(y/P.π^b.v*ev P V) -
        -((y/P.π^b.v*ev P V-ev P U)*ev P F) by ring]
    exact (ha.byInt (uy.mul uv).int).sub (by rw [Near,P.v.map_neg]; exact hb.byInt uf.int)

theorem div (e : Models P a x) (e' : Models P b y) : Models P (a/b) (x/y) := by
  obtain ⟨ux,F,G,uf,ug,ea,ha⟩ := e
  obtain ⟨uy,U,V,uu,uv,eb,hb⟩ := e'
  have z : (x/y)/P.π^(a/b).v = x/P.π^a.v / (y/P.π^b.v) := by
    change (x/y)/P.π^(a.v-b.v) = _
    rw [zpow_sub₀ P.uniform_ne,div_div_div_comm]
  rw [Models,z]
  refine ⟨ux.div uy,F*V,G*U,?_,?_,?_,?_⟩
  · rw [map_mul]; exact uf.mul uv
  · rw [map_mul]; exact ug.mul uu
  · change a.a*b.a⁻¹*_ = _
    rw [map_mul,map_mul,mul_mul_mul_comm,ea,←eb,←mul_assoc b.a⁻¹,
      PowerSeries.inv_mul_cancel _ b.logs.ne,one_mul]
  · have n := uy.ne
    rw [map_mul,map_mul,
      show x/P.π^a.v/(y/P.π^b.v)*(ev P G*ev P U) - ev P F * ev P V =
        (x/P.π^a.v*ev P G-ev P F)*ev P V -
        (y/P.π^b.v*ev P V-ev P U)*(x/P.π^a.v/(y/P.π^b.v)*ev P G) by
          generalize x/P.π^a.v = X
          generalize y/P.π^b.v = Y at n ⊢
          field_simp
          ring]
    exact (ha.byInt uv.int).sub (hb.byInt ((ux.div uy).mul ug).int)

end Models

#print axioms approx
#print axioms Models.same
#print axioms Models.mul
#print axioms Models.div
end
end Proofs.Beal.VariableSplitSymbolJetPlace
