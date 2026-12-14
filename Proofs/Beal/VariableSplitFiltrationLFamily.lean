module

public import Proofs.Beal.VariableSplitFiltrationLCharacter
public import Proofs.Beal.VariableSplitFiltrationLReduction
public import Proofs.Beal.VariableSplitFiltrationLScale
import Mathlib.Tactic

/-! # All lifted logarithm coordinates on a common window

The weight-two case uses the third block as well. At degree 2+2h=2p
a single p can be lost in integration, so dropping that block would
not justify a doubled-precision identity.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLFamily
open VariableSplitFiltrationTop VariableSplitSymbolJets VariableSplitSymbolJetBound
  VariableSplitSymbolVariation VariableSplitSymbolJetLift VariableSplitSymbolJetLog
  VariableSplitSymbolJetResidue VariableSplitSymbolJetProject
  VariableSplitSymbolJetPlace VariableSplitFiltrationLReduction
open VariableSplitSymbolJetSymbol (Entry)
open PowerSeries
noncomputable section
set_option maxHeartbeats 1300000

variable {p h m k N M : ℕ} [Fact p.Prime] {a b f g F : S}

theorem project (j : Window p h m N) (hk : k≤m) {r : ℤ} (e : Bound p h N r f) :
    At p r (J p h k f) := by
  have hn := j.cutoff
  have hh := j.high
  have h₀ : k/h=0 := Nat.div_eq_of_lt (by omega)
  have h₁ : (k+h)/h=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h₂ : (k+2*h)/h=2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have x := e k (by omega)
  have y := e (k+h) (by omega)
  have z := e (k+2*h) (by omega)
  rw [h₀,Nat.cast_zero,sub_zero] at x
  rw [h₁,Nat.cast_one] at y
  rw [h₂,Nat.cast_ofNat] at z
  rw [J,sq]
  exact (x.sub ((At.prime.mul y).mono (by omega))).add
    (((At.prime.mul At.prime).mul z).mono (by omega))

theorem integral (j : Window p h m N) (x : Logs p h N a f) (_lo : 2≤k) (hi : k≤m) :
    At p 0 (J p h k f) :=
  project j hi (j.log_bounds x.derivative ((x.zero j).mono (by decide))).2

theorem relative (j : Window p h m N) (hi : k≤m) (r : Relative p h N F) :
    At p 2 (J p h k F) := by
  have hn := j.cutoff
  have hh := j.high
  obtain ⟨U,d,e⟩ := r.difference
  have t := project j hi e
  rw [J_sub] at t
  have w : J p h k (relation p h * U)=(p:ℚ)^3 * coeff (k+2*h) U := by
    rw [J,relation,add_mul,map_add,map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_X_pow_mul',ite_eq_right (show k<h by omega).not_ge,coeff_X_pow_mul,
      show k+2*h = k+h+h by omega,coeff_X_pow_mul]
    ring
  have q : At p 2 (J p h k (relation p h * U)) := by
    rw [w,pow_succ,sq]
    exact (((At.prime.mul At.prime).mul At.prime).mul
      (d.plain _ (by omega))).mono (by decide)
  simpa only [sub_add_cancel] using t.add q

theorem invariant (j : Window p h m N) (hi : k≤m) (x : Logs p h N a f)
    (y : Logs p h N b g) (r : Relative p h N (b-a)) :
    At p 2 (J p h k g-J p h k f) := by
  obtain ⟨F,_,hr,c⟩ := changes j x y r
  have e := (c.error j).sub c.positive.sq
  rw [R,add_sub_cancel_right,←mul_sub] at e
  have q := project j hi e
  rw [J_two,J_sub,J_sub,mul_comm] at q
  have t : At p 2 (J p h k g-J p h k f-J p h k F) := by
    apply recover (n:=2)
    · have := j.low
      have := j.high
      have := j.ram
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using q
  simpa only [sub_add_cancel] using t.add (relative j hi hr)

theorem modp (j : Window p h m N) (x : Logs p h N a f) (lo : 2≤k) (hi : k≤m) :
    At p 1 (J p h k f-coeff k f) := by
  have hn := j.cutoff
  have hh := j.high
  have hr := j.ram
  have nz : ¬p∣k+h := by
    intro d
    have b : p∣k-1 := by rw [show k-1=k+h-p by omega];exact Nat.dvd_sub d (dvd_refl _)
    exact (Nat.le_of_dvd (by omega) b).not_gt (by omega)
  have y := VariableSplitFiltrationLScale.coefficient x (by omega) nz
  have z := (j.log_bounds x.derivative ((x.zero j).mono (by decide))).1.plain (k+2*h) (by omega)
  rw [J,sq,show coeff k f - p*coeff (k+h) f+p*p*coeff (k+2*h) f - coeff k f =
    p*p*coeff (k+2*h) f - p*coeff (k+h) f by ring]
  exact ((At.prime.mul At.prime).mul z).sub (At.prime.mul y)

variable {K : Type*} [Field K] {P : Place K p} {x : K}

open Classical in
def Lchar (P : Place K p) (j : Window p h m N) (k : ℕ) (x : K) : ZMod (p^2) :=
  if e : 2≤k ∧ k≤m then
    if t : ∃ b : Entry p h N, Models P b x
    then red (integral j t.choose.logs e.1 e.2) else 0
  else 0

theorem model (j : Window p h m N) (ram : P.π^(p-1)= -(p:K))
    {b : Entry p h N} (hb : Models P b x) (lo : 2≤k) (hi : k≤m) :
    Lchar P j k x=red (integral j b.logs lo hi) := by
  have t : ∃ b : Entry p h N, Models P b x := ⟨_,hb⟩
  rw [Lchar,dite_eq_left (show 2≤k ∧ k≤m from ⟨lo,hi⟩),dite_eq_left t,red_eq]
  exact invariant j hi b.logs t.choose.logs (hb.same j ram t.choose_spec).2

theorem character (j : Window p h m N) (ram : P.π^(p-1)= -(p:K)) (k : ℕ) :
    VariableSplitFiltrationStep.Character (Lchar P j k) := by
  intro x y hx hy
  by_cases e : 2≤k ∧ k≤m
  · obtain ⟨a,ha⟩ := VariableSplitFiltrationLCharacter.exists_model j P hx
    obtain ⟨b,hb⟩ := VariableSplitFiltrationLCharacter.exists_model j P hy
    rw [model j ram (ha.mul hb) e.1 e.2,model j ram ha e.1 e.2,model j ram hb e.1 e.2,
      ←red_add,red_eq,show (a*b).f=a.f+b.f from rfl,VariableSplitFiltrationLJet.J_add,
      sub_self]
    exact At.zero
  · simp [Lchar,e]

theorem restrict (j : Window p h m N) (w : Window p h k M) (ram : P.π^(p-1)= -(p:K))
    (hi : k≤m) :
    Lchar P j k=VariableSplitFiltrationLCharacter.L P w := by
  have lo := w.low
  have cut : M≤N := by have := j.cutoff;have := w.cutoff;omega
  funext x
  by_cases hx : x=0
  · subst x
    have empty (T : ℕ) : ¬∃ b : Entry p h T, Models P b 0 := by
      rintro ⟨b,e⟩
      simpa using e.1.ne
    simp [Lchar,VariableSplitFiltrationLCharacter.L,empty]
  · obtain ⟨b,hb⟩ := VariableSplitFiltrationLCharacter.exists_model j P hx
    rw [model j ram hb (by omega) hi,VariableSplitFiltrationLCharacter.value_trim w ram hb cut]
    rfl

#print axioms character
#print axioms modp
#print axioms restrict
end
end Proofs.Beal.VariableSplitFiltrationLFamily
