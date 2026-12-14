module

public import Proofs.Beal.VariableConductorSeeds
public import Proofs.Beal.VariableConductorTable
import Mathlib.Tactic

/-! # The seven exceptional relations for conductor 253

Only the first five principal relations in the imaginary field have
a cofactor at least as large as their target. Split each cofactor into
two coprime pieces. At 131 one of these is 23², so use the norm 23
ideal directly, independently of the induction bound.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorShort
open NumberField VariableConductorQuadratic VariableConductorRelation
open VariableConductorNormForm VariableConductorMinkowski
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {F : Type*} [Field F] [NumberField F]

private theorem split_power {P : Ideal (𝓞 F)} (hP : P.IsMaximal) {a b : ℕ}
    (co : Nat.Coprime a b) (hd : P.absNorm ∣ a*b) :
    P.absNorm ∣ a ∨ P.absNorm ∣ b := by
  obtain ⟨p,f,_,_,hp,eq⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [eq] at hd ⊢
  by_cases h : p ∣ a
  · have hb := hp.coprime_iff_not_dvd.mpr
      (fun e => hp.not_dvd_one (co ▸ Nat.dvd_gcd h e))
    exact Or.inl ((hb.pow_left f).dvd_of_dvd_mul_right hd)
  exact Or.inr (((hp.coprime_iff_not_dvd.mpr h).pow_left f).dvd_of_dvd_mul_left hd)

variable (m : Model F false)

include m in
theorem at23 : Witness F 23 := by
  let c : Coeffs := (⟨0,1,0,1,1⟩,⟨0,0,0,0,0⟩)
  apply VariableConductorSeeds.seed23 m
  have eq : element m c = m.w+m.w^3+m.w^4 := by
    simp [element,c,Five.eval]
  rw [←eq,element_norm]
  change VariableConductorNormForm.norm false c = _
  unfold c
  decide +kernel

include m in
theorem at32 : Witness F 32 := by
  let c : Coeffs := (⟨1,0,0,0,0⟩,⟨1,0,0,0,0⟩)
  apply VariableConductorSeeds.seed32 m
  have eq : element m c = m.v+1 := by
    simp [element,c,Five.eval,add_comm]
  rw [←eq,element_norm]
  change VariableConductorNormForm.norm false c = _
  unfold c
  decide +kernel

include m in
private theorem checked {n : ℕ} (c : Coeffs) (hn : VariableConductorNormForm.norm false c = n) :
    Witness F n := by
  obtain ⟨x,hx⟩ := m.exists_norm c
  exact principal (hx.trans hn)

include m in
private theorem pair {n a b : ℕ} (ha : 0<a ∧ a<n) (hb : 0<b ∧ b<n)
    (co : Nat.Coprime a b) (c : Coeffs)
    (hn : VariableConductorNormForm.norm false c = n*(a*b)) : Step F n := by
  let _ := m.galois
  apply step (Nat.mul_pos ha.1 hb.1) (checked m c hn)
  intro prev P hP hd
  rcases split_power hP co hd with h|h
  · exact prev P hP ((Nat.le_of_dvd ha.1 h).trans_lt ha.2)
  · exact prev P hP ((Nat.le_of_dvd hb.1 h).trans_lt hb.2)

include m in
theorem good : ∀ n ∈ ([23,32,131,197,307,353,463] : List ℕ), Step F n := by
  let _ := m.galois
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed (by decide) (at23 m)
  · exact seed (by decide) (at32 m)
  · refine step (m:=32*23^2) (by decide)
      (checked m (⟨0,-2,0,0,0⟩,⟨0,0,0,2,1⟩) (by decide +kernel)) ?_
    intro prev P hP hd
    rcases split_power hP (a:=32) (b:=23^2) (by decide) hd with h|h
    · exact prev P hP ((Nat.le_of_dvd (by decide) h).trans_lt (by decide))
    obtain ⟨k,hk,eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 23)).mp h
    have pos : 0<k := Nat.pos_of_ne_zero (by
      rintro rfl
      exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp eq))
    have div : 23 ∣ P.absNorm := eq.symm ▸ dvd_pow_self _ pos.ne'
    exact small (by decide) hP div (at23 m) dvd_rfl (by decide)
      (Nat.le_of_dvd (eq.symm ▸ by positivity) div)
  · exact pair m (a:=23) (b:=131) (by decide) (by decide) (by decide)
      (⟨0,0,0,1,0⟩,⟨1,0,0,0,0⟩) (by decide +kernel)
  · exact pair m (a:=32) (b:=131) (by decide) (by decide) (by decide)
      (⟨0,0,1,-1,1⟩,⟨0,0,-1,-1,1⟩) (by decide +kernel)
  · exact pair m (a:=32) (b:=23) (by decide) (by decide) (by decide)
      (⟨0,-2,0,0,0⟩,⟨1,0,0,0,0⟩) (by decide +kernel)
  · exact pair m (a:=23) (b:=307) (by decide) (by decide) (by decide)
      (⟨1,-1,-1,0,0⟩,⟨0,0,0,1,0⟩) (by decide +kernel)

#print axioms good
end
end Proofs.Beal.VariableConductorShort
