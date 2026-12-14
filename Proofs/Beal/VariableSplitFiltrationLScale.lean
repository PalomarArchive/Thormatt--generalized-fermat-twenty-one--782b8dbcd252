module

public import Proofs.Beal.VariableSplitFiltrationLJet
import Mathlib.Tactic

/-! # Scaling an integral logarithmic jet

Replacing X by kX multiplies the degree-l projection by k^l
modulo p². Only k^(p−1)=1 modulo p is needed for this identity.
The coefficients at the three selected indices are p-integral
because these indices are prime to p.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationLScale
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetLog
  VariableSplitSymbolJetResidue VariableSplitSymbolJetPolynomial PowerSeries
noncomputable section
set_option maxHeartbeats 1100000

variable {p h l N : ℕ} [Fact p.Prime] {a f : S}

theorem D_scale (k : ℚ) (a : S) :
    D (rescale k a)=rescale k (D a) := by
  ext i
  rw [coeff_D,coeff_rescale,coeff_rescale,coeff_D,mul_assoc]

theorem base_scale (k : ℚ) (f : S) :
    constantCoeff (rescale k f)=constantCoeff f := by
  rw [←coeff_zero_eq_constantCoeff_apply,←coeff_zero_eq_constantCoeff_apply,coeff_rescale,
    pow_zero,one_mul]

omit [Fact p.Prime] in
theorem scale_logs (k : ℚ) (e : Logs p h N a f)
    (u : UnitJet p h N (rescale k a)) : Logs p h N (rescale k a) (rescale k f) := by
  refine ⟨u,?_,?_⟩
  · rw [D_scale,D_scale,←map_mul,e.deriv]
  · rw [base_scale,base_scale]
    exact e.base

theorem coefficient (e : Logs p h N a f) {i : ℕ} (hi : i≤N) (d : ¬ p∣i) :
    At p 0 (coeff i f) := by
  apply recover d
  rw [←coeff_D]
  exact e.derivative.plain i hi

theorem projection (j : Window p h l N) (e : Logs p h N a f) (k : ℤ) (hk : (k:ZMod p)≠0) :
    At p 2 (J p h l (rescale (k:ℚ) f) - (k:ℚ)^l*J p h l f) := by
  have n := j.cutoff
  have d₁ := coefficient e (i:=l+h) (by omega) j.units.2.1
  have d₂ := coefficient e (i:=l+2*h) (by omega) j.units.2.2
  have t : (p:ℤ) ∣ k^h-1 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_one,
      ←degree j,ZMod.pow_card_sub_one_eq_one hk,sub_self]
  have m : At p 1 ((k:ℚ)^h-1) := by
    obtain ⟨z,hz⟩ := t
    have eq := congrArg (Int.castRingHom ℚ) hz
    simp only [map_sub,map_pow,map_one,map_mul,Int.coe_castRingHom,Int.cast_natCast] at eq
    rw [eq]
    exact At.prime.mul (At.int z)
  have int (i : ℕ) : At p 0 ((k:ℚ)^i) := by simpa using (At.int (p:=p) (k^i))
  have k₂ : At p 0 ((k:ℚ)^(2*h)-1) :=
    (int _).sub (by simpa using (At.nat (p:=p) 1))
  rw [J,J,coeff_rescale,coeff_rescale,coeff_rescale,pow_add,pow_add,sq]
  convert (int l).mul ((((At.prime.mul At.prime).mul k₂).mul d₂).sub
    ((At.prime.mul m).mul d₁)) using 1
  all_goals ring

theorem project_scale (j : Window p h l N) (e : Logs p h N a f) (k : ℤ)
    (hk : (k:ZMod p)≠0) (u : UnitJet p h N (rescale (k:ℚ) a)) :
    VariableSplitFiltrationLJet.value j (scale_logs _ e u) =
      (k:ZMod (p^2))^l * VariableSplitFiltrationLJet.value j e := by
  have d : At p 0 ((k:ℚ)^l) := by simpa using (At.int (p:=p) (k^l))
  have w : red d=(k:ZMod (p^2))^l := by
    apply Eq.trans _ (show red (At.int (p:=p) (k^l))=(k:ZMod (p^2))^l by rw [red_int,Int.cast_pow])
    apply (red_eq _ _).mpr
    rw [Int.cast_pow,sub_self]
    exact At.zero
  rw [VariableSplitFiltrationLJet.value,VariableSplitFiltrationLJet.value,←w,←red_mul,red_eq]
  exact projection j e k hk

#print axioms project_scale
end
end Proofs.Beal.VariableSplitFiltrationLScale
