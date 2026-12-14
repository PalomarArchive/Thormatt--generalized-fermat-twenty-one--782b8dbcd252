module

public import Proofs.Beal.VariableSomeResidue
public import Proofs.Beal.VariableSplitWitt
import Mathlib.Tactic

/-! # Finite residue tests for rational branches

Reuse the coefficient lists of the existential residue test. The final
list, which that test leaves free, certifies an inverse for the shift
in the cyclotomic residue algebra. Thus the branch generator is detected
at every primitive root. A single nonzero resultant still suffices.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitResidue

open VariableCusp VariableWitt VariableCharacter VariableSplitWitt Finset
open VariableAwayJointUnits (Roots)
open VariableAwayResidue (Cert delta ev_delta)
open VariableSomeResidue (obstruction check nonzero_iff)
open VariableSplitSamples (Test transport)
open VariableResidue (same times ev ev_same ev_times ev_power ev_plus ev_const ev_minus
  ev_sumPoly map_ev)

set_option maxRecDepth 8000
set_option maxHeartbeats 950000

/-- In this test c.I witnesses the inverse of the shift. -/
def shiftCheck (c : Cert) (p q : ℕ) : Bool :=
  same p q (times p (c.s q) c.I) [1]

noncomputable section
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {L : Type*} [Field L] [Finite L] [CharP L q] {w : L} {br : Branch} {c : Cert}
    (h : VariableAwayFields.Range p q) (odd : Odd q)

/-- Recover the two residues directly from the unrestricted Witt ring.
This uses no automorphism acting by inversion on the root. -/
theorem residues (hw : IsPrimitiveRoot w p) (lift : c.liftCheck p q br) :
    ρ q L (disk h br odd hw).γ = ev w c.G ∧
    ρ q L (disk h br odd hw).E = ev w c.E := by
  let D := disk h br odd hw
  have hz : ((q^2:ℕ):L) = 0 := by
    rw [Nat.cast_pow,CharP.cast_eq_zero L q,zero_pow (by decide)]
  refine ⟨(Cert.lifts h.ne odd hw lift (ρ q L) hz).1, ?_⟩
  let f := reduction (R:=W q L) q 2
  have hm : ((q^2:ℕ):W q L ⧸ Ideal.span {(q:W q L)^2})=0 := by
    rw [←map_natCast f,reduction_zero,Nat.cast_pow]
  have he : f D.β = f D.γ ^ q * (1+q*ev (f (liftRoot q w)) c.E) :=
    (Cert.lifts h.ne odd hw lift f hm).2
  rw [D.digit,map_mul,map_pow,map_add,map_one,map_mul,map_natCast] at he
  have hu : IsUnit D.γ := WittVector.isUnit_of_coeff_zero_ne_zero D.γ D.nonzero
  have e := add_left_cancel (((hu.map f).pow q).mul_left_cancel he)
  rw [←map_ev,←map_natCast f,←map_mul,←map_mul,reduction_eq,←mul_sub,sq] at e
  have hd : (q:W q L) ∣ D.E - ev (liftRoot q w) c.E :=
    (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hq.out.ne_zero)).mp e
  have eq := (kernel q L _).mpr hd
  rw [map_sub,map_ev,residue_liftRoot,sub_eq_zero] at eq
  exact eq

/-- An inverse modulo Φₚ gives nonzero shift at each root. -/
theorem shift_sound (hw : IsPrimitiveRoot w p) (lift : c.liftCheck p q br)
    (hs : shiftCheck c p q) : Shift h br odd hw := by
  have H := ev_same _ _ (CharP.cast_eq_zero L q) (hw.geom_sum_eq_zero hp.out.one_lt) hs
  rw [ev_times _ _ hp.out.pos hw.pow_eq_one,ev_const,Nat.cast_one,Cert.ev_s] at H
  rw [Shift,(residues h odd hw lift).2]
  exact left_ne_zero_of_mul (H ▸ one_ne_zero)

/-- The existential obstruction transfers to the split disk. -/
theorem sound (base : Roots p L) (lift : c.liftCheck p q br) (test : check c p q br) :
    ∃ a : Roots p L, TestAt h br odd a.property := by
  simp only [check,Bool.and_eq_true] at test
  obtain ⟨inv,good⟩ := test
  obtain ⟨a,hr⟩ := (nonzero_iff base _).mp good
  refine ⟨a,?_⟩
  let w := a.val
  have hw : IsPrimitiveRoot w p := a.property
  let D := disk h br odd hw
  let x := ρ q L (origin p q br w)
  let δ := 2-(w^q+(w^q)⁻¹)
  let v := br.target (q/2) δ x
  obtain ⟨hg,he⟩ := residues h odd hw lift
  have hx : x = -(ev w c.G)^2 := by rw [←hg]; exact D.residue
  have char := CharP.cast_eq_zero L q
  have hd := ev_same _ _ char (hw.geom_sum_eq_zero hp.out.one_lt) inv
  rw [ev_times _ _ hp.out.pos hw.pow_eq_one,ev_const,Nat.cast_one] at hd
  have hi : ev w c.D = (ev w (delta p q))⁻¹ := eq_inv_of_mul_eq_one_right hd
  have ht (i : ℕ) : ev w (c.term p q br i) = transport (ρ q L D.γ) v i := by
    change _ = transport (ρ q L (disk h br odd hw).γ) v i
    rw [transport,hg]
    exact Cert.ev_term (RingHom.id L) hw br δ x (ev_delta hw).symm hx hi i
  change ev w (obstruction c p q br) ≠ 0 at hr
  simp only [obstruction,ev_times _ _ hp.out.pos hw.pow_eq_one,
    ev_power _ _ hp.out.pos hw.pow_eq_one,ev_minus _ _ hq.out.pos char,
    ev_plus,ev_sumPoly,ht,Cert.ev_s] at hr
  change Test q (ρ q L D.γ) (ρ q L (disk h br odd hw).E) v
  rw [Test,he,resultant]
  exact hr

#print axioms residues
#print axioms shift_sound
#print axioms sound

end
end Proofs.Beal.VariableSplitResidue
