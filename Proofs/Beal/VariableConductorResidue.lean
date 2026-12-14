module

public import Proofs.Beal.VariableConductorTwists
public import Proofs.Beal.VariableSplitResidue
import Mathlib.Tactic

/-! # A single finite certificate for the twists at infinity

The ordinary ramified lift G is γ at w, while B is γ at w^q. The
eliminant uses the first of these and the shift of the correction digit.
Its nonvanishing can be certified at one primitive root by a nonconstant
folded vector, or at all roots by an inverse modulo the cyclotomic polynomial.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorResidue

open VariableCharacter VariableConductorTwists VariableWitt VariableCusp
open VariableAwayJointUnits (Roots)
open VariableAwayResidue (Cert)
open VariableResidue (Poly times plus minus power same ev ev_mod ev_same ev_times
  ev_plus ev_minus ev_const ev_power)
open VariableSomeResidue (nonzero nonzero_iff)

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- Reduce coefficients after each Frobenius to bound their size. -/
def frob (p q : ℕ) (a : Poly) : Poly := (power p a q).map (· % q)

def obstruction (c : Cert) (p q : ℕ) : Poly :=
  let s := c.s q
  let S := frob p q s
  let C := frob p q c.G
  let A := minus q (times p C (plus (plus s S) [1])) c.G
  let B := minus q (times p (times p C s) (plus S [1])) (times p c.G S)
  let D := minus q (times p A (frob p q C)) (times p (frob p q A) C)
  let N := minus q (times p (frob p q B) C) (times p B (frob p q C))
  plus (plus (times p C (power p N 2)) (times p (times p A N) D))
    (times p B (power p D 2))

def check (c : Cert) (p q : ℕ) : Bool := nonzero p q (obstruction c p q)

/-- Here c.I is an inverse for the eliminant at every root. -/
def allCheck (c : Cert) (p q : ℕ) : Bool :=
  same p q (times p (obstruction c p q) c.I) [1]

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {L : Type*} [Field L] [CharP L q] {w : L} {c : Cert}

theorem ev_obstruction (hw : IsPrimitiveRoot w p) (c : Cert) :
    ev w (obstruction c p q) = eliminant q (shift q (ev w c.E)) (ev w c.G) := by
  simp only [obstruction,frob,ev_mod _ (CharP.cast_eq_zero L q),
    ev_minus _ _ hq.out.pos (CharP.cast_eq_zero L q),ev_times _ _ hp.out.pos hw.pow_eq_one,
    ev_power _ _ hp.out.pos hw.pow_eq_one,ev_plus,ev_const,Nat.cast_one,
    Cert.ev_s,eliminant,linear,constant]

theorem some_good (base : Roots p L) (test : check c p q) :
    ∃ a : Roots p L, eliminant q (shift q (ev a.val c.E)) (ev a.val c.G) ≠ 0 := by
  obtain ⟨a,ha⟩ := (nonzero_iff base (obstruction c p q)).mp test
  exact ⟨a,by rwa [ev_obstruction a.property] at ha⟩

theorem all_good (hw : IsPrimitiveRoot w p) (test : allCheck c p q) :
    eliminant q (shift q (ev w c.E)) (ev w c.G) ≠ 0 := by
  have H := ev_same _ _ (CharP.cast_eq_zero L q) (hw.geom_sum_eq_zero hp.out.one_lt) test
  rw [ev_times _ _ hp.out.pos hw.pow_eq_one,ev_const,Nat.cast_one,ev_obstruction hw] at H
  exact left_ne_zero_of_mul (H ▸ one_ne_zero)

variable [Finite L]

/-- Transfer to an ordinary ramified Witt disk when inversion is available. -/
theorem some_disk {j : L →+* L} (hpq : q ≠ p) (hp' : 2 < p) (odd : Odd q)
    (base : Roots p L) (neg : ∀ a : Roots p L, j a.val = a.val⁻¹)
    (lift : c.liftCheck p q .ramified) (test : check c p q) :
    ∃ a : Roots p L,
      let D := VariableAwayDisk.disk hpq hp' odd a.property (neg a) .ramified
      eliminant q (shift q (ρ q L D.E)) (ρ q L D.γ) ≠ 0 := by
  obtain ⟨a,ha⟩ := some_good base test
  obtain ⟨hg,he⟩ := Cert.residues hpq hp' odd a.property (neg a) lift
  refine ⟨a,?_⟩
  dsimp only
  rwa [hg,he]

/-- Transfer to unrestricted Witt disks without an inversion hypothesis. -/
theorem all_disk (h : VariableAwayFields.Range p q) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (lift : c.liftCheck p q .ramified) (test : allCheck c p q) :
    let D := VariableSplitWitt.disk h .ramified odd hw
    eliminant q (shift q (ρ q L D.E)) (ρ q L D.γ) ≠ 0 := by
  obtain ⟨hg,he⟩ := VariableSplitResidue.residues h odd hw lift
  dsimp only
  rw [hg,he]
  exact all_good hw test

#print axioms ev_obstruction
#print axioms some_good
#print axioms all_good
#print axioms some_disk
#print axioms all_disk

end
end Proofs.Beal.VariableConductorResidue
