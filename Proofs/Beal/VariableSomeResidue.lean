module

public import Proofs.Beal.VariableAwayResidue
public import Proofs.Beal.VariableAwayJointUnits
import all Proofs.Beal.VariableJointRank
import all Proofs.Beal.VariableLocalRank
import Mathlib.Tactic

/-! # A single good residue embedding for a branch

At the primitive p-th roots in a splitting field of characteristic q,
the folded coefficient vector has all evaluations zero exactly when
it is constant. Thus a single unequal coefficient suffices to witness
a good embedding. The index may depend on the branch.
-/

@[expose] public section
namespace Proofs.Beal.VariableSomeResidue

open VariableCusp VariableWitt VariableAwayDisk VariableCharacter Finset
open VariableAwayJointUnits (Roots)
open VariableAwayResidue (Cert delta ev_delta)
open VariableResidue (Poly same times power plus minus sumPoly ev ev_same ev_times ev_power
  ev_plus ev_const ev_minus ev_sumPoly)
open VariableLocalRank (value)

set_option maxRecDepth 8000
set_option maxHeartbeats 950000

/-- Sum coefficients with exponents congruent to i, including for long lists. -/
def coeff (p q : ℕ) (r : Poly) (i : ℕ) : ZMod q :=
  ∑ k ∈ range r.length, if k%p = i then (((r[k]?).getD 0 : ℕ) : ZMod q) else 0

/-- Nonzero in the quotient by Φₚ. Constant folded vectors represent zero. -/
def nonzero (p q : ℕ) (r : Poly) : Bool :=
  (List.range p).any (fun i => decide (coeff p q r i ≠ coeff p q r 0))

/-- The resultant from the tangent test, with its coefficients in ascending order. -/
def obstruction (c : Cert) (p q : ℕ) (br : Branch) : Poly :=
  let b := c.term p q br 0
  let n := sumPoly (c.term p q br) (q/2)
  minus q (power p (plus (times p (c.s q) b) n) q) (times p n (power p (c.s q) (q-1)))

/-- The inverse of delta is still checked. The inverse field c.I is unused. -/
def check (c : Cert) (p q : ℕ) (br : Branch) : Bool :=
  same p q (times p (delta p q) c.D) [1] && nonzero p q (obstruction c p q br)

noncomputable section
variable {p q : ℕ} {L : Type*} [Field L]

private theorem ev_sum (w : L) (r : Poly) :
    ev w r = ∑ k ∈ range r.length, (((r[k]?).getD 0 : ℕ) : L) * w^k := by
  induction r with
  | nil => simp [ev]
  | cons a l ih =>
    rw [ev, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getElem?_cons_zero, Option.getD_some, pow_zero, mul_one,
      List.getElem?_cons_succ, pow_succ']
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

private theorem value_eq_ev [NeZero p] [Fact q.Prime] [Algebra (ZMod q) L] {w : L}
    (hw : IsPrimitiveRoot w p) (r : Poly) :
    value w (fun i : Fin p => coeff p q r i.val) = ev w r := by
  rw [ev_sum]
  simp only [value, coeff, map_sum, apply_ite (algebraMap (ZMod q) L), map_natCast, map_zero,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single (Fin.ofNat p k)]
  · rw [Fin.val_ofNat, ite_eq_left rfl, hw.eq_orderOf, pow_mod_orderOf]
  · intro i _ h
    exact ite_eq_right (fun e => h (Fin.ext (by rw [Fin.val_ofNat,e])))
  · simp

variable [hp : Fact p.Prime] [hq : Fact q.Prime] [CharP L q]

/-- A positive test is equivalent to nonvanishing at some primitive root.
The supplied primitive root ensures that all of them are in L. -/
theorem nonzero_iff (base : Roots p L) (r : Poly) :
    nonzero p q r ↔ ∃ a : Roots p L, ev a.val r ≠ 0 := by
  let _ : Algebra (ZMod q) L := (ZMod.castHom (dvd_refl q) L).toAlgebra
  let v (i : Fin p) := coeff p q r i.val
  simp only [nonzero, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,ne⟩
    by_contra! vanish
    apply ne
    have he (w : L) (hw : IsPrimitiveRoot w p) : value w v = 0 :=
      (value_eq_ev hw r).trans (vanish ⟨w,hw⟩)
    exact VariableJointRank.coordinates base.property v he ⟨i,hi⟩
  · rintro ⟨a,ha⟩
    by_contra! same
    apply ha
    rw [← value_eq_ev (q:=q) a.property]
    simp only [value, same _ (Fin.isLt _), ← Finset.mul_sum]
    have hz : ∑ i : Fin p, a.val ^ i.val = 0 := by
      simpa [Fin.sum_univ_eq_sum_range] using a.property.geom_sum_eq_zero hp.out.one_lt
    rw [hz,mul_zero]

variable {br : Branch} {c : Cert}

/-- Every old inverse certificate supplies the single-embedding check. -/
theorem of_inverse (base : Roots p L) (test : c.residueCheck p q br) : check c p q br := by
  simp only [Cert.residueCheck,Bool.and_eq_true] at test
  simp only [check,Bool.and_eq_true]
  obtain ⟨hd,hi⟩ := test
  refine ⟨hd,(nonzero_iff base _).mpr ⟨base,?_⟩⟩
  have eq := ev_same _ _ (CharP.cast_eq_zero L q) (base.property.geom_sum_eq_zero hp.out.one_lt) hi
  rw [ev_times _ _ hp.out.pos base.property.pow_eq_one,ev_const,Nat.cast_one] at eq
  exact left_ne_zero_of_mul (eq ▸ one_ne_zero)

variable [Finite L] {j : L →+* L}

/-- The lift and the nonzero resultant give a single embedding at which the
geometric test holds for every delta lifting its prescribed residue. -/
theorem sound (h : q ≠ p) (hp' : 2 < p) (odd : Odd q) (base : Roots p L)
    (neg : ∀ a : Roots p L, j a.val = a.val⁻¹)
    (lift : c.liftCheck p q br) (test : check c p q br) :
    ∃ a : Roots p L, ∀ δ : K j, (δ:L) = 2-(a.val^q+(a.val^q)⁻¹) →
      (disk h hp' odd a.property (neg a) br).Test
        (br.target (q/2) δ (π q j (origin h hp' odd a.property (neg a) br))) := by
  simp only [check, Bool.and_eq_true] at test
  obtain ⟨inv, good⟩ := test
  obtain ⟨a,hr⟩ := (nonzero_iff base _).mp good
  refine ⟨a, ?_⟩
  intro δ hδ
  let w := a.val
  have hw : IsPrimitiveRoot w p := a.property
  let D := disk h hp' odd hw (neg a) br
  let x := π q j (origin h hp' odd hw (neg a) br)
  let v := br.target (q/2) δ x
  have h₁ : D.incl δ = ev w (delta p q) := hδ.trans (ev_delta hw).symm
  have hg : ρ q L D.γ = ev w c.G := (Cert.residues h hp' odd hw (neg a) lift).1
  have he : ρ q L D.E = ev w c.E := (Cert.residues h hp' odd hw (neg a) lift).2
  have hx : D.incl x = -(ev w c.G)^2 := by
    rw [←hg]
    unfold x
    rw [←D.compat,D.origin,map_neg,map_pow]
  have char := CharP.cast_eq_zero L q
  have hd := ev_same _ _ char (hw.geom_sum_eq_zero hp.out.one_lt) inv
  rw [ev_times _ _ hp.out.pos hw.pow_eq_one,ev_const,Nat.cast_one] at hd
  have hi : ev w c.D = (ev w (delta p q))⁻¹ := eq_inv_of_mul_eq_one_right hd
  have ht (i : ℕ) : ev w (c.term p q br i) = D.transport v i := by
    rw [Disk.transport,hg]
    exact Cert.ev_term D.incl hw br δ x h₁ hx hi i
  change ev w (obstruction c p q br) ≠ 0 at hr
  simp only [obstruction,ev_times _ _ hp.out.pos hw.pow_eq_one,ev_power _ _ hp.out.pos hw.pow_eq_one,
    ev_minus _ _ hq.out.pos char,ev_plus,ev_sumPoly,ht,Cert.ev_s] at hr
  change D.Test v
  rw [Disk.Test,he,VariableCharacter.resultant]
  exact hr

#print axioms nonzero_iff
#print axioms of_inverse
#print axioms sound

end
end Proofs.Beal.VariableSomeResidue
