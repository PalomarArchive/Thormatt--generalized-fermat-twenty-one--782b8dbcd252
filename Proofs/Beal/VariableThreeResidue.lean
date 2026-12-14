module

public import Proofs.Beal.VariableThreeDisk
public import Proofs.Beal.VariableSomeResidue
import Mathlib.Tactic

/-! # One good embedding for the two coefficient-three disks

A certificate gives the two integral values modulo q² and the first
correction digit modulo q. On the infinity branch only the first moment
survives, so the two inputs to the signed resultant are both the residue
of the first lift. The folded coefficient vector detects a good root.
-/

@[expose] public section
namespace Proofs.Beal.VariableThreeResidue
open VariableCusp VariableWitt VariableThreeDisk VariableCharacter Finset
open VariableAwayDisk (power_primitive)
open VariableAwayJointUnits (Roots)
open VariableResidue (Poly same times power timesNat plus minus monomial
  numerator denominator ev_numerator ev_denominator ev ev_same ev_times
  ev_monomial ev_power ev_plus ev_const ev_timesNat map_ev ev_minus)
open VariableWittDisk (num den map_num map_den den_unit)

set_option maxRecDepth 8000
set_option maxHeartbeats 950000
noncomputable section

/-- Coefficients in ascending degree in the primitive p-th root w. -/
structure Cert where
  G : Poly
  B : Poly
  E : Poly

def Cert.liftCheck (c : Cert) (p q : ℕ) (e : Bool) : Bool :=
  same p (q^2) (times p c.G (denominator p q (branch e) (monomial 1)))
    (timesNat 3 (numerator p q (branch e) (monomial 1))) &&
  same p (q^2) (times p c.B (denominator p q (branch e) (monomial (q%p))))
    (timesNat 3 (numerator p q (branch e) (monomial (q%p)))) &&
  same p (q^2) c.B (times p (power p c.G q) (plus [1] (timesNat q c.E)))

def Cert.s (c : Cert) (q : ℕ) : Poly :=
  (VariableResidue.Cert.mk c.G c.B c.E [] []).s q

def Cert.obstruction (c : Cert) (p q : ℕ) : Poly :=
  minus q (power p (plus (times p (c.s q) c.G) c.G) q) (times p c.G (power p (c.s q) (q-1)))

def Cert.check (c : Cert) (p q : ℕ) : Bool :=
  VariableSomeResidue.nonzero p q (c.obstruction p q)

variable {L : Type*} [Field L] {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable [Finite L] [CharP L q] {w : L} {j : L →+* L} {c : Cert}

omit [Finite L] in
/-- The three polynomial identities imply the lift identities in every
quotient annihilated by q². -/
theorem Cert.lifts (hpq : q ≠ p) (odd : Odd q) (hw : IsPrimitiveRoot w p) (e : Bool)
    (check : c.liftCheck p q e)
    {A : Type*} [CommRing A] (f : W q L →+* A) (h : ((q^2:ℕ):A)=0) :
    f (gamma p q e w) = ev (f (liftRoot q w)) c.G ∧
    f (gamma p q e (w^q)) = f (gamma p q e w)^q * (1+q*ev (f (liftRoot q w)) c.E) := by
  have H := liftRoot_primitive q hw
  have hz : f (liftRoot q w)^p = 1 := by rw [←map_pow,H.pow_eq_one,map_one]
  have hs : ∑ i ∈ range p, f (liftRoot q w)^i = 0 := by
    simpa only [map_sum,map_pow,map_zero] using congrArg f (H.geom_sum_eq_zero hp.out.one_lt)
  simp only [Cert.liftCheck,Bool.and_eq_true] at check
  obtain ⟨⟨hg,hb⟩,he⟩ := check
  have g := ev_same _ _ h hs hg
  have b := ev_same _ _ h hs hb
  have eq := ev_same _ _ h hs he
  simp only [ev_times _ _ hp.out.pos hz,ev_denominator hp.out.pos hq.out.pos hz h,
    ev_timesNat,Nat.cast_ofNat,ev_numerator hp.out.pos hq.out.pos hz h,ev_monomial,pow_one] at g b
  rw [←pow_eq_pow_mod q hz,←map_pow,←liftRoot_pow] at b
  rw [ev_times _ _ hp.out.pos hz,ev_power _ _ hp.out.pos hz,ev_plus,ev_const,Nat.cast_one,
    ev_timesNat] at eq
  have eqn {v : L} (hv : IsPrimitiveRoot v p) {y : A}
      (spec : y * den q (branch e) (f (liftRoot q v)) = 3*num p q (branch e) (f (liftRoot q v))) :
      f (gamma p q e v) = y := by
    apply ((den_unit odd hv (branch e)).map f).mul_right_cancel
    rw [←map_mul,gamma_spec odd hv,map_mul,map_ofNat,map_num,map_den,spec]
  exact ⟨eqn hw g,by rw [eqn (power_primitive hpq hw) b,eqn hw g,eq]⟩

/-- Cancel q in the Witt ring before reducing to the residue field. -/
theorem Cert.residues (hpq : q ≠ p) (hp' : 2 < p) (h3 : q ≠ 3) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (e : Bool) (check : c.liftCheck p q e) :
    ρ q L (disk hpq hp' h3 odd hw hneg e).γ = ev w c.G ∧
    ρ q L (disk hpq hp' h3 odd hw hneg e).E = ev w c.E := by
  let D := disk hpq hp' h3 odd hw hneg e
  have h : ((q^2:ℕ):L)=0 := by rw [Nat.cast_pow,CharP.cast_eq_zero L q,zero_pow (by decide)]
  refine ⟨(Cert.lifts hpq odd hw e check (ρ q L) h).1,?_⟩
  let f := reduction (R:=W q L) q 2
  have hm : ((q^2:ℕ):W q L ⧸ Ideal.span {(q:W q L)^2})=0 := by
    rw [←map_natCast f,reduction_zero,Nat.cast_pow]
  have he : f D.β = f D.γ ^ q * (1+q*ev (f (liftRoot q w)) c.E) :=
    (Cert.lifts hpq odd hw e check f hm).2
  rw [D.digit,map_mul,map_pow,map_add,map_one,map_mul,map_natCast] at he
  have hu : IsUnit D.γ := WittVector.isUnit_of_coeff_zero_ne_zero D.γ D.nonzero
  have eqn := add_left_cancel (((hu.map f).pow q).mul_left_cancel he)
  rw [←map_ev,←map_natCast f,←map_mul,←map_mul,reduction_eq,←mul_sub,sq] at eqn
  have hd : (q:W q L) ∣ D.E - ev (liftRoot q w) c.E :=
    (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hq.out.ne_zero)).mp eqn
  have eq := (kernel q L _).mpr hd
  rw [map_sub,map_ev,residue_liftRoot,sub_eq_zero] at eq
  exact eq

omit [Finite L] in
theorem Cert.ev_s (c : Cert) (w : L) : ev w (c.s q) = shift q (ev w c.E) :=
  VariableResidue.Cert.ev_s (VariableResidue.Cert.mk c.G c.B c.E [] []) w

/-- Some primitive root yields a nonvanishing signed digit at infinity. -/
theorem sound (h : q ≠ p) (hp' : 2 < p) (h3 : q ≠ 3) (odd : Odd q) (base : Roots p L)
    (neg : ∀ a : Roots p L, j a.val = a.val⁻¹)
    (e : Bool) (lift : c.liftCheck p q e) (test : c.check p q) :
    ∃ a : Roots p L, (disk h hp' h3 odd a.property (neg a) e).Test infinityTarget := by
  obtain ⟨a,hr⟩ := (VariableSomeResidue.nonzero_iff base (c.obstruction p q)).mp test
  refine ⟨a,?_⟩
  let D := disk h hp' h3 odd a.property (neg a) e
  obtain ⟨hg,he⟩ := Cert.residues h hp' h3 odd a.property (neg a) e lift
  have first : D.transport infinityTarget 0 = ev a.val c.G := by
    simp [Disk.transport,infinityTarget,D,hg]
  have total : ∑ i ∈ range (q/2), D.transport infinityTarget i = ev a.val c.G := by
    rw [sum_eq_single 0]
    · exact first
    · intro i _ hi
      simp [Disk.transport,infinityTarget,hi]
    · intro hn
      exact (hn (mem_range.mpr (by have := hq.out.two_le; omega))).elim
  simp only [Cert.obstruction,ev_times _ _ hp.out.pos a.property.pow_eq_one,
    ev_power _ _ hp.out.pos a.property.pow_eq_one,ev_minus _ _ hq.out.pos (CharP.cast_eq_zero L q),
    ev_plus,Cert.ev_s] at hr
  change D.Test infinityTarget
  rw [Disk.Test,first,total,VariableCharacter.resultant]
  exact (show ρ q L D.E = ev a.val c.E from he).symm ▸ hr

#print axioms Cert.lifts
#print axioms Cert.residues
#print axioms sound
end
end Proofs.Beal.VariableThreeResidue
