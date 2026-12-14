module

public import Proofs.Beal.VariableAwayDisk
public import Proofs.Beal.VariableResidue
import Mathlib.Tactic

/-! # Tangent certificates for distinct odd primes in either order

Reduce the Teichmüller monomial exponent to `q % p` and its inverse
exponent to `p - q % p`. In the digit and resultant identities the
Frobenius power itself remains `q`.
-/

@[expose] public section
namespace Proofs.Beal.VariableAwayResidue
open VariableCusp VariableWitt VariableAwayDisk VariableCharacter Finset
open VariableWittDisk (num den gamma den_unit gamma_spec map_num map_den)
open VariableResidue (Poly same times power timesNat plus minus monomial numerator denominator
  sumPoly ev ev_same ev_times ev_denominator ev_numerator ev_monomial ev_power ev_plus ev_const
  ev_timesNat map_ev ev_minus ev_sumPoly)

set_option maxRecDepth 8000
set_option maxHeartbeats 950000

noncomputable section

/-- The five coefficient lists use the same order as `VariableResidue.Cert`. -/
structure Cert where
  G : Poly
  B : Poly
  E : Poly
  D : Poly
  I : Poly

def Cert.liftCheck (c : Cert) (p q : ℕ) (br : Branch) : Bool :=
  same p (q^2) (times p c.G (denominator p q br (monomial 1))) (numerator p q br (monomial 1)) &&
  same p (q^2) (times p c.B (denominator p q br (monomial (q%p)))) (numerator p q br (monomial (q%p))) &&
  same p (q^2) c.B (times p (power p c.G q) (plus [1] (timesNat q c.E)))

def delta (p q : ℕ) := minus q [2] (plus (monomial (q%p)) (monomial (p-q%p)))

/-- Translate certificate data from the original range. -/
def ofOriginal (c : VariableResidue.Cert) : Cert := ⟨c.G,c.B,c.E,c.D,c.I⟩

def Cert.s (c : Cert) (q : ℕ) :=
  (VariableResidue.Cert.mk c.G c.B c.E c.D c.I).s q

def Cert.term (c : Cert) (p q : ℕ) (br : Branch) (i : ℕ) : Poly :=
  times p (power p c.G (2*i+1)) (match br with
    | .axis => times p (power p (plus (delta p q) (power p c.G 2)) (q/2-i-1))
        (power p c.D (q/2-1))
    | _ => if i=0 then [1] else [])

def Cert.residueCheck (c : Cert) (p q : ℕ) (br : Branch) : Bool :=
  let b := c.term p q br 0
  let n := sumPoly (c.term p q br) (q/2)
  let r := minus q (power p (plus (times p (c.s q) b) n) q) (times p n (power p (c.s q) (q-1)))
  same p q (times p (delta p q) c.D) [1] && same p q (times p r c.I) [1]

/-- Original lift checks need no changes to their witnesses when `q < p`. -/
theorem liftCheck_ofOriginal {p q : ℕ} (h : q < p) (c : VariableResidue.Cert) (br : Branch) :
    (ofOriginal c).liftCheck p q br = c.liftCheck p q br := by
  simp only [Cert.liftCheck,Nat.mod_eq_of_lt h]
  rfl

theorem residueCheck_ofOriginal {p q : ℕ} (h : q < p) (c : VariableResidue.Cert) (br : Branch) :
    (ofOriginal c).residueCheck p q br = c.residueCheck p q br := by
  have hδ : delta p q = VariableResidue.delta p q := by
    rw [delta, Nat.mod_eq_of_lt h]
    rfl
  have ht : (ofOriginal c).term p q br = c.term p q br := by
    funext i
    cases br
    · rw [Cert.term,hδ]
      rfl
    · rfl
    · rfl
  unfold Cert.residueCheck
  rw [ht,hδ]
  rfl

variable {L : Type*} [Field L] {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable [Finite L] [CharP L q] {w : L} {j : L →+* L} {br : Branch} {c : Cert}

omit [Finite L] in
/-- A valid lift check identifies the two branch ordinates and the first
correction term after mapping to any quotient killed by q². -/
theorem Cert.lifts (hpq : q ≠ p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (check : c.liftCheck p q br) {A : Type*} [CommRing A]
    (f : W q L →+* A) (h : ((q^2:ℕ):A)=0) :
    f (gamma p q br w) = ev (f (liftRoot q w)) c.G ∧
    f (gamma p q br (w^q)) = f (gamma p q br w)^q *
      (1+q*ev (f (liftRoot q w)) c.E) := by
  have H := liftRoot_primitive q hw
  have hz : f (liftRoot q w)^p = 1 := by rw [←map_pow,H.pow_eq_one,map_one]
  have hs : ∑ i ∈ range p, f (liftRoot q w)^i = 0 := by
    simpa only [map_sum,map_pow,map_zero] using congrArg f (H.geom_sum_eq_zero hp.out.one_lt)
  simp only [Cert.liftCheck,Bool.and_eq_true] at check
  obtain ⟨⟨hg,hb⟩,he⟩ := check
  have g := ev_same _ _ h hs hg
  have b := ev_same _ _ h hs hb
  have e := ev_same _ _ h hs he
  rw [ev_times _ _ hp.out.pos hz,ev_denominator hp.out.pos hq.out.pos hz h,
    ev_numerator hp.out.pos hq.out.pos hz h,ev_monomial,pow_one] at g
  rw [ev_times _ _ hp.out.pos hz,ev_denominator hp.out.pos hq.out.pos hz h,
    ev_numerator hp.out.pos hq.out.pos hz h,ev_monomial,←pow_eq_pow_mod q hz,←map_pow,←liftRoot_pow] at b
  rw [ev_times _ _ hp.out.pos hz,ev_power _ _ hp.out.pos hz,ev_plus,ev_const,Nat.cast_one,
    ev_timesNat] at e
  have eqn {v : L} (hv : IsPrimitiveRoot v p) {y : A}
      (spec : y * den q br (f (liftRoot q v)) = num p q br (f (liftRoot q v))) :
      f (gamma p q br v) = y := by
    apply ((den_unit odd hv br).map f).mul_right_cancel
    rw [←map_mul,gamma_spec odd hv,map_num,map_den,spec]
  exact ⟨eqn hw g,by rw [eqn (power_primitive hpq hw) b,eqn hw g,e]⟩

/-- Cancellation in the unramified ring recovers the digit itself. -/
theorem Cert.residues (hpq : q ≠ p) (hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (check : c.liftCheck p q br) :
    ρ q L (disk hpq hp' odd hw hneg br).γ = ev w c.G ∧
    ρ q L (disk hpq hp' odd hw hneg br).E = ev w c.E := by
  let D := disk hpq hp' odd hw hneg br
  have h : ((q^2:ℕ):L)=0 := by rw [Nat.cast_pow, CharP.cast_eq_zero L q, zero_pow (by decide)]
  refine ⟨(Cert.lifts hpq odd hw check (ρ q L) h).1, ?_⟩
  let f := reduction (R:=W q L) q 2
  have hm : ((q^2:ℕ):W q L ⧸ Ideal.span {(q:W q L)^2})=0 := by
    rw [←map_natCast f,reduction_zero,Nat.cast_pow]
  have he : f D.β = f D.γ ^ q * (1+q*ev (f (liftRoot q w)) c.E) :=
    (Cert.lifts hpq odd hw check f hm).2
  rw [D.digit,map_mul,map_pow,map_add,map_one,map_mul,map_natCast] at he
  have hu : IsUnit D.γ := WittVector.isUnit_of_coeff_zero_ne_zero D.γ D.nonzero
  have e := add_left_cancel (((hu.map f).pow q).mul_left_cancel he)
  rw [←map_ev,←map_natCast f,←map_mul,←map_mul,reduction_eq,←mul_sub,sq] at e
  have hd : (q:W q L) ∣ D.E - ev (liftRoot q w) c.E :=
    (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hq.out.ne_zero)).mp e
  have eq := (kernel q L _).mpr hd
  rw [map_sub,map_ev,residue_liftRoot,sub_eq_zero] at eq
  exact eq

omit [Finite L] in
theorem ev_delta (hw : IsPrimitiveRoot w p) :
    ev w (delta p q) = 2-(w^q+(w^q)⁻¹) := by
  have e : w^(p-q%p) = (w^q)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [pow_eq_pow_mod q hw.pow_eq_one,←pow_add,
      Nat.sub_add_cancel (Nat.mod_lt q hp.out.pos).le,hw.pow_eq_one]
  rw [delta,ev_minus _ _ hq.out.pos (CharP.cast_eq_zero L q),ev_const,Nat.cast_ofNat,
    ev_plus,ev_monomial,ev_monomial,e,←pow_eq_pow_mod q hw.pow_eq_one]

omit [Finite L] in
theorem Cert.ev_s (c : Cert) (w : L) : ev w (c.s q) = shift q (ev w c.E) :=
  VariableResidue.Cert.ev_s (VariableResidue.Cert.mk c.G c.B c.E c.D c.I) w

omit hq [Finite L] [CharP L q] in
theorem Cert.ev_term {F : Type*} [Field F] (incl : F →+* L)
    (hw : IsPrimitiveRoot w p) (br : Branch) (δ x : F) (hδ : incl δ = ev w (delta p q))
    (hx : incl x = -(ev w c.G)^2) (hd : ev w c.D = (ev w (delta p q))⁻¹) (i : ℕ) :
    ev w (c.term p q br i) =
      (ev w c.G)^(2*i+1)*incl (br.target (q/2) δ x i) := by
  unfold Cert.term
  rw [ev_times _ _ hp.out.pos hw.pow_eq_one,ev_power _ _ hp.out.pos hw.pow_eq_one]
  cases br
  · simp only [Branch.target,axisTarget,ev_times _ _ hp.out.pos hw.pow_eq_one,
      ev_power _ _ hp.out.pos hw.pow_eq_one,ev_plus,hd,inv_pow,map_mul,map_inv₀,map_pow,map_sub,
      hδ,hx,sub_neg_eq_add,div_eq_mul_inv]
  · by_cases hi : i=0 <;> simp [Branch.target,infinityTarget,hi,ev]
  · by_cases hi : i=0 <;> simp [Branch.target,infinityTarget,hi,ev]

/-- The lift and residue certificates imply the geometric disk test. -/
theorem Cert.sound (hpq : q ≠ p) (hp' : 2 < p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch) (δ : K j) (hδ : (δ:L)=2-(w^q+(w^q)⁻¹))
    (check : c.liftCheck p q br) (test : c.residueCheck p q br) :
    (disk hpq hp' odd hw hneg br).Test (br.target (q/2) δ (π q j (origin hpq hp' odd hw hneg br))) := by
  let D := disk hpq hp' odd hw hneg br
  let x := π q j (origin hpq hp' odd hw hneg br)
  let v := br.target (q/2) δ x
  have h₁ : D.incl δ = ev w (delta p q) := hδ.trans (ev_delta hw).symm
  have hg : ρ q L D.γ = ev w c.G := (Cert.residues hpq hp' odd hw hneg check).1
  have he : ρ q L D.E = ev w c.E := (Cert.residues hpq hp' odd hw hneg check).2
  have hx : D.incl x = -(ev w c.G)^2 := by
    rw [←hg]
    unfold x
    rw [←D.compat,D.origin,map_neg,map_pow]
  have h := CharP.cast_eq_zero L q
  have hs := hw.geom_sum_eq_zero hp.out.one_lt
  simp only [Cert.residueCheck,Bool.and_eq_true] at test
  have hd := ev_same _ _ h hs test.1
  have hr := ev_same _ _ h hs test.2
  rw [ev_times _ _ hp.out.pos hw.pow_eq_one,ev_const,Nat.cast_one] at hd
  have hi : ev w c.D = (ev w (delta p q))⁻¹ := eq_inv_of_mul_eq_one_right hd
  have ht (i : ℕ) : ev w (c.term p q br i) = D.transport v i := by
    rw [Disk.transport,hg]
    exact Cert.ev_term D.incl hw br δ x h₁ hx hi i
  simp only [ev_times _ _ hp.out.pos hw.pow_eq_one,ev_power _ _ hp.out.pos hw.pow_eq_one,
    ev_minus _ _ hq.out.pos h,ev_const,Nat.cast_one,ev_plus,ev_sumPoly,ht,Cert.ev_s] at hr
  change D.Test v
  rw [Disk.Test,he,VariableCharacter.resultant]
  exact left_ne_zero_of_mul (hr ▸ one_ne_zero)

#print axioms liftCheck_ofOriginal
#print axioms residueCheck_ofOriginal
#print axioms ev_delta
#print axioms Cert.lifts
#print axioms Cert.sound

end
end Proofs.Beal.VariableAwayResidue
