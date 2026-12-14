module

public import Proofs.Beal.VariableWittDisk
import Mathlib.Tactic

/-! # A cyclotomic certificate for the three tangent tests

Polynomial coefficients run from low to high degree. For the digit test
we evaluate first modulo q² at the Teichmüller root, then cancel q and
reduce in the residue field. For the tangent test the certificate gives
an inverse for the resultant. Both checks work at every primitive root.
-/

@[expose] public section
namespace Proofs.Beal.VariableResidue
open VariableCusp VariableWitt VariableWittDisk VariableCharacter Finset

set_option maxRecDepth 8000
set_option maxHeartbeats 950000

abbrev Poly := List ℕ

def ev {A : Type*} [CommRing A] (z : A) : Poly → A
  | [] => 0
  | a::l => (a:A) + z * ev z l

def plus : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | a::l, b::r => (a+b)::plus l r

def timesNat (n : ℕ) (a : Poly) : Poly := a.map (n*·)

def rotate (p : ℕ) (a : Poly) := plus (0 :: a.take (p-1)) (a.drop (p-1))

def times (p : ℕ) : Poly → Poly → Poly
  | [], _ => []
  | a::l, b => plus (timesNat a b) (rotate p (times p l b))

def power (p : ℕ) (a : Poly) : ℕ → Poly
  | 0 => [1]
  | n+1 => times p a (power p a n)

def minus (m : ℕ) (a b : Poly) := plus a (timesNat (m-1) b)

/-- Subtract the constant coefficient times 1 + X + ... + X^(p-1). -/
def normal (p m : ℕ) (a : Poly) :=
  (plus a (List.replicate p ((m-1)*(a.headD 0)))).map (·%m)

def same (p m : ℕ) (a b : Poly) : Bool := normal p m a == normal p m b

section
variable {A B : Type*} [CommRing A] [CommRing B] (z : A) (a b : Poly) (n : ℕ)

theorem map_ev (f : A →+* B) : f (ev z a) = ev (f z) a := by
  induction a with
  | nil => simp [ev]
  | cons _ _ ih => simp only [ev,map_add,map_mul,map_natCast,ih]

theorem ev_const : ev z [n] = n := by simp [ev]

theorem ev_plus : ev z (plus a b) = ev z a + ev z b := by
  induction a generalizing b with
  | nil => simp [ev,plus]
  | cons _ _ ih =>
    cases b with
    | nil => simp [ev,plus]
    | cons => rw [plus,ev,ev,ev,ih,Nat.cast_add]; ring

theorem ev_timesNat : ev z (timesNat n a) = n * ev z a := by
  unfold timesNat
  induction a with
  | nil => simp [ev]
  | cons _ _ ih => rw [List.map_cons,ev,ev,ih,Nat.cast_mul]; ring

theorem ev_split : ev z a = ev z (a.take n) + z^n*ev z (a.drop n) := by
  induction n generalizing a with
  | zero => simp [ev]
  | succ n ih =>
    cases a with
    | nil => simp [ev]
    | cons x l => rw [List.take_succ_cons,List.drop_succ_cons,ev,ev,ih l,pow_succ]; ring

theorem ev_replicate (p : ℕ) :
    ev z (List.replicate p n) = (n:A) * ∑ i ∈ range p, z^i := by
  induction p with
  | zero => simp [ev]
  | succ p ih =>
    rw [List.replicate_succ,ev,ih,Finset.sum_range_succ',pow_zero]
    simp only [pow_succ,←Finset.sum_mul]
    ring

variable {z} {p m : ℕ}

theorem ev_rotate (hp : 0<p) (hz : z^p=1) : ev z (rotate p a) = z*ev z a := by
  rw [rotate,ev_plus,ev,Nat.cast_zero,zero_add,ev_split z a (p-1),mul_add,
    ←mul_assoc,←pow_succ',Nat.sub_add_cancel hp,hz,one_mul]

theorem ev_times (hp : 0<p) (hz : z^p=1) : ev z (times p a b) = ev z a * ev z b := by
  induction a with
  | nil => simp [times,ev]
  | cons _ _ ih => rw [times,ev_plus,ev_timesNat,ev_rotate _ hp hz,ih,ev]; ring

theorem ev_power (hp : 0<p) (hz : z^p=1) : ev z (power p a n) = ev z a ^ n := by
  induction n with
  | zero => simp [power,ev]
  | succ _ ih => rw [power,ev_times _ _ hp hz,ih,pow_succ']

theorem ev_minus (hm : 0<m) (h : (m:A)=0) : ev z (minus m a b) = ev z a - ev z b := by
  rw [minus,ev_plus,ev_timesNat,Nat.cast_sub hm,h,Nat.cast_one]
  ring

theorem ev_mod (h : (m:A)=0) : ev z (a.map (·%m)) = ev z a := by
  induction a with
  | nil => rfl
  | cons x l ih =>
    have e := congrArg (Nat.cast (R:=A)) (Nat.mod_add_div x m)
    rw [Nat.cast_add,Nat.cast_mul,h,zero_mul,add_zero] at e
    rw [List.map_cons,ev,ev,ih,e]

theorem ev_normal (h : (m:A)=0) (hz : ∑ i ∈ range p, z^i=0) :
    ev z (normal p m a) = ev z a := by
  rw [normal,ev_mod _ h,ev_plus,ev_replicate,hz,mul_zero,add_zero]

theorem ev_same (h : (m:A)=0) (hz : ∑ i ∈ range p, z^i=0) (e : same p m a b) :
    ev z a = ev z b := by
  rw [←ev_normal a h hz, ←ev_normal b h hz, beq_iff_eq.mp e]

end

noncomputable section

def monomial (n : ℕ) : Poly := List.replicate n 0 ++ [1]

def numerator (p q : ℕ) (br : Branch) (x : Poly) : Poly :=
  times p (match br with
    | .axis => power p (minus (q^2) [] (power p (minus (q^2) [1] x) 2)) ((q-1)/2+1)
    | .unramified => [p^(VariableRealUnit.scale p q)]
    | .ramified => [2^(q-1)*p^(q-1)]) (plus [1] x)

def denominator (p q : ℕ) (br : Branch) (x : Poly) : Poly :=
  times p (match br with
    | .axis => timesNat 2 (power p x ((q-1)/2+1))
    | .unramified => [2]
    | .ramified => [1]) (minus (q^2) [1] x)

structure Cert where
  G : Poly
  B : Poly
  E : Poly
  D : Poly
  I : Poly

def Cert.liftCheck (c : Cert) (p q : ℕ) (br : Branch) : Bool :=
  same p (q^2) (times p c.G (denominator p q br (monomial 1))) (numerator p q br (monomial 1)) &&
  same p (q^2) (times p c.B (denominator p q br (monomial q))) (numerator p q br (monomial q)) &&
  same p (q^2) c.B (times p (power p c.G q) (plus [1] (timesNat q c.E)))

def delta (p q : ℕ) := minus q [2] (plus (monomial q) (monomial (p-q)))

def sumPoly (f : ℕ → Poly) : ℕ → Poly
  | 0 => []
  | n+1 => plus (sumPoly f n) (f n)

def Cert.s (c : Cert) (q : ℕ) :=
  minus q c.E (sumPoly (fun i => [(((2*i+1 : ℕ) : ZMod q)⁻¹).val]) (q/2))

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

section
variable {A : Type*} [CommRing A] {z : A} {p q : ℕ}

theorem ev_monomial (z : A) (n : ℕ) : ev z (monomial n) = z^n := by
  unfold monomial
  induction n with
  | zero => simp [ev]
  | succ n ih => rw [List.replicate_succ,List.cons_append,ev,Nat.cast_zero,zero_add,ih,pow_succ']

theorem ev_sumPoly (z : A) (f : ℕ → Poly) (n : ℕ) :
    ev z (sumPoly f n) = ∑ i ∈ range n, ev z (f i) := by
  induction n with
  | zero => simp [sumPoly,ev]
  | succ _ ih => rw [sumPoly,ev_plus,ih,Finset.sum_range_succ]

theorem ev_numerator (hp : 0<p) (hq : 0<q) (hz : z^p=1) (h : ((q^2:ℕ):A)=0)
    (br : Branch) (x : Poly) : ev z (numerator p q br x) = num p q br (ev z x) := by
  cases br <;>
    simp only [numerator,num,ev_times _ _ hp hz,ev_power _ _ hp hz,ev_minus _ _ (pow_pos hq 2) h,
      ev_plus,ev_const,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  simp [ev]

theorem ev_denominator (hp : 0<p) (hq : 0<q) (hz : z^p=1) (h : ((q^2:ℕ):A)=0)
    (br : Branch) (x : Poly) : ev z (denominator p q br x) = den q br (ev z x) := by
  cases br <;>
    simp only [denominator,den,ev_times _ _ hp hz,ev_power _ _ hp hz,
      ev_minus _ _ (pow_pos hq 2) h,ev_timesNat,ev_const,Nat.cast_ofNat,Nat.cast_one]

end

variable {L : Type*} [Field L] {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable [Finite L] [CharP L q] {w : L} {j : L →+* L} {br : Branch} {c : Cert}

omit [Finite L] in
/-- A valid lift check identifies the two branch ordinates and the first
correction term after mapping to any quotient killed by q². -/
theorem Cert.lifts (hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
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
    ev_numerator hp.out.pos hq.out.pos hz h,ev_monomial,←map_pow,←liftRoot_pow] at b
  rw [ev_times _ _ hp.out.pos hz,ev_power _ _ hp.out.pos hz,ev_plus,ev_const,Nat.cast_one,
    ev_timesNat] at e
  have eqn {v : L} (hv : IsPrimitiveRoot v p) {y : A}
      (spec : y * den q br (f (liftRoot q v)) = num p q br (f (liftRoot q v))) :
      f (gamma p q br v) = y := by
    apply ((den_unit odd hv br).map f).mul_right_cancel
    rw [←map_mul,gamma_spec odd hv,map_num,map_den,spec]
  exact ⟨eqn hw g,by rw [eqn (power_primitive hpq hw) b,eqn hw g,e]⟩

/-- Cancellation in the unramified ring recovers the digit itself. -/
theorem Cert.residues (hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (check : c.liftCheck p q br) :
    ρ q L (disk hpq odd hw hneg br).γ = ev w c.G ∧
    ρ q L (disk hpq odd hw hneg br).E = ev w c.E := by
  let D := disk hpq odd hw hneg br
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

omit hp [Finite L] in
theorem ev_delta (hpq : q<p) (hw : IsPrimitiveRoot w p) :
    ev w (delta p q) = 2-(w^q+(w^q)⁻¹) := by
  have e : w^(p-q) = (w^q)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_add,Nat.sub_add_cancel hpq.le,hw.pow_eq_one]
  rw [delta,ev_minus _ _ hq.out.pos (CharP.cast_eq_zero L q),ev_const,Nat.cast_ofNat,
    ev_plus,ev_monomial,ev_monomial,e]

omit [Finite L] in
theorem Cert.ev_s (c : Cert) (w : L) : ev w (c.s q) = shift q (ev w c.E) := by
  rw [Cert.s,ev_minus _ _ hq.out.pos (CharP.cast_eq_zero L q),ev_sumPoly,shift]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  let f : ZMod q →+* L := ZMod.castHom dvd_rfl L
  rw [ev_const,←map_natCast f,ZMod.natCast_zmod_val,map_inv₀,map_natCast]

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
theorem Cert.sound (hpq : q<p) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (hneg : j w=w⁻¹) (br : Branch) (δ : K j) (hδ : (δ:L)=2-(w^q+(w^q)⁻¹))
    (check : c.liftCheck p q br) (test : c.residueCheck p q br) :
    (disk hpq odd hw hneg br).Test (br.target (q/2) δ (π q j (origin hpq odd hw hneg br))) := by
  let D := disk hpq odd hw hneg br
  let x := π q j (origin hpq odd hw hneg br)
  let v := br.target (q/2) δ x
  have h₁ : D.incl δ = ev w (delta p q) := hδ.trans (ev_delta hpq hw).symm
  have hg : ρ q L D.γ = ev w c.G := (Cert.residues hpq odd hw hneg check).1
  have he : ρ q L D.E = ev w c.E := (Cert.residues hpq odd hw hneg check).2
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

#print axioms Cert.sound

def data17 : Branch → Cert
  | .axis =>
    ⟨[7,14,0,10,31,7,7,7,7,7,7,7,7,32,4,14],
     [0,0,0,7,3,0,25,7,0,0,42,24,0,46,42,0],
     [2,0,0,0,1,3,5,6,6,6,6,5,3,1,0,0],
     [3,0,3,5,3,5,6,5,6,6,5,6,5,3,5,3],
     [1,2,1,6,4,5,3,6,3,6,3,6,4,5,3,1]⟩
  | .unramified =>
    ⟨[24,48,35,22,9,45,32,19,6,42,29,16,3,39,26,13],
     [21,42,26,10,19,3,36,45,29,13,46,6,39,23,32,16],
     [0,0,0,3,2,0,6,2,6,6,2,6,0,2,3,0],
     [3,0,3,5,3,5,6,5,6,6,5,6,5,3,5,3],
     [4,1,5,2,1,5,3,6,6,2,2,5,3,0,6,3]⟩
  | .ramified =>
    ⟨[26,3,42,32,22,12,2,41,31,21,11,1,40,30,20,10],
     [35,21,20,19,41,40,39,12,11,10,9,31,30,29,2,1],
     [1,0,0,3,2,0,6,2,6,6,2,6,0,2,3,0],
     [3,0,3,5,3,5,6,5,6,6,5,6,5,3,5,3],
     [6,5,5,1,2,6,5,4,3,2,1,0,6,3,4,0]⟩

theorem liftCheck17 (br : Branch) : (data17 br).liftCheck 17 7 br := by
  cases br <;> decide +kernel

theorem residueCheck17 (br : Branch) : (data17 br).residueCheck 17 7 br := by
  cases br <;> decide +kernel

scoped instance : Fact (Nat.Prime 17) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem test {F : Type*} [Field F] [Finite F]
    [CharP F 7] {w : F} {j : F →+* F} (hw : IsPrimitiveRoot w 17) (hneg : j w=w⁻¹)
    (br : Branch) (δ : K j) (hδ : (δ:F)=2-(w^7+(w^7)⁻¹)) :
    (disk (by decide : 7<17) ⟨3,rfl⟩ hw hneg br).Test
      (br.target 3 δ (π 7 j (origin (by decide : 7<17) ⟨3,rfl⟩ hw hneg br))) :=
  Cert.sound (by decide : 7<17) ⟨3,rfl⟩ hw hneg br δ hδ
    (liftCheck17 br) (residueCheck17 br)

#print axioms test

end
end Proofs.Beal.VariableResidue
