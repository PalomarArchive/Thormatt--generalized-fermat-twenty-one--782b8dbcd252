module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Tactic

public import Proofs.Beal.NinetySevenIntegralReduction

@[expose] public section

/-! Detection of the two logarithmic layers of conductor-485 units at five. -/
namespace Beal.NinetySevenUnits
open scoped BigOperators
open Finset Polynomial
abbrev F := ZMod 5
abbrev J := Fin 48
abbrev G := Fin 97
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : NeZero ((97 : ℕ) : F) := ⟨by decide⟩
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def firstDigits (i : G) : F :=
  ((11837963904212878821287399212694308081651702201636043042135299702150 / 5^i.val % 5 : ℕ) : F)

def thirdDigits (i : G) : F :=
  ((1717110805218591637900049373854976428225929500237309997579352345875 / 5^i.val % 5 : ℕ) : F)

def firstInverse (i : J) : F :=
  ((2561935520788470879227505183465330 / 5^i.val % 5 : ℕ) : F)

def thirdInverse (i : J) : F :=
  ((294026155339738502831835652382387 / 5^i.val % 5 : ℕ) : F)

def orbit (i : J) : G :=
  Fin.ofNat 97 (139354708601257213285963444981674367570662083151676295334017881323371027131488719323099692958533 / 97^i.val)

def invOrbit (i : J) : G :=
  Fin.ofNat 97 (221607188382279484634894241812821953567816951940298184636671835590264696354348751474703412271052 / 97^i.val)

def digits (cubic : Bool) := if cubic then thirdDigits else firstDigits
def invDigits (cubic : Bool) := if cubic then thirdInverse else firstInverse
def column (cubic : Bool) (i : J) (r : G) : F := digits cubic (r * invOrbit i)

private def delta (m : G) (f : G → F) (r : G) := f (r-m) - f r
private def spike (s r : G) : F := if r=s then 1 else 0

-- Rotating r by m permutes all residues. The only discarded coefficient
-- vector is the geometric sum, whose value at a primitive root is zero.
private theorem inverse_orbit (i : J) : orbit i * invOrbit i = 1 := by
  revert i
  decide +kernel

private theorem base_spec (b : Bool) (r : G) :
    (if b then 3*delta 1 (delta 1 (delta 1 (digits b))) r else delta 1 (digits b) r) =
    (if b then spike 2 r else spike 0 r) + spike 1 r - 1 := by
  revert b r
  decide +kernel

private theorem strip (i : J) (v : G → F) (r : G) :
    delta (orbit i) (fun s => v (s*invOrbit i)) r = delta 1 v (r*invOrbit i) := by
  simp [delta,sub_mul,inverse_orbit]

private theorem matchSpike (n r : G) (i : J) :
    spike n (r * invOrbit i) = spike (n * orbit i) r := by
  have eqv : r*invOrbit i = n ↔ r=n*orbit i := by
    constructor
    · intro h
      rw [←h,mul_assoc,mul_comm (invOrbit i),inverse_orbit,mul_one]
    · rintro rfl
      rw [mul_assoc,inverse_orbit,mul_one]
  simp only [spike,eqv]

private theorem column_spec (cubic : Bool) (i : J) (r : G) :
    (if cubic then 3*delta (orbit i) (delta (orbit i) (delta (orbit i) (column cubic i))) r
       else delta (orbit i) (column cubic i) r) =
    (if cubic then spike (2*orbit i) r else spike 0 r) + spike (orbit i) r - 1 := by
  have h := base_spec cubic (r*invOrbit i)
  cases cubic <;> simp only [Bool.false_eq_true,ite_false,ite_true,matchSpike,zero_mul,one_mul] at h ⊢
  · exact (strip i _ _).trans h
  · have pull (v : G → F) : delta (orbit i) (fun s => v (s*invOrbit i)) =
        fun s => delta 1 v (s*invOrbit i) := funext (strip i v)
    change 3 * delta (orbit i) (delta (orbit i) (delta (orbit i)
        (fun s => digits true (s*invOrbit i)))) r = _
    rw [pull, pull, pull]
    exact h

def undo (cubic : Bool) (i k : J) : F :=
  if k.val ≤ i.val then invDigits cubic (i-k) else -invDigits cubic (i-k)

abbrev H := Fin 96
private def embed (i : J) : H := ⟨i.val, by omega⟩
private def place (k : H) : G :=
  if k.val < 48 then orbit (Fin.ofNat 48 k.val) else -orbit (Fin.ofNat 48 k.val)
def weight (b : Bool) (k : H) : F :=
  if k.val < 48 then undo b 0 (Fin.ofNat 48 k.val) else 0

private theorem permuting (j : J) (k : H) :
    place k * invOrbit j = place (k-embed j) := by
  have hPow : ∀ t : H, place t = (5:G)^t.val := by decide +kernel
  have hInv : ∀ t : J, (5:G)^t.val * invOrbit t = 1 := by decide +kernel
  have h96 : (5:G)^96=1 := by decide +kernel
  have period (n : ℕ) : (5:G)^(n%96)=(5:G)^n := by
    conv_rhs => rw [← Nat.mod_add_div n 96]
    rw [pow_add,pow_mul,h96,one_pow,mul_one]
  have prod : place (k-embed j)*(5:G)^j.val=place k := by
    rw [hPow,hPow,←pow_add,←period]
    change (5:G)^((k-embed j+embed j : H).val) = _
    rw [sub_add_cancel]
  rw [←prod,mul_assoc,hInv,mul_one]

private theorem one_row (b : Bool) (d : H) :
    ∑ k : H, weight b k * digits b (place (k+d)) =
      if d=0 then 1 else if d=48 then -1 else 0 := by
  revert d
  cases b <;> decide +kernel

private theorem inverse_spec (b : Bool) (i j : J) :
    ∑ k : H, weight b (k-embed i) * column b j (place k) = if i=j then 1 else 0 := by
  have diff : ∀ a b : J, embed a-embed b ≠ 48 := by decide +kernel
  calc
    _ = ∑ k : H, weight b k * digits b (place (k+(embed i-embed j))) := by
      apply Fintype.sum_equiv (Equiv.subRight (embed i))
      intro k
      change weight b (k-embed i) * digits b (place k*invOrbit j) =
        weight b (k-embed i) * digits b (place (k-embed i+(embed i-embed j)))
      rw [permuting, show k-embed i+(embed i-embed j) = k-embed j by abel]
    _ = _ := by
      rw [one_row]
      simp only [diff i j,ite_false]
      have inj : embed i = embed j ↔ i = j := by simp [embed,Fin.ext_iff]
      simp only [sub_eq_zero,inj]

theorem coordinate_detection (cubic : Bool) (e : J → F)
    (h : ∀ r : G, ∑ j : J, column cubic j r * e j = 0) (i : J) : e i = 0 := by
  calc
    e i = ∑ j : J, (if i=j then (1:F) else 0) * e j := by simp
    _ = ∑ j : J, (∑ k : H, weight cubic (k-embed i) * column cubic j (place k)) * e j := by
      simp_rw [inverse_spec]
    _ = ∑ k : H, weight cubic (k-embed i) * (∑ j : J, column cubic j (place k) * e j) := by
      simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [h]

private theorem irred : Irreducible (cyclotomic 97 F) := by
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (by decide : ¬ 5 ∣ 97) (dvd_refl _)
  rw [natDegree_cyclotomic, show Nat.totient 97 = 96 by decide]
  symm
  exact (orderOf_eq_iff (by decide : 0 < 96)).mpr (by decide +kernel)

section Field
variable {K : Type*} [Field K] [Algebra F K] {z : K}

def eval (z : K) (v : G → F) : K := ∑ r : G, algebraMap F K (v r) * z^r.val

private theorem faithful (hz : IsPrimitiveRoot z 97) (v : G → F)
    (v0 : v 0=0) (h : eval z v = 0) (r : G) : v r=0 := by
  have hd : (minpoly F z).natDegree = 96 := by
    rw [←hz.minpoly_eq_cyclotomic_of_irreducible irred, natDegree_cyclotomic]
    decide
  have li := linearIndependent_pow (K:=F) z
  rw [hd] at li
  have hz0 : z ≠ 0 := hz.ne_zero (by decide)
  have hs : ∑ i : Fin 96, v i.succ • z^i.val = 0 := by
    unfold eval at h
    rw [Fin.sum_univ_succ, v0] at h
    simp only [map_zero, zero_mul,zero_add, Fin.val_succ, pow_succ, ←mul_assoc,
      ←Finset.sum_mul] at h
    simpa only [Algebra.smul_def] using (mul_eq_zero.mp h).resolve_right hz0
  exact Fin.cases v0 (Fintype.linearIndependent_iff.mp li _ hs) r

private theorem eval_add (a b : G → F) :
    eval z (fun r => a r + b r) = eval z a + eval z b := by
  simp [eval,add_mul,Finset.sum_add_distrib]

private theorem eval_sub (a b : G → F) :
    eval z (fun r => a r - b r) = eval z a - eval z b := by
  simp [eval,sub_mul,Finset.sum_sub_distrib]

private theorem eval_spike (k : G) : eval z (spike k) = z^k.val := by
  simp [eval,spike,apply_ite,ite_mul]

private theorem geometric (hz : IsPrimitiveRoot z 97) : eval z (fun _ => 1) = 0 := by
  simpa [eval,Fin.sum_univ_eq_sum_range] using hz.geom_sum_eq_zero (by decide : 1 < 97)

private theorem step (hz : IsPrimitiveRoot z 97) (m : G) (v : G → F) :
    eval z (delta m v) = (z^m.val-1)*eval z v := by
  change eval z (fun r => v (r-m) - v r) = _
  rw [eval_sub,sub_mul,one_mul]
  congr 1
  unfold eval
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight m)
  intro r
  have hpow : z ^ (r-m).val * z^m.val = z^r.val := by
    rw [←pow_add,←pow_mod_orderOf, ←hz.eq_orderOf]
    change z ^ ((r-m+m : G).val) = _
    rw [sub_add_cancel]
  change _ = _ * (_ * z^(r-m).val)
  change _ = z^m.val * (algebraMap F K (v (r-m)) * z^(r-m).val)
  rw [←hpow]
  ring

private theorem scale (a : F) (v : G → F) :
    eval z (fun r => a * v r) = algebraMap F K a * eval z v := by
  simp [eval,Finset.mul_sum,mul_assoc]

private theorem value (hz : IsPrimitiveRoot z 97) (b : Bool) (i : J) :
    eval z (column b i) =
      let s := z^(orbit i).val
      if b then s * (s+1) / (3*(s-1)^3) else (s+1)/(s-1) := by
  have three : algebraMap F K 3 = (3:K) := map_ofNat _ _
  have nonzero : (3:K) ≠ 0 := by
    have hn : (3:F) ≠ 0 := by decide
    rw [←three]
    exact (map_ne_zero (algebraMap F K)).mpr hn
  have horder : z^(orbit i).val ≠ 1 := by
    intro h
    have := hz.dvd_of_pow_eq_one _ h
    have pos : ∀ k : J, (orbit k).val ≠ 0 := by decide +kernel
    have hn := pos i
    have hl := (orbit i).isLt
    omega
  have hd := sub_ne_zero.mpr horder
  have two : z ^ (2*orbit i).val = (z^(orbit i).val)^2 := by
    rw [←pow_mul, mul_comm (orbit i).val 2]
    change z^((2*(orbit i).val)%97) = _
    exact (congrArg (fun n : ℕ => z^((2*(orbit i).val)%n)) hz.eq_orderOf).trans (pow_mod_orderOf _ _)
  cases b
  · have id := funext (column_spec false i)
    change delta (orbit i) (column false i) = (fun r => (spike 0 r + spike (orbit i) r)-1) at id
    have rel := congrArg (eval z) id
    rw [step hz,eval_sub,eval_add,eval_spike,eval_spike,geometric hz] at rel
    dsimp
    apply (eq_div_iff hd).mpr
    simpa [mul_comm,add_comm] using rel
  · have id := funext (column_spec true i)
    change (fun r => (3:F)*delta (orbit i) (delta (orbit i) (delta (orbit i) (column true i))) r) =
      (fun r => (spike (2*orbit i) r + spike (orbit i) r)-1) at id
    have rel := congrArg (eval z) id
    rw [scale,step hz,step hz,step hz,eval_sub,eval_add,eval_spike,eval_spike,geometric hz,two] at rel
    dsimp
    apply (eq_div_iff (mul_ne_zero nonzero (pow_ne_zero _ hd))).mpr
    rw [three] at rel
    linear_combination rel

/-- The actual residue-field coefficients in log((1-s exp(t))/(1-s⁻¹ exp(t)))
at degrees one and three. Each family is independent over F₅. -/
def layer (b : Bool) (z : K) (i : J) : K :=
  let s := z^(orbit i).val
  if b then s*(s+1)/(3*(s-1)^3) else (s+1)/(s-1)

theorem layer_independent (hz : IsPrimitiveRoot z 97) (b : Bool) (e : J → F)
    (h : ∑ j, algebraMap F K (e j)*layer b z j = 0) : ∀ j, e j = 0 := by
  let w : G → F := fun r => ∑ j : J, column b j r * e j
  have v0 : w 0=0 := by
    have hc (i : J) : column b i 0 = 0 := by simp only [column,zero_mul]; cases b <;> rfl
    simp [w,hc]
  have ve : eval z w = 0 := by
    calc
      _ = ∑ r : G, ∑ i : J, (algebraMap F K (e i) *
              (algebraMap F K (column b i r) * z^r.val)) := by
        simp only [eval,w,map_sum,map_mul,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i : J, ∑ r : G, (algebraMap F K (e i) *
              (algebraMap F K (column b i r) * z^r.val)) := Finset.sum_comm
      _ = ∑ i : J, algebraMap F K (e i) * eval z (column b i) := by simp [eval,Finset.mul_sum]
      _ = 0 := by simpa only [value hz,layer] using h
  exact coordinate_detection b e (faithful hz w v0 ve)

/-- Powers n=1 and 2 multiply the logarithm layers by n and n³ respectively. -/
theorem detects_all_96 (hz : IsPrimitiveRoot z 97) (e f : J → F)
    (linear : ∑ i, algebraMap F K (e i + 2*f i) * layer false z i = 0)
    (cubic : ∑ i, algebraMap F K (e i + 8*f i) * layer true z i = 0) :
    ∀ i, e i = 0 ∧ f i = 0 := by
  have h1 := layer_independent hz false _ linear
  have h3 := layer_independent hz true _ cubic
  have separate (a b : F) : a + 2*b=0 → a + 8*b=0 → a=0 ∧ b=0 := by decide +revert
  exact fun i => separate _ _ (h1 i) (h3 i)

end Field
end Beal.NinetySevenUnits
/-! Normalized units in k[T]/T⁴, stored as the coefficients of 1+aT+bT²+cT³. -/
namespace Beal.NinetySevenUnits
open scoped BigOperators

@[ext] structure Jet (K : Type*) where
  first : K
  second : K
  third : K

namespace Jet
variable {K : Type*} [Field K] [Algebra F K]
def oneJet : Jet K := ⟨0,0,0⟩
def times (x y : Jet K) : Jet K :=
  ⟨x.first+y.first, x.second+y.second+x.first*y.first,
    x.third+y.third+x.first*y.second+x.second*y.first⟩

instance : CommMonoid (Jet K) where
  one := oneJet
  mul := times
  mul_one x := by change times x oneJet = x; apply Jet.ext <;> simp [times,oneJet]
  one_mul x := by change times oneJet x = x; apply Jet.ext <;> simp [times,oneJet]
  mul_comm x y := by change times x y = times y x; apply Jet.ext <;> dsimp [times] <;> ring
  mul_assoc x y z := by change times (times x y) z = times x (times y z); apply Jet.ext <;> dsimp [times] <;> ring

private theorem three_ne : (3:K) ≠ 0 := by
  rw [←map_ofNat (algebraMap F K) 3]
  exact (map_ne_zero (algebraMap F K)).mpr (by decide : (3:F) ≠ 0)

def coeff (cubic : Bool) (x : Jet K) : K :=
  if cubic then x.third - x.first*x.second + x.first^3/3 else x.first

def logMap (cubic : Bool) : Jet K →* Multiplicative K where
  toFun x := Multiplicative.ofAdd (coeff cubic x)
  map_one' := by
    change coeff cubic (oneJet : Jet K) = 0
    cases cubic <;> simp [coeff,oneJet]
  map_mul' a b := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (coeff cubic a + coeff cubic b)
    apply congrArg Multiplicative.ofAdd
    cases cubic
    · rfl
    · change (a.third+b.third+a.first*b.second+a.second*b.first) -
        (a.first+b.first)*(a.second+b.second+a.first*b.first) + (a.first+b.first)^3/3 = _
      simp [coeff]
      field_simp [three_ne (K:=K)]
      ring

/-- The coefficients of (1-s exp(nT))/(1-s) through degree three. -/
def factor (s n : K) : Jet K :=
  let v := s/(s-1)
  ⟨v*n,v*n^2/2,v*n^3/6⟩

private theorem n_ne (n : ℕ) (h : (n:F) ≠ 0) : (n:K) ≠ 0 := by
  have hh := (map_ne_zero (algebraMap F K)).mpr h
  simpa only [map_natCast] using hh

private theorem ratio_log {z : K} (hz : IsPrimitiveRoot z 97) (b : Bool) (i : J) (n : K) :
    coeff b (factor (z^(orbit i).val) n) - coeff b (factor (z^(orbit i).val)⁻¹ n) =
    (if b then n^3 else n) * layer b z i := by
  let s := z^(orbit i).val
  have sn : s ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))
  have pos : ∀ i : J, (orbit i).val ≠ 0 := by decide +kernel
  have sne : s ≠ 1 := by
    intro h
    have := hz.dvd_of_pow_eq_one _ h
    have := pos i
    have := (orbit i).isLt
    omega
  have ds : s-1 ≠ 0 := sub_ne_zero.mpr sne
  have di : s⁻¹-1 ≠ 0 := sub_ne_zero.mpr (fun he => sne (inv_eq_one.mp he))
  have hn₂ : (2:K) ≠ 0 := n_ne (K:=K) 2 (by decide)
  have hn₆ : (6:K) ≠ 0 := n_ne (K:=K) 6 (by decide)
  change coeff b (factor s n) - coeff b (factor s⁻¹ n) = (if b then n^3 else n) *
    (if b then s*(s+1)/(3*(s-1)^3) else (s+1)/(s-1))
  cases b <;> simp only [coeff,factor,Bool.false_eq_true,ite_false,ite_true]
  all_goals (field_simp [sn,ds,di,hn₂,hn₆,three_ne (K:=K)]; ring_nf)

def word (z : K) (denominator : Bool) (e f : J → F) : Jet K :=
  ∏ i : J, (let s := z^(orbit i).val
             let r := if denominator then s⁻¹ else s
             (factor r 1)^(e i).val * (factor r 2)^(f i).val)

private theorem word_log (z : K) (d b : Bool) (e f : J → F) :
    ((logMap b (word z d e f)).toAdd) =
    ∑ i : J, (let s := z^(orbit i).val
              let r := if d then s⁻¹ else s
              algebraMap F K (e i) * coeff b (factor r 1) +
              algebraMap F K (f i) * coeff b (factor r 2)) := by
  simp only [word,map_prod,toAdd_prod,map_mul,map_pow,
    toAdd_mul,toAdd_pow,nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [logMap,MonoidHom.coe_mk,OneHom.coe_mk,toAdd_ofAdd]
  have val (a : F) : (a.val : K) = algebraMap F K a := by
    rw [←map_natCast (algebraMap F K) a.val, ZMod.natCast_zmod_val]
  simp only [val]

/-- A local fifth power can be divided out of a normalized word in the 96
ratios only when every exponent vanishes modulo five. The equality is just
multiplication in the truncated residue ring, with the denominators cleared. -/
theorem no_fifth_word {z : K} (hz : IsPrimitiveRoot z 97) (e f : J → F)
    (w : Jet K) (hw : word z false e f = w^5 * word z true e f) :
    ∀ i, e i = 0 ∧ f i = 0 := by
  have eqn (b : Bool) := congrArg (fun v => ((logMap b v).toAdd)) hw
  have both (b : Bool) :
      ∑ i : J, (algebraMap F K (e i) + (if b then (2:K)^3 else 2)*algebraMap F K (f i)) *
        layer b z i = 0 := by
    have h := eqn b
    simp only [map_mul,map_pow,toAdd_mul,toAdd_pow,
      nsmul_eq_mul,word_log,Bool.false_eq_true,ite_false,ite_true] at h
    have five : (5:K)=0 := by simpa only [map_ofNat,map_zero] using congrArg (algebraMap F K) (show (5:F)=0 by decide)
    simp only [Nat.cast_ofNat,five,zero_mul,zero_add] at h
    rw [←sub_eq_zero, ←Finset.sum_sub_distrib] at h
    rw [←h]
    apply Finset.sum_congr rfl
    intro i _
    have one := ratio_log hz b i 1
    have two := ratio_log hz b i 2
    simp only [one_pow,ite_self,one_mul] at one
    linear_combination -(algebraMap F K (e i))*one - (algebraMap F K (f i))*two
  apply detects_all_96 hz
  · simpa only [Bool.false_eq_true,ite_false,map_add,map_mul,map_ofNat] using both false
  · simpa only [ite_true,map_add,map_mul,map_ofNat,show (2:K)^3=8 by norm_num] using both true

end Jet
end Beal.NinetySevenUnits

namespace Proofs.Beal.NinetySevenUnitWord
open _root_.Beal.NinetySevenUnits Polynomial NinetySevenRotation NinetySevenIntegralReduction
open scoped BigOperators
noncomputable section

def expression (x : Jet Residue) : Truncated :=
  1 + scalar x.first*T + scalar x.second*T^2 + scalar x.third*T^3

private theorem nil5 : T^5=0 := by rw [pow_succ,fourth_zero,zero_mul]
private theorem nil6 : T^6=0 := by rw [pow_succ,nil5,zero_mul]
private theorem nil7 : T^7=0 := by rw [pow_succ,nil6,zero_mul]
private theorem nil8 : T^8=0 := by rw [pow_succ,nil7,zero_mul]

def realize : Jet Residue →* Truncated where
  toFun := expression
  map_one' := by change 1+scalar 0*T+scalar 0*T^2+scalar 0*T^3=1; simp
  map_mul' x y := by
    change 1+scalar (x.first+y.first)*T+scalar (x.second+y.second+x.first*y.first)*T^2+
      scalar (x.third+y.third+x.first*y.second+x.second*y.first)*T^3=expression x*expression y
    simp only [map_add,map_mul,expression]
    ring_nf
    simp only [fourth_zero,nil5,nil6,mul_zero,zero_mul,add_zero]

private def jetPolynomial (x : Jet Residue) : Residue[X] :=
  1 + C x.first*X+C x.second*X^2+C x.third*X^3

private theorem realization (x : Jet Residue) : AdjoinRoot.mk modulus (jetPolynomial x)=realize x := by
  simp only [jetPolynomial,map_add,map_mul,map_pow,map_one,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
  rfl

theorem realize_injective : Function.Injective realize := by
  intro x y eq
  rw [←realization,←realization] at eq
  have divides := AdjoinRoot.mk_eq_mk.mp eq
  have zeros := Polynomial.X_pow_dvd_iff.mp divides
  apply Jet.ext
  all_goals
    first
    | exact sub_eq_zero.mp (by simpa [jetPolynomial,coeff_add,coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow] using zeros 1 (by decide))
    | exact sub_eq_zero.mp (by simpa [jetPolynomial,coeff_add,coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow] using zeros 2 (by decide))
    | exact sub_eq_zero.mp (by simpa [jetPolynomial,coeff_add,coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow] using zeros 3 (by decide))

private theorem constant_realize (x : Jet Residue) : constant (realize x)=1 := by
  change constant (expression x)=1
  simp [expression,constant_T]

private theorem char_five : (5:Residue)=0 := CharP.cast_eq_zero _ 5
private theorem half : (2:Residue)⁻¹=3 := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination char_five
private theorem sixth : (6:Residue)⁻¹=1 := by
  have eq : (6:Residue)=1 := by linear_combination char_five
  rw [eq,inv_one]

private theorem scaled_factor (s : Residue) (hs : s≠1) (n : ℕ) (hn : n=1 ∨ n=2) :
    scalar (1-s)*realize (Jet.factor s (n:Residue)) =
      1-scalar s*(1+NinetySevenIntegralReduction.parameter)^n := by
  let q := Jet.factor s (n:Residue)
  have first : (1-s)*q.first= -s*(n:Residue) := by
    dsimp [q,Jet.factor]; field_simp [sub_ne_zero.mpr hs]; ring
  have second : (1-s)*q.second= -s*(n:Residue)^2/2 := by
    dsimp [q,Jet.factor]; field_simp [sub_ne_zero.mpr hs]; ring
  have third : (1-s)*q.third= -s*(n:Residue)^3/6 := by
    dsimp [q,Jet.factor]; field_simp [sub_ne_zero.mpr hs]; ring
  change scalar (1-s)*expression q=_
  calc
    _ = scalar (1-s)+scalar ((1-s)*q.first)*T+
        scalar ((1-s)*q.second)*T^2+scalar ((1-s)*q.third)*T^3 := by
      simp only [expression,map_mul]; ring
    _ = _ := by
      rw [first,second,third]
      rcases hn with rfl|rfl <;>
        simp only [NinetySevenIntegralReduction.parameter,div_eq_mul_inv,half,sixth,Nat.cast_one,
          Nat.cast_ofNat,one_pow,pow_one,mul_one,map_one,map_neg,map_mul,map_pow,map_ofNat,map_sub] <;>
        ring_nf; simp only [fourth_zero,nil5,nil6,zero_mul,mul_zero]
      have same : (12:Truncated)=7 := by linear_combination (CharP.cast_eq_zero Truncated 5)
      rw [same]; simp only [sub_zero]

def exponent (den : Bool) (i : J) : ℕ :=
  if den then 97-(orbit i).val else (orbit i).val
private theorem good_exponent (d : Bool) (i : J) : ¬97∣exponent d i*5 := by
  revert d i
  decide +kernel
private theorem residue_primitive' : IsPrimitiveRoot residueRoot 97 := Classical.choose_spec has_residue_root
private def residueBase (d : Bool) (i : J) :=
  if d then (residueRoot^(orbit i).val)⁻¹ else residueRoot^(orbit i).val
private theorem power_base (d : Bool) (i : J) : residueRoot^(exponent d i)=residueBase d i := by
  cases d
  · rfl
  · change residueRoot^(97-(orbit i).val)=(residueRoot^(orbit i).val)⁻¹
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_lt (orbit i).isLt),residue_primitive'.pow_eq_one]
private theorem base_ne_one (d : Bool) (i : J) : residueBase d i≠1 := by
  rw [←power_base]
  intro one
  exact good_exponent d i (dvd_mul_of_dvd_left (residue_primitive'.dvd_of_pow_eq_one _ one) 5)

abbrev Index := J ⊕ J
def index (i : Index) : J := Sum.elim id id i
def frequency (i : Index) : ℕ := Sum.elim (fun _ => 1) (fun _ => 2) i
def weight (e f : J → F) (i : Index) : ℕ := Sum.elim (fun j => (e j).val) (fun j => (f j).val) i
private def polyWord (d : Bool) (e f : J → F) : Truncated :=
  ∏ i : Index, residueFactor (exponent d (index i)) (frequency i)^weight e f i
private def constWord (d : Bool) (e f : J → F) : Residue :=
  ∏ i : Index, (1-residueBase d (index i))^weight e f i

private theorem separate (d : Bool) (e f : J → F) :
    polyWord d e f = scalar (constWord d e f)*realize (Jet.word residueRoot d e f) := by
  have point (i : Index) : residueFactor (exponent d (index i)) (frequency i)=
      scalar (1-residueBase d (index i))*realize (Jet.factor (residueBase d (index i)) (frequency i)) := by
    rw [residueFactor,power_base]
    exact (scaled_factor _ (base_ne_one d (index i)) _ (by cases i <;> simp [frequency])).symm
  have factors : (∏ i : Index, (Jet.factor (residueBase d (index i)) (frequency i))^weight e f i) =
      Jet.word residueRoot d e f := by
    rw [Fintype.prod_sum_type]
    simp only [index,weight,frequency,Sum.elim_inl,Sum.elim_inr,id_eq,Nat.cast_one,Nat.cast_ofNat,
      Jet.word,residueBase,Finset.prod_mul_distrib]
  have ev := congrArg realize factors
  simp only [map_prod,map_pow] at ev
  unfold polyWord constWord
  simp only [point,mul_pow,Finset.prod_mul_distrib,map_prod,map_pow,ev]

private theorem nonzero_constant (d : Bool) (e f : J → F) : constWord d e f≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  exact fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (base_ne_one d (index i)).symm)

/-- The concrete numerator or denominator of a word in the two families of 48 ratios. -/
def localWord (d : Bool) (e f : J → F) : Ambient :=
  ∏ i : Index, (1-z^(exponent d (index i))*xi^(frequency i))^weight e f i

/-- The equation is in the actual local field, with no assumed comparison
between the integral and truncated rings. -/
theorem exponents_zero (e f : J → F) {y : Ambient}
    (eq : localWord false e f=y^5*localWord true e f) : ∀ i, e i=0 ∧ f i=0 := by
  have cross := word_reduces (fun i => exponent false (index i)) (fun i => exponent true (index i))
    frequency (weight e f) (fun i => good_exponent true (index i)) eq
  change polyWord false e f*scalar (constant (polyWord true e f)) =
    polyWord true e f*scalar (constant (polyWord false e f)) at cross
  simp only [separate,map_mul,constant_scalar,constant_realize,mul_one] at cross
  let a := constWord false e f
  let b := constWord true e f
  have unit : IsUnit (scalar a*scalar b) := (IsUnit.mul
    (isUnit_iff_ne_zero.mpr (nonzero_constant false e f)) (isUnit_iff_ne_zero.mpr (nonzero_constant true e f))).map scalar
    |> fun u => (map_mul scalar a b) ▸ u
  have same : realize (Jet.word residueRoot false e f)=realize (Jet.word residueRoot true e f) := by
    apply unit.mul_left_cancel
    change scalar a*scalar b*_=scalar a*scalar b*_
    linear_combination (norm := ring) cross
  apply Jet.no_fifth_word residue_primitive' e f 1
  rw [one_pow,one_mul]
  exact realize_injective same

end
end Proofs.Beal.NinetySevenUnitWord
