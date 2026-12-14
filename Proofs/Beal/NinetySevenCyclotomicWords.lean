module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Carry-free cyclic products for the conductor-97 finite certificates -/

@[expose] public section
namespace Proofs.Beal.NinetySevenCyclotomicWords
abbrev G := Fin 97
def base : ℕ := 65536
def modulus : ℕ := base^97-1

def pack {n : ℕ} (p : ℕ) (f : Fin n → ℕ) : ℕ := ∑ i, p^i.val*f i
def digit (p x i : ℕ) : ℕ := x/p^i%p
def word (x : ℕ) (i : G) := digit 25 x i.val

theorem digit_pack {n p : ℕ} (hp : 0<p) (f : Fin n → ℕ) (bound : ∀ i, f i<p) (j : Fin n) :
    digit p (pack p f) j.val=f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let tail (i : Fin n) := f i.succ
    have eqn : pack p f=f 0+p*pack p tail := by
      rw [pack,Fin.sum_univ_succ]
      simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',pack,Finset.mul_sum,Nat.mul_assoc,tail]
    rw [eqn]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bound 0)]
    · simp only [Fin.val_succ,digit,pow_succ',←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (bound 0),zero_add]
      exact ih _ (fun k => bound k.succ) i

def convolution (a b : G → ℕ) (k : G) := ∑ i, a i*b (k-i)

section
variable {S : Type*} [CommRing S]
def evaluate (z : S) (f : G → ℕ) := ∑ i, (f i:S)*z^i.val
abbrev value (z : S) (x : ℕ) := evaluate z (word x)

theorem convolution_value (z : S) (hz : z^97=1) (a b : G → ℕ) :
    evaluate z (convolution a b)=evaluate z a*evaluate z b := by
  have periodic (n : ℕ) : z^(n%97)=z^n := by
    conv_rhs => rw [←Nat.mod_add_div n 97]
    rw [pow_add,pow_mul,hz,one_pow,mul_one]
  unfold evaluate convolution
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight i)
  intro k
  have fact : z^i.val*z^(k-i).val=z^k.val := by
    rw [←pow_add,←periodic]
    change z^((i+(k-i):G).val)=_
    rw [add_sub_cancel]
  change _=((a i:S)*z^i.val)*((b (k-i):S)*z^(k-i).val)
  rw [←fact]
  ring
end

private theorem cast_pack (f : G → ℕ) :
    (pack base f : ZMod modulus)=evaluate (base:ZMod modulus) f := by
  simp only [pack,evaluate,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem base_period : (base:ZMod modulus)^97=1 := by
  rw [←Nat.cast_pow,←Nat.cast_one]
  apply (ZMod.natCast_eq_natCast_iff' ..).mpr
  decide +kernel

private theorem word_bound (x : ℕ) (i : G) : word x i≤24 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

private theorem conv_bound (x y : ℕ) (i : G) : convolution (word x) (word y) i≤55872 := by
  calc
    _ ≤ ∑ _ : G, 24*24 := Finset.sum_le_sum fun j _ => Nat.mul_le_mul (word_bound x j) (word_bound y (i-j))
    _ = _ := by decide +kernel

theorem folded_product (x y : ℕ) : pack base (word x)*pack base (word y)%modulus=
    pack base (convolution (word x) (word y)) := by
  have h := convolution_value (base:ZMod modulus) base_period (word x) (word y)
  rw [←cast_pack,←cast_pack,←cast_pack,←Nat.cast_mul] at h
  have bound : pack base (convolution (word x) (word y))<modulus := by
    calc
      _ ≤ ∑ i : G, base^i.val*55872 := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (conv_bound x y i)
      _ < _ := by decide +kernel
  simpa only [Nat.mod_eq_of_lt bound] using (ZMod.natCast_eq_natCast_iff' ..).mp h.symm

def encode (f : G → ℕ) := pack 25 (fun i => f i%25)

theorem word_encode (f : G → ℕ) (i : G) : word (encode f) i=f i%25 :=
  digit_pack (by decide) _ (fun _ => Nat.mod_lt _ (by decide)) i

def times (x y : ℕ) : ℕ :=
  let raw := pack base (word x)*pack base (word y)%modulus
  encode (fun i => digit base raw i.val)

theorem times_word (x y : ℕ) (i : G) :
    word (times x y) i=convolution (word x) (word y) i%25 := by
  unfold times
  rw [word_encode,folded_product,digit_pack (by decide : 0<base) _ (fun j => lt_of_le_of_lt (conv_bound x y j) (by decide))]

def plus (x y : ℕ) := encode (fun i => word x i+word y i)
def scale (c x : ℕ) := encode (fun i => c*word x i)
def monomial (i : G) (c : ℕ) := encode (fun j => if j=i then c else 0)

section
variable {S : Type*} [CommRing S] (z : S) (h25 : (25:S)=0)

include h25

private theorem cast_mod (n : ℕ) : ((n%25:ℕ):S)=(n:S) := by
  conv_rhs => rw [←Nat.mod_add_div n 25]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h25,zero_mul,add_zero]

theorem times_value (hz : z^97=1) (x y : ℕ) : value z (times x y)=value z x*value z y := by
  rw [←convolution_value z hz]
  simp only [value,evaluate,times_word,cast_mod h25]

theorem plus_value (x y : ℕ) : value z (plus x y)=value z x+value z y := by
  simp only [value,evaluate,plus,word_encode,cast_mod h25,Nat.cast_add,add_mul,Finset.sum_add_distrib]

theorem scale_value (c x : ℕ) : value z (scale c x)=(c:S)*value z x := by
  simp only [value,evaluate,scale,word_encode,cast_mod h25,Nat.cast_mul,mul_assoc,Finset.mul_sum]

theorem monomial_value (i : G) (c : ℕ) : value z (monomial i c)=(c:S)*z^i.val := by
  simp only [value,evaluate,monomial,word_encode,cast_mod h25]
  classical
  simp [Nat.cast_ite,ite_mul]

end

def agree (m x y : ℕ) : Bool := (List.finRange 97).all (fun i =>
  (word x i+word y (Fin.last 96))%m == (word y i+word x (Fin.last 96))%m)

theorem agree_value {S : Type*} [CommRing S] {m : ℕ} (z : S) (hm : (m:S)=0)
    (geom : ∑ i : G, z^i.val=0) {x y : ℕ} (h : agree m x y) : value z x=value z y := by
  have modCast (n : ℕ) : ((n%m:ℕ):S)=(n:S) := by
    conv_rhs => rw [←Nat.mod_add_div n m]
    rw [Nat.cast_add,Nat.cast_mul,hm,zero_mul,add_zero]
  have terms (i : G) : (word x i:S)+(word y (Fin.last 96):S)=
      (word y i:S)+(word x (Fin.last 96):S) := by
    simpa only [modCast,Nat.cast_add] using congrArg (Nat.cast (R:=S)) (beq_iff_eq.mp ((List.all_eq_true.mp h) i (List.mem_finRange i)))
  have eqn := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => congrArg (· * z^i.val) (terms i))
  simpa only [value,evaluate,add_mul,Finset.sum_add_distrib,←Finset.mul_sum,geom,mul_zero,add_zero] using eqn

def power (x : ℕ) : List Bool → ℕ
  | [] => monomial 0 1
  | b::bs => let y := power x bs; let sq := times y y; if b then times x sq else sq

def exponent : List Bool → ℕ
  | [] => 0
  | b::bs => if b then 2*exponent bs+1 else 2*exponent bs

theorem power_value {S : Type*} [CommRing S] (z : S) (h25 : (25:S)=0) (hz : z^97=1)
    (x : ℕ) (bits : List Bool) : value z (power x bits)=value z x^exponent bits := by
  induction bits with
  | nil => simp [power,exponent,monomial_value z h25]
  | cons b bs ih =>
    cases b <;> simp only [power,exponent,Bool.false_eq_true,ite_false,ite_true,times_value z h25 hz,ih,
      two_mul,pow_add,pow_one]; ring

end Proofs.Beal.NinetySevenCyclotomicWords
