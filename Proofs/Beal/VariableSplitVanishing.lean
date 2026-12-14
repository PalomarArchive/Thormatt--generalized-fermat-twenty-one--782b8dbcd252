module

public import Proofs.Beal.VariableSplitInvisible
import Mathlib.Tactic

/-! # Exact vanishing for the exceptional weight at 29

Work modulo 841 with Y^29 = 1. The centered word is a quotient
of two products. Reducing their difference by Φ₂₉ gives coefficients
divisible by 29 and value and derivative zero at Y = 1. It therefore
vanishes when 29(Y−1)² vanishes as well.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitVanishing
open VariableSplitInvisible (weight)
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

def exponent (n : Bool) (i a : ℕ) : ℕ :=
  let t := weight i a
  if n then (if t ≤ 14 then t else 0) else (if t ≤ 14 then 0 else 29-t)

def product {R : Type*} [CommRing R] (n : Bool) (w y : R) : R :=
  ∏ i : Fin 6, ∏ a : Fin 28, (1 - w^(i.val+1)*y^(a.val+1))^exponent n (i.val+1) (a.val+1)

abbrev B := ZMod 841
abbrev I := ZMod 29
abbrev V := I → B

def init (k : I) : B := if k = 0 then 1 else 0

def tabulate (v : V) (k : I) : B :=
  match k.val with
  | 0 => v 0
  | 1 => v 1
  | 2 => v 2
  | 3 => v 3
  | 4 => v 4
  | 5 => v 5
  | 6 => v 6
  | 7 => v 7
  | 8 => v 8
  | 9 => v 9
  | 10 => v 10
  | 11 => v 11
  | 12 => v 12
  | 13 => v 13
  | 14 => v 14
  | 15 => v 15
  | 16 => v 16
  | 17 => v 17
  | 18 => v 18
  | 19 => v 19
  | 20 => v 20
  | 21 => v 21
  | 22 => v 22
  | 23 => v 23
  | 24 => v 24
  | 25 => v 25
  | 26 => v 26
  | 27 => v 27
  | 28 => v 28
  | _ => 0

private theorem tabulate_eq (v : V) (k : I) : tabulate v k = v k := by
  fin_cases k <;> rfl

def step (b : B) (a : I) (v : V) (k : I) : B := tabulate v k - b * tabulate v (k-a)

def times (b : B) (a : I) (v : V) : ℕ → V
  | 0 => v
  | j+1 => step b a (times b a v j)

def row (n : Bool) (w : B) (i : ℕ) (v : V) : ℕ → V
  | 0 => v
  | a+1 => times (w^i) (a+1) (row n w i v a) (exponent n i (a+1))

def rows (n : Bool) (w : B) : ℕ → V
  | 0 => init
  | i+1 => row n w (i+1) (rows n w i) 28

private def digits (side : Bool) : ℕ → ℕ
  | 0 => 1
  | 1 => if side then
      2794371265246590080827968087817059426538196633587684163654679191107890124078646648860
    else
      6143228678810227774831057599423833380827382585996048780735274357587387031940973611700
  | 2 => if side then
      3976142118731709210621071704991679912127120849704444395761408272545687083258005444309
    else
      6528538063816952625464234612912988250149264067007304128846998835510211919160760692229
  | 3 => if side then
      2484415797471114637533937612939009028197180629400596691675132992239088086644365412384
    else
      207984897633273621251466323425426888107023448119183590196755823599557589865078981704
  | 4 => if side then
      1892287879087315492924820942844340981652993196584901268490938640114292367689522835050
    else
      4786707721715821810915673867751524144643489854880603290964383743711355857690700611890
  | 5 => if side then
      2604011696764384300724058423904220666726992147453167977596358863034894126693638334710
    else
      1846595108996298102101733848971888348734470654699337356467293000675850806153673973230
  | 6 => if side then
      6316620151009927496630822861385925300479777692679443111260977051643486457209637849336
    else
      856008327399929512625531641497598288728273346016210595584239830129050072662062929456
  | _ => 0

private def stored (side : Bool) (i : ℕ) (k : I) : B :=
  ((digits side i / 841^k.val % 841 : ℕ) : B)

private abbrev StepOK (side : Bool) (i : ℕ) : Prop :=
  ∀ k, row side 190 (i+1) (stored side i) 28 k = stored side (i+1) k

private theorem check00 : StepOK false 0 := by decide +kernel
private theorem check01 : StepOK false 1 := by decide +kernel
private theorem check02 : StepOK false 2 := by decide +kernel
private theorem check03 : StepOK false 3 := by decide +kernel
private theorem check04 : StepOK false 4 := by decide +kernel
private theorem check05 : StepOK false 5 := by decide +kernel
private theorem check10 : StepOK true 0 := by decide +kernel
private theorem check11 : StepOK true 1 := by decide +kernel
private theorem check12 : StepOK true 2 := by decide +kernel
private theorem check13 : StepOK true 3 := by decide +kernel
private theorem check14 : StepOK true 4 := by decide +kernel
private theorem check15 : StepOK true 5 := by decide +kernel
private theorem step_ok (n : Bool) (i : Fin 6) : StepOK n i.val := by
  cases n <;> fin_cases i
  · exact check00
  · exact check01
  · exact check02
  · exact check03
  · exact check04
  · exact check05
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

private theorem computed (side : Bool) (i : ℕ) (hi : i ≤ 6) : rows side 190 i = stored side i := by
  induction i with
  | zero =>
    rw [rows]
    exact funext (show ∀ k, init k = stored side 0 k by cases side <;> decide +kernel)
  | succ i ih =>
    rw [rows,ih (by omega)]
    exact funext (step_ok side ⟨i,hi⟩)

private def d (k : I) : B :=
  (stored true 6 k - stored false 6 k) - (stored true 6 28 - stored false 6 28)

private theorem certificate : (∀ k, (d k).val % 29 = 0) ∧
    ∑ k, d k = 0 ∧ ∑ k, (k.val:B)*d k = 0 := by decide +kernel

variable {R : Type*} [CommRing R] (f : B →+* R) {y : R}
private def ev (y : R) (v : V) : R := ∑ k, f (v k) * y^k.val

private theorem ev_init (y : R) : ev f y init = 1 := by
  simp [ev,init,apply_ite f,ite_mul]

private theorem ev_step (hy : y^29 = 1) (b : B) (a : I) (v : V) :
    ev f y (step b a v) = ev f y v * (1 - f b * y^a.val) := by
  simp only [ev,step,tabulate_eq,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,mul_sub,
    mul_one,Finset.sum_mul]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro k
  change _ = f b * f (v (k+a-a)) * y^(k+a).val
  rw [add_sub_cancel_right,ZMod.val_add,←pow_eq_pow_mod _ hy,pow_add]
  ring

private theorem ev_times (hy : y^29 = 1) (b : B) (a : I) (v : V) (m : ℕ) :
    ev f y (times b a v m) = ev f y v * (1-f b*y^a.val)^m := by
  induction m with
  | zero => rw [times,pow_zero,mul_one]
  | succ m ih => rw [times,ev_step f hy,ih,mul_assoc,←pow_succ]

private theorem ev_row (hy : y^29 = 1) (n : Bool) (w : B) (i : ℕ) (v : V)
    (j : ℕ) (hj : j ≤ 28) :
    ev f y (row n w i v j) = ev f y v *
      ∏ a : Fin j, (1-(f w)^i*y^(a.val+1)) ^ exponent n i (a.val+1) := by
  induction j with
  | zero => simp [row]
  | succ j ih =>
    have h : ((j:I)+1).val = j+1 := by
      rw [←Nat.cast_succ,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : j+1 < 29)]
    rw [row,ev_times f hy,ih (by omega),h,map_pow,mul_assoc,Fin.prod_univ_castSucc]
    rfl

private theorem ev_rows (hy : y^29 = 1) (n : Bool) (w : B) (m : ℕ) :
    ev f y (rows n w m) =
      ∏ i : Fin m, ∏ a : Fin 28, (1-(f w)^(i.val+1)*y^(a.val+1))^exponent n (i.val+1) (a.val+1) := by
  induction m with
  | zero => simp [rows,ev_init]
  | succ m ih =>
    rw [rows,ev_row f hy _ _ _ _ _ le_rfl,ih,Fin.prod_univ_castSucc (n := m)]
    rfl

private theorem linear (hr : (29:R)*(y-1)^2=0) (k : I) :
    f (d k) * y^k.val = f (d k) + f (k.val*d k) * (y-1) := by
  obtain ⟨n,hn⟩ := Nat.dvd_of_mod_eq_zero (certificate.1 k)
  have hd : f (d k)*(y-1)^2=0 := by
    have e : d k = ((29*n:ℕ):B) := by rw [←hn,ZMod.natCast_zmod_val]
    rw [e,map_natCast,Nat.cast_mul,mul_comm ((29:ℕ):R),mul_assoc]
    norm_num [hr]
  rw [map_mul,map_natCast]
  suffices ∀ j : ℕ, f (d k)*y^j = f (d k) + (j:R)*f (d k)*(y-1) from this k.val
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,←mul_assoc,ih,Nat.cast_succ]
    linear_combination (j:R)*hd

private theorem ev_d (hr : (29:R)*(y-1)^2=0) : ev f y d = 0 := by
  unfold ev
  simp_rw [linear f hr]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←map_sum,←map_sum,
    certificate.2.1,certificate.2.2,map_zero,zero_mul,zero_add]

private theorem reference (hy : y^29=1) (hs : ∑ k : I, y^k.val = 0)
    (hr : (29:R)*(y-1)^2=0) :
    product true (f 190) y = product false (f 190) y := by
  have h := ev_d f hr
  unfold ev d at h
  simp only [map_sub,sub_mul,Finset.sum_sub_distrib] at h
  rw [←Finset.mul_sum,←Finset.mul_sum,hs,mul_zero,mul_zero,sub_zero,sub_zero] at h
  apply sub_eq_zero.mp
  unfold product
  rw [←ev_rows f hy,←ev_rows f hy,computed _ _ le_rfl,computed _ _ le_rfl]
  exact h

private def rotate (r : ℕ) (i : Fin 6) : Fin 6 :=
  ⟨(r*(i.val+1)%7-1)%6, Nat.mod_lt _ (by decide)⟩

private abbrev Action (w : B) (r : ℕ) (p : Bool) : Prop :=
  (∀ i j : Fin 6, rotate r i = rotate r j → i = j) ∧
  (∀ i : Fin 6, w^(i.val+1) = (190:B)^((rotate r i).val+1)) ∧
  (∀ n : Bool, ∀ i : Fin 6, ∀ a : Fin 28, exponent n (i.val+1) (a.val+1) =
    exponent (if p then n else !n) ((rotate r i).val+1) (a.val+1))

private theorem classify {w : B} (h7 : w^7=1) (hne : w ≠ 1) :
    ∃ (r : ℕ) (p : Bool), Action w r p := by
  have h : ∀ v : B, v^7 = 1 → v ≠ 1 →
      v = 190 ∨ v = 778 ∨ v = 645 ∨ v = 605 ∨ v = 574 ∨ v = 571 := by decide +kernel
  rcases h w h7 hne with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,true,by decide +kernel⟩
  · exact ⟨2,true,by decide +kernel⟩
  · exact ⟨3,false,by decide +kernel⟩
  · exact ⟨4,true,by decide +kernel⟩
  · exact ⟨5,false,by decide +kernel⟩
  · exact ⟨6,false,by decide +kernel⟩

private theorem reorder {w : B} {r : ℕ} {p : Bool} (h : Action w r p) (n : Bool) (y : R) :
    product n (f w) y = product (if p then n else !n) (f 190) y := by
  let e := Equiv.ofBijective (rotate r) (Finite.injective_iff_bijective.mp
    (show Function.Injective (rotate r) from fun i j eq => h.1 i j eq))
  apply Fintype.prod_equiv e
  intro i
  apply Finset.prod_congr rfl
  intro a _
  have he : e i = rotate r i := rfl
  rw [he,h.2.2 n i a,←map_pow,h.2.1,map_pow]

theorem vanish {w : B} (h7 : w^7=1) (hne : w ≠ 1)
    (hy : y^29=1) (hs : ∑ k : I, y^k.val = 0) (hr : (29:R)*(y-1)^2=0) :
    product true (f w) y = product false (f w) y := by
  obtain ⟨r,p,h⟩ := classify h7 hne
  rw [reorder f h,reorder f h false]
  cases p
  · exact (reference f hy hs hr).symm
  · exact reference f hy hs hr

#print axioms vanish
end Proofs.Beal.VariableSplitVanishing
