module

public import Proofs.Beal.VariableSplitFiltrationLScale
public import Proofs.Beal.VariableSplitSymbolJetRaw
import Mathlib.Tactic

/-! # Scaling the projected alternating primitive

The logarithmic products can lose one digit at both higher indices.
A lift of the multiplier whose h-th power is one modulo p² suffices
to preserve the two-digit projection with the desired weight.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetScale
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetLog
  VariableSplitSymbolJetProject VariableSplitSymbolJetSymbol VariableSplitSymbolVariation
  VariableSplitFiltrationLScale PowerSeries
noncomputable section
set_option maxHeartbeats 1250000

variable {p h m N : ℕ} [Fact p.Prime]

theorem power (k : ℤ) {i : ℕ} (w : (k:ZMod (p^2))^i = 1) :
    At p 2 ((k:ℚ)^i-1) := by
  have t : (↑(p^2:ℕ):ℤ) ∣ k^i-1 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_one,w,sub_self]
  obtain ⟨z,hz⟩ := t
  have eq := congrArg (Int.castRingHom ℚ) hz
  simp only [map_sub,map_pow,map_one,map_mul,Int.coe_castRingHom,Int.cast_natCast,Nat.cast_pow] at eq
  rw [eq,sq]
  exact (At.prime.mul At.prime).mul (At.int z)

theorem project {f : S}
    (d₁ : At p (-1) (coeff (m+h) f)) (d₂ : At p (-1) (coeff (m+2*h) f))
    (k : ℤ) (w : (k:ZMod (p^2))^h = 1) :
    At p 2 (J p h m (rescale (k:ℚ) f) - (k:ℚ)^m*J p h m f) := by
  have a := power k w
  have b := power k (i:=2*h) (by rw [mul_comm,pow_mul,w,one_pow])
  have t : At p 0 ((k:ℚ)^m) := by simpa using (At.int (p:=p) (k^m))
  have r : At p 2 ((p:ℚ)*p*((k:ℚ)^(2*h)-1)*coeff (m+2*h) f) :=
    (((At.prime.mul At.prime).mul b).mul d₂).mono (by decide)
  rw [J,J,coeff_rescale,coeff_rescale,coeff_rescale,pow_add,pow_add,sq]
  convert t.mul (r.sub ((At.prime.mul a).mul d₁)) using 1
  all_goals ring

theorem projection (j : Window p h m N) {f : S} (e : Bound p 0 N (-1) f)
    (k : ℤ) (w : (k:ZMod (p^2))^h = 1) :
    At p 2 (J p h m (rescale (k:ℚ) (integral f)) - (k:ℚ)^m*J p h m (integral f)) := by
  have c (i : ℕ) (hi : i ≤ N) (d : ¬p∣i) : At p (-1) (coeff i (integral f)) := by
    apply recover d
    rw [integral,coeff_mk,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr
      (show i≠0 from fun t => d (t.symm ▸ dvd_zero p)))]
    exact e.plain _ hi
  have d₁ := c (m+h) (by have := j.cutoff;omega) j.units.2.1
  have d₂ := c (m+2*h) j.cutoff.ge j.units.2.2
  exact project d₁ d₂ k w

private theorem transport (v w : ℤ) (f g : S) (k : ℚ) :
    integral (B v w (rescale k f) (rescale k g)) = rescale k (integral (B v w f g)) := by
  have h : B v w (rescale k f) (rescale k g) = rescale k (B v w f g) := by
    simp only [B,D_scale,map_sub,map_add,map_mul,map_intCast,map_ofNat]
  rw [h]
  ext n
  rw [coeff_rescale,integral,integral,coeff_mk,coeff_mk,coeff_rescale,mul_div_assoc]

theorem alternating (j : Window p h m N) (x y : Entry p h N) (k : ℤ)
    (w : (k:ZMod (p^2))^h = 1) :
    At p 2 (digit p h m x.v y.v (rescale (k:ℚ) x.f) (rescale (k:ℚ) y.f) -
      (k:ℚ)^m*symbol m x y) := by
  have b (z : Entry p h N) :=
    (j.log_bounds z.logs.derivative ((z.logs.zero j).mono (by decide))).1
  have e : Bound p 0 N (-1) (B x.v y.v x.f y.f) :=
    ((((b x).mul y.logs.derivative).sub ((b y).mul x.logs.derivative)).add
      ((Bound.integer y.v).twice.mul (b x))).sub ((Bound.integer x.v).twice.mul (b y))
  have := j.low
  have := j.high
  have := j.ram
  apply recover (n:=2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  rw [symbol,digit,digit,transport,Nat.cast_ofNat,sub_mul,mul_assoc,
    div_mul_cancel₀ _ (by norm_num),div_mul_cancel₀ _ (by norm_num)]
  exact projection j e k w

open VariableSplitSymbolJetResidue in
theorem eval_scale (j : Window p h m N) (x y x' y' : Entry p h N) (k : ℤ)
    (w : (k:ZMod (p^2))^h = 1) (vx : x'.v=x.v) (vy : y'.v=y.v)
    (sx : x'.f=rescale (k:ℚ) x.f) (sy : y'.f=rescale (k:ℚ) y.f) :
    eval j x' y' = (k:ZMod (p^2))^m * eval j x y := by
  have d : At p 0 ((k:ℚ)^m) := by simpa using (At.int (p:=p) (k^m))
  have e : red d=(k:ZMod (p^2))^m := by
    apply Eq.trans _ (show red (At.int (p:=p) (k^m))=(k:ZMod (p^2))^m by rw [red_int,Int.cast_pow])
    apply (red_eq _ _).mpr
    rw [Int.cast_pow,sub_self]
    exact At.zero
  rw [eval,eval,←e,←red_mul,red_eq,symbol,vx,vy,sx,sy]
  exact alternating j x y k w

#print axioms eval_scale
end
end Proofs.Beal.VariableSplitSymbolJetScale
