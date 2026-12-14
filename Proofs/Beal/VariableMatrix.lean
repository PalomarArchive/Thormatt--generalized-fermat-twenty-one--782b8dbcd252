module

public import Proofs.Beal.VariableUnits
import all Proofs.Beal.VariableFrobenius
import Mathlib.Tactic

/-! # A finite certificate for the circular unit test

The first certificate identity is a cyclic difference equation in p
coefficients. It computes the first digit of (1−ζ)^q/(1−ζ^q). The
second identity inverts its matrix of translates on the nonconstant
real directions. The integral power basis compares coefficients modulo
q without requiring Φ_p to stay irreducible.
-/

@[expose] public section
namespace Proofs.Beal.VariableMatrix
open NumberField VariableUnits VariableRealUnit VariableFrobenius VariableSlope
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ}

/-- Rows are indexed by 2 through (p−1)/2. -/
def index (i : J p) : Fin p := ⟨i.val+2,by have := i.isLt; unfold J at i; omega⟩

def column (d : Fin p → ℤ) (inv : J p → Fin p) (i : J p) (r : Fin p) : ℤ :=
  d (r*inv i) - d r

def entry [NeZero p] (q : ℕ) (d : Fin p → ℤ) (inv : J p → Fin p)
    (i j : J p) : ZMod q :=
  (column d inv j (index i) : ZMod q) - column d inv j 1

/-- The integral binomial differences and index inverses used in the local equations. -/
structure DigitData (p q : ℕ) [NeZero p] where
  d : Fin p → ℤ
  inv : J p → Fin p
  digit_eq : ∀ j : Fin p, (q:ℤ)*(d j - d (j-Fin.ofNat p q)) =
    (-1:ℤ)^j.val * q.choose j.val - (if j = 0 then 1 else 0) + (if j = (Fin.ofNat p q) then 1 else 0)
  inverse_eq : ∀ i : J p, index i * inv i = 1

/-- A binomial difference vector, modular inverses and a left inverse matrix. -/
structure Certificate (p q : ℕ) [NeZero p] where
  d : Fin p → ℤ
  inv : J p → Fin p
  dual : J p → J p → ZMod q
  digit_eq : ∀ j : Fin p, (q:ℤ)*(d j - d (j-Fin.ofNat p q)) =
    (-1:ℤ)^j.val * q.choose j.val - (if j = 0 then 1 else 0) + (if j = (Fin.ofNat p q) then 1 else 0)
  inverse_eq : ∀ i : J p, index i * inv i = 1
  dual_eq : ∀ i j : J p, ∑ k : J p, dual i k * entry q d inv k j =
    if i = j then 1 else 0

def Certificate.toDigitData [NeZero p] (c : Certificate p q) : DigitData p q :=
  ⟨c.d, c.inv, c.digit_eq, c.inverse_eq⟩

private theorem matrix_detection [NeZero p] (c : Certificate p q) (e : Word p q)
    (h : ∀ i : J p, ∑ j : J p, entry q c.d c.inv i j * e j = 0) : e = 0 := by
  funext i
  calc
    e i = ∑ j : J p, (if i = j then (1 : ZMod q) else 0) * e j := by simp
    _ = ∑ j : J p, (∑ k : J p, c.dual i k * entry q c.d c.inv k j) * e j := by simp_rw [c.dual_eq]
    _ = ∑ k : J p, c.dual i k * (∑ j : J p, entry q c.d c.inv k j * e j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [h]

section Digit
variable {R : Type*} [CommRing R]

private def digit (d : Fin p → ℤ) (x : R) := ∑ i : Fin p, (d i : R)*x^i.val

private theorem binomial (h : q < p) (x : R) :
    ∑ j : Fin p, ((-1:R)^j.val * q.choose j.val) * x^j.val = (1-x)^q := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((-1:R)^i*q.choose i)*x^i)]
  have eq := Finset.sum_subset (f := fun i => ((-1:R)^i*q.choose i)*x^i)
    (Finset.range_mono (show q+1 ≤ p from h)) (by
      intro i _ hi
      have hg : q < i := by rw [Finset.mem_range] at hi; omega
      simp [Nat.choose_eq_zero_of_lt hg])
  rw [← eq, sub_eq_add_neg, add_comm (1 : R), add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [one_pow,neg_pow]
  ring

private theorem shift [NeZero p] {x : R} (hx : IsPrimitiveRoot x p) (d : Fin p → ℤ)
    (h : q < p) :
    ∑ j : Fin p, (d (j-Fin.ofNat p q) : R)*x^j.val = x^q*digit d x := by
  unfold digit
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight (Fin.ofNat p q))
  intro j
  change _ = x^q*((d (j-Fin.ofNat p q) : R)*x^(j-Fin.ofNat p q : Fin p).val)
  rw [mul_left_comm,← pow_add,← pow_mod_orderOf x (q+_),← hx.eq_orderOf]
  have eq : Fin.ofNat p q + (j-Fin.ofNat p q : Fin p) = j := add_sub_cancel _ _
  have hv := congrArg Fin.val eq
  rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt h] at hv
  rw [hv]

private theorem digit_formula [NeZero p] (c : DigitData p q) (h : q < p)
    {x : R} (hx : IsPrimitiveRoot x p) :
    (1-x)^q = (1-x^q)*(1+q*digit c.d x) := by
  have hf (j : Fin p) : (q:R)*((c.d j:R)-c.d (j-Fin.ofNat p q)) =
      (-1:R)^j.val * q.choose j.val - (if j = 0 then 1 else 0) + (if j = (Fin.ofNat p q) then 1 else 0) := by
    simpa using congrArg (Int.castRingHom R) (c.digit_eq j)
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin p)) = _)
    (fun j _ => congrArg (· * x^j.val) (hf j))
  simp only [mul_assoc,sub_mul,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte,Fin.val_zero,pow_zero,Fin.val_ofNat,Nat.mod_eq_of_lt h] at he
  have hb := binomial h x
  simp only [mul_assoc] at hb
  rw [shift hx c.d h,hb] at he
  unfold digit at *
  linear_combination -he

private theorem column_value [NeZero p] (c : DigitData p q)
    {x : R} (hx : IsPrimitiveRoot x p) (i : J p) :
    digit (column c.d c.inv i) x = digit c.d (x^(i.val+2)) - digit c.d x := by
  simp only [digit,column,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  let perm : Fin p ≃ Fin p :=
    ⟨fun r => r*c.inv i, fun r => r*index i,
      fun r => by simp only [mul_assoc, mul_comm (c.inv i), c.inverse_eq, mul_one],
      fun r => by simp only [mul_assoc, c.inverse_eq, mul_one]⟩
  apply Fintype.sum_equiv perm
  intro r
  change _ = (c.d (r*c.inv i) : R) * (x^(index i).val)^(r*c.inv i).val
  rw [← pow_mul, ← pow_mod_orderOf x ((index i).val * (r*c.inv i).val), ← hx.eq_orderOf]
  have hi : (index i * (r*c.inv i)) = r := by
    rw [mul_left_comm, c.inverse_eq, mul_one]
  rw [show ((index i).val * (r*c.inv i).val)%p = r.val from congrArg Fin.val hi]

end Digit

section Basis
private theorem coordinate {n : ℕ} {R : Type*} [CommRing R]
    (x : R) (B : Module.Basis (Fin n) ℤ R)
    (hB : ∀ i, B i = x^i.val) (hx : ∑ i : Fin (n+1), x^i.val = 0)
    (v : Fin (n+1) → ℤ) (hd : (q : R) ∣ digit v x) (i : Fin (n+1)) :
    (q : ℤ) ∣ v i - v (Fin.last n) := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i =>
    let u := v (Fin.last n)
    have h : (q : R) ∣ ∑ i : Fin (n+1), (((v i - u : ℤ) : R))*x^i.val := by
      simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hx, mul_zero, sub_zero]
      exact hd
    rw [Fin.sum_univ_castSucc] at h
    simp only [u, sub_self, Int.cast_zero, zero_mul, add_zero, Fin.val_castSucc] at h
    obtain ⟨w,hw⟩ := h
    have eq : ∑ i : Fin n, (v i.castSucc-u) • B i = (q : ℤ) • w := by
      simpa only [hB, zsmul_eq_mul, Int.cast_natCast, u] using hw
    have hi := congrArg B.repr eq
    simp only [map_sum,map_smul,B.repr_self] at hi
    have hv := DFunLike.congr_fun hi i
    simp [Finsupp.single_apply] at hv
    exact ⟨_,hv⟩

variable [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K]
  [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)

private theorem constant_mod {v : Fin p → ℤ} (hd : (q : 𝓞 K) ∣ digit v hz.toInteger)
    (i j : Fin p) : (q : ℤ) ∣ v i - v j := by
  let B := hz.integralPowerBasis
  have hdim : B.dim = p-1 := by simp only [B,hz.integralPowerBasis_dim,Nat.totient_prime hp.out]
  let C := B.basis.reindex (finCongr hdim)
  have hC (r) : C r = hz.toInteger^r.val := by
    unfold C
    rw [Module.Basis.reindex_apply,B.basis_eq_pow]
    simp only [B,hz.integralPowerBasis_gen]
    rfl
  have hx : ∑ i : Fin p, hz.toInteger^i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => hz.toInteger^i)]
    exact hz.toInteger_isPrimitiveRoot.geom_sum_eq_zero hp.out.one_lt
  suffices h : ∀ {p : ℕ} (x : 𝓞 K) (B : Module.Basis (Fin (p-1)) ℤ (𝓞 K))
      (hB : ∀ i, B i = x^i.val) (hx : ∑ i : Fin p, x^i.val = 0)
      (v : Fin p → ℤ) (hd : (q : 𝓞 K) ∣ digit v x) (i j : Fin p),
      (q : ℤ) ∣ v i - v j from h hz.toInteger C hC hx v hd i j
  rintro (_|n) x B hB hx v hd i j
  · exact Fin.elim0 i
  have he := dvd_sub (coordinate x B hB hx v hd i) (coordinate x B hB hx v hd j)
  rwa [sub_sub_sub_cancel_right] at he

end Basis

section Integral
variable {R : Type*} [CommRing R] [IsDomain R]

private def parameter (p : ℕ) (x : R) := 2 - (x + x^(p-1))

omit [IsDomain R] in
private theorem parameter_identity {x : R} (hp : 0 < p) (hx : x^p = 1) :
    x * parameter p x = -(1-x)^2 := by
  unfold parameter
  rw [mul_sub,mul_add,← pow_succ',Nat.sub_add_cancel hp,hx]
  ring

variable [hp : Fact p.Prime] [hq : Fact q.Prime] (c : DigitData p q)

omit hq in
private theorem parameter_power (h : q < p) (ho : Odd q) {x : R} (hx : IsPrimitiveRoot x p) :
    (parameter p x)^q = parameter p (x^q) * (1+q*digit c.d x)^2 := by
  have hy : (x^q)^p = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hx.pow_eq_one,one_pow]
  apply mul_left_cancel₀ (pow_ne_zero q (hx.ne_zero hp.out.ne_zero))
  rw [← mul_pow, parameter_identity hp.out.pos hx.pow_eq_one, ← mul_assoc,
    parameter_identity hp.out.pos hy,ho.neg_pow,← pow_mul,Nat.mul_comm 2 q,pow_mul,
    digit_formula c h hx]
  ring

private def HasDigit (q : ℕ) (σ : R →ₐ[ℤ] R) (u d : R) : Prop :=
  (q : R)^2 ∣ u^q - σ u * (1+(2*q)*d)

private theorem digit_of_ratio (h : q < p) (ho : Odd q) {σ : R →ₐ[ℤ] R} {x u : R}
    (hx : IsPrimitiveRoot x p) (hσ : σ x = x^q) (i : J p)
    (hu : parameter p x * u = parameter p (x^(i.val+2))) :
    HasDigit q σ u (digit c.d (x^(i.val+2)) - digit c.d x) := by
  let y := x^(i.val+2)
  have hy : IsPrimitiveRoot y p := hx.pow_of_coprime _ (coprime_index i)
  have hu' : parameter p (x^q) * σ u = parameter p (y^q) := by
    have he := congrArg σ hu
    have hs : σ y = y^q := by
      dsimp only [y]
      rw [map_pow, hσ, ← pow_mul, Nat.mul_comm, pow_mul]
    change σ (parameter p x * u) = σ (parameter p y) at he
    simpa only [parameter, map_mul, map_sub, map_add, map_pow, map_ofNat, hσ, hs] using he
  have hn : parameter p (x^q) ≠ 0 := by
    have hy' := hx.pow_of_coprime q ((Nat.coprime_primes hq.out hp.out).mpr h.ne)
    intro he
    have he' := parameter_identity hp.out.pos hy'.pow_eq_one
    rw [he, mul_zero] at he'
    exact neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr (hy'.ne_one hp.out.one_lt).symm)) he'.symm
  have equal : u^q * (1+q*digit c.d x)^2 = σ u * (1+q*digit c.d y)^2 := by
    apply mul_left_cancel₀ hn
    calc
      _ = parameter p (x^q) * (1+q*digit c.d x)^2 * u^q := by ring
      _ = _ := by
        rw [← parameter_power c h ho hx, ← mul_pow, hu, parameter_power c h ho hy, ← hu', mul_assoc]
  let X := digit c.d x
  let Y := digit c.d y
  refine ⟨u^q * (3*X^2 + 2*q*X^3) + σ u * (Y^2 - 4*Y*X - 2*q*Y^2*X), ?_⟩
  change u^q * (1+q*X)^2 = σ u * (1+q*Y)^2 at equal
  change u^q - σ u * (1+2*q*(Y-X)) = _
  linear_combination (1-2*(q:R)*X)*equal

omit [IsDomain R] hq in
private theorem HasDigit.mul {σ : R →ₐ[ℤ] R} {u v d e : R}
    (hu : HasDigit q σ u d) (hv : HasDigit q σ v e) : HasDigit q σ (u*v) (d+e) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a*v^q + σ u*(1+2*q*d)*b + 4*σ u*σ v*d*e, ?_⟩
  rw [mul_pow, map_mul]
  linear_combination v^q*ha + σ u*(1+2*(q:R)*d)*hb

omit [IsDomain R] hq in
private theorem HasDigit.pow {σ : R →ₐ[ℤ] R} {u d : R}
    (hu : HasDigit q σ u d) (n : ℕ) : HasDigit q σ (u^n) (n*d) := by
  induction n with
  | zero => simp [HasDigit]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hu

omit [IsDomain R] hp hq in
private theorem product_digit {σ : R →ₐ[ℤ] R} {u d : J p → R}
    (h : ∀ i, HasDigit q σ (u i) (d i)) (e : Word p q) (s : Finset (J p)) :
    HasDigit q σ (∏ i ∈ s, u i ^ (e i).val) (∑ i ∈ s, (e i).val * d i) := by
  induction s using Finset.induction_on with
  | empty => simp [HasDigit]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((h a).pow _).mul ih

end Integral

variable [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z p)

private theorem scalar_digit (h : q < p) {w d : 𝓞 K} {r : ℤ}
    (hd : HasDigit q (sigma hz h) w d) (hr : (q : 𝓞 K)^2 ∣ w - (r : 𝓞 K)) :
    ∃ n : ℤ, (q : 𝓞 K) ∣ (r : 𝓞 K) * 2 * d - n := by
  have hq' : (q : ℤ) ∣ r^q-r := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    rw [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
  obtain ⟨n, hn⟩ := hq'
  have hn' : (r : 𝓞 K)^q - r = (q : 𝓞 K)*n := by exact_mod_cast hn
  have hpow := lift_power (q:=q) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hr)
  have hmap := map_dvd (sigma hz h) hr
  rw [map_pow, map_natCast, map_sub, map_intCast] at hmap
  have hc := dvd_sub (dvd_sub hpow hd) (dvd_mul_of_dvd_left hmap (1+2*q*d))
  rw [show w^q - (r : 𝓞 K)^q - (w^q - sigma hz h w*(1+2*q*d)) -
      (sigma hz h w - r)*(1+2*q*d) = q*((r : 𝓞 K)*2*d - n) by linear_combination -hn',
    sq] at hc
  exact ⟨n, (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q : 𝓞 K) ≠ 0)).mp hc⟩

private def total (c : DigitData p q) (x : 𝓞 K) (e : Word p q) :=
  ∑ i : J p, (e i).val * (digit c.d (x^(i.val+2)) - digit c.d x)

private theorem equations_of_total (hl : 2 < q) (c : DigitData p q) (e : Word p q)
    {n r : ℤ} (hr : ¬ (q : ℤ) ∣ r)
    (h : (q : 𝓞 K) ∣ (r : 𝓞 K) * 2 * total c hz.toInteger e - n) :
    ∀ i : J p, ∑ j, entry q c.d c.inv i j * e j = 0 := by
  let v (j : Fin p) : ℤ := ∑ i : J p, column c.d c.inv i j * (e i).val
  let w (j : Fin p) : ℤ := r*2*v j - if j = 0 then n else 0
  have hv : digit v hz.toInteger = total c hz.toInteger e := by
    unfold total
    simp_rw [← column_value c hz.toInteger_isPrimitiveRoot]
    simp only [digit,v,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hw : (q : 𝓞 K) ∣ digit w hz.toInteger := by
    rw [← hv] at h
    simpa only [digit,w,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,apply_ite (Int.cast),
      Int.cast_zero,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,↓reduceIte,Fin.val_zero,pow_zero,mul_one,mul_assoc,← Finset.mul_sum] using h
  intro i
  have hh := constant_mod hz hw (index i) 1
  have h0 : index i ≠ 0 := by intro hi; have he := congrArg Fin.val hi; simp [index] at he
  have h1 : (1 : Fin p) ≠ 0 := by
    intro hi
    have he := congrArg Fin.val hi
    change 1 % p = 0 at he
    rw [Nat.mod_eq_of_lt hp.out.one_lt] at he
    exact one_ne_zero he
  simp only [w,ite_eq_right h0,ite_eq_right h1,sub_zero,← mul_sub] at hh
  have hq' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hh
  have h₂ : (2 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hl
  rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat] at hq'
  have hne := mul_ne_zero (mt (ZMod.intCast_zmod_eq_zero_iff_dvd r q).mp hr) h₂
  simpa only [v,entry,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val,sub_mul,Finset.sum_sub_distrib] using (mul_eq_zero.mp hq').resolve_left hne

include hz in
/-- A scalar congruence on the product forces every row of the local unit equations. -/
theorem equations (h : q < p) (hl : 2 < q) (c : DigitData p q) (units : J p → 𝓞 K)
    (hc : ∀ i, (2 - (hz.toInteger + hz.toInteger^(p-1))) * units i =
      2 - (hz.toInteger^(i.val+2) + (hz.toInteger^(p-1))^(i.val+2)))
    (e : Word p q) (w : 𝓞 K) (r : ℤ) (hr : ¬ (q : ℤ) ∣ r)
    (hd : (q : 𝓞 K)^2 ∣ (∏ i, units i ^ (e i).val) * w^q - (r : 𝓞 K)) :
    ∀ i : J p, ∑ j, entry q c.d c.inv i j * e j = 0 := by
  have single (i : J p) : HasDigit q (sigma hz h) (units i)
      (digit c.d (hz.toInteger^(i.val+2)) - digit c.d hz.toInteger) := by
    apply digit_of_ratio c h (hq.out.odd_of_ne_two hl.ne')
      hz.toInteger_isPrimitiveRoot (sigma_gen hz h) i
    unfold parameter
    rw [← pow_mul, Nat.mul_comm (i.val+2) (p-1), pow_mul]
    exact hc i
  have word : HasDigit q (sigma hz h) (∏ i, units i ^ (e i).val) (total c hz.toInteger e) :=
    product_digit single e Finset.univ
  have power : HasDigit q (sigma hz h) (w^q) 0 := by
    simp only [HasDigit, map_pow, mul_zero, add_zero, mul_one]
    exact lift_power (frobenius_mod hz h w)
  have combined := word.mul power
  rw [add_zero] at combined
  obtain ⟨n, hn⟩ := scalar_digit hz h combined hd
  exact equations_of_total hz hl c e hr hn

include hz in
/-- The certificate proves the congruence test on all products of the given units. -/
theorem detect (h : q < p) (hl : 2 < q) (c : Certificate p q) (units : J p → 𝓞 K)
    (hc : ∀ i, (2 - (hz.toInteger + hz.toInteger^(p-1))) * units i =
      2 - (hz.toInteger^(i.val+2) + (hz.toInteger^(p-1))^(i.val+2)))
    (e : Word p q) (w : 𝓞 K) (r : ℤ) (hr : ¬ (q : ℤ) ∣ r)
    (hd : (q : 𝓞 K)^2 ∣ (∏ i, units i ^ (e i).val) * w^q - (r : 𝓞 K)) : e = 0 := by
  exact matrix_detection c e (equations hz h hl c.toDigitData units hc e w r hr hd)

/-- Real unit detection for arbitrary odd primes q < p with a matrix certificate. -/
theorem unit_detection (h : q < p) (hl : 2 < q) (c : Certificate p q) : UnitDetection q K := by
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p,rfl,hl.trans h⟩
  have hv := IsCyclotomicExtension.zeta_spec p ℚ K
  exact unit_detection_of_embed hv hl
    (detect hv h hl c _ (circular_embed hv))

#print axioms detect
#print axioms unit_detection

end
end Proofs.Beal.VariableMatrix
