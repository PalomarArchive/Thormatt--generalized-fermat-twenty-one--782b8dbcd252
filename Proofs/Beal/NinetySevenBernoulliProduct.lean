module

public import Proofs.Beal.NinetySevenCharacterValues
import Mathlib.Tactic

/-! # Exact odd primitive Bernoulli product for the exponent-97 class calculation -/

@[expose] public section
namespace Proofs.Beal.NinetySevenBernoulliProduct

open Finset DirichletCharacter
open NinetySevenCharacterValues
open NinetySevenZetaResidue (Character)
open NinetySevenClassBound (multiplier orbitUnits)
open NinetySevenCharacterIdeal (E NoInvertedFiveClasses)
open SeventeenBernoulliProduct (logFive)
open SeventeenParityValues (firstBernoulli)

/-- Lift a residue at a primitive conductor to a unit modulo 485,
filling the unused prime components with one. -/
private def liftArg (useFive usePrime : Bool) (a : ℕ) : ℕ :=
  (291 * (if useFive then a else 1) + 195 * (if usePrime then a else 1)) % 485

private theorem lift_table (b c : Bool) (a : Fin 485)
    (cop : a.val.Coprime ((if b then 5 else 1) * (if c then 97 else 1))) :
    (liftArg b c a.val).Coprime 485 ∧
    a.val ≡ liftArg b c a.val [MOD (if b then 5 else 1) * (if c then 97 else 1)] ∧
    (b = true → logFive (liftArg b c a.val) = logFive a.val) ∧
    (c = true → logNinetySeven (liftArg b c a.val) = logNinetySeven a.val) := by
  revert a b c
  decide +kernel

/-- Evaluation at the actual conductor, including a residue which fails
to be a unit at the larger level 485. -/
theorem primitive_value (χ : Character) {a : ℕ} (ha : a < 485) (hc : a.Coprime χ.conductor) :
    χ.primitiveCharacter (a : ZMod χ.conductor) = characterRoot ^ exponent (parameter χ) a := by
  let p := parameter χ
  let b := decide (p.1.val ≠ 0)
  let c := decide (p.2.val ≠ 0)
  let l := liftArg b c a
  have lev : χ.conductor = (if b then 5 else 1) * (if c then 97 else 1) := by
    simp [conductor_eq, level, b, c, p, ite_not]
  obtain ⟨cop, cong, five, prime⟩ := lift_table b c ⟨a,ha⟩ (lev ▸ hc)
  have lt : l < 485 := Nat.mod_lt _ (by decide)
  have cast : (a : ZMod χ.conductor) = l :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (lev ▸ cong)
  rw [cast]
  have induced := χ.primitiveCharacter_apply_of_isCoprime cop.isCoprime
  simp only [Int.cast_natCast] at induced
  refine induced.trans ?_
  rw [unit_value χ ((ZMod.isUnit_iff_coprime ..).mpr cop), ZMod.val_natCast_of_lt lt]
  apply congrArg (characterRoot ^ ·)
  change exponent p l = exponent p a
  unfold exponent
  have h₅ : 24*p.1.val*logFive l = 24*p.1.val*logFive a := by
    by_cases h : p.1.val = 0
    · simp [h]
    · rw [show logFive l = _ from five (by simp [b,h])]
  have h₉₇ : p.2.val*logNinetySeven l = p.2.val*logNinetySeven a := by
    by_cases h : p.2.val = 0
    · simp [h]
    · rw [show logNinetySeven l = _ from prime (by simp [c,h])]
  rw [h₅,h₉₇]

private abbrev Coeff : ℕ → Type
  | 0 => ℤ × ℤ
  | n+1 => Coeff n × Coeff n

private def coeffDecEq (n : ℕ) : DecidableEq (Coeff n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq (ℤ × ℤ))
  | succ n ih => letI := ih; exact inferInstanceAs (DecidableEq (Coeff n × Coeff n))

private instance : DecidableEq (Coeff 4) := coeffDecEq 4

private def constant : (n : ℕ) → ℤ → Coeff n
  | 0, a => (a,0)
  | n+1, a => (constant n a, constant n 0)

private def add : (n : ℕ) → Coeff n → Coeff n → Coeff n
  | 0, a, b => (a.1 + b.1, a.2 + b.2)
  | n+1, a, b => (add n a.1 b.1, add n a.2 b.2)

/-- Multiply by the current root. At the bottom t²=t−1. At the
next level a pair represents A(t²)+tB(t²). -/
private def shift : (n : ℕ) → Coeff n → Coeff n
  | 0, a => (-a.2, a.1+a.2)
  | n+1, a => (shift n a.2, a.1)

private def multiply : (n : ℕ) → Coeff n → Coeff n → Coeff n
  | 0, a, b => (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1+a.2*b.2)
  | n+1, a, b =>
    (add n (multiply n a.1 b.1) (shift n (multiply n a.2 b.2)),
     add n (multiply n a.1 b.2) (multiply n a.2 b.1))

/-- Add a single monomial to the accumulator. Only one half of the
coefficient tree changes at each square-root level. -/
private def insertTerm : (n : ℕ) → ℤ → ℕ → Coeff n → Coeff n
  | 0, a, e, v =>
    let r := e % 6
    if r = 0 then (v.1+a,v.2)
    else if r = 1 then (v.1,v.2+a)
    else if r = 2 then (v.1-a,v.2+a)
    else if r = 3 then (v.1-a,v.2)
    else if r = 4 then (v.1,v.2-a)
    else (v.1+a,v.2-a)
  | n+1, a, e, v =>
    if e%2 = 0 then (insertTerm n a (e/2) v.1, v.2)
    else (v.1, insertTerm n a (e/2) v.2)

private noncomputable def value : (n : ℕ) → ℂ → Coeff n → ℂ
  | 0, t, v => (v.1:ℂ) + t*v.2
  | n+1, t, v => value n (t^2) v.1 + t * value n (t^2) v.2

private def relation : ℕ → ℂ → Prop
  | 0, t => t^2 = t-1
  | n+1, t => relation n (t^2)

private theorem eval_constant (n : ℕ) (t : ℂ) (a : ℤ) :
    value n t (constant n a) = a := by
  induction n generalizing t a with
  | zero => simp [constant,value]
  | succ n ih => simp [constant,value,ih]

private theorem eval_add (n : ℕ) (t : ℂ) (a b : Coeff n) :
    value n t (add n a b) = value n t a + value n t b := by
  induction n generalizing t with
  | zero => simp [value,add]; ring
  | succ n ih => simp only [value,add,ih]; ring

private theorem eval_shift (n : ℕ) (t : ℂ) (h : relation n t) (a : Coeff n) :
    value n t (shift n a) = t * value n t a := by
  induction n generalizing t with
  | zero =>
    change t^2=t-1 at h
    simp only [value,shift,Int.cast_neg,Int.cast_add]
    linear_combination -(a.2:ℂ)*h
  | succ n ih =>
    change relation n (t^2) at h
    simp only [value,shift,ih _ h]
    ring

private theorem eval_multiply (n : ℕ) (t : ℂ) (h : relation n t) (a b : Coeff n) :
    value n t (multiply n a b) = value n t a * value n t b := by
  induction n generalizing t with
  | zero =>
    change t^2=t-1 at h
    simp only [value,multiply,Int.cast_sub,Int.cast_mul,Int.cast_add]
    linear_combination -(a.2:ℂ)*(b.2:ℂ)*h
  | succ n ih =>
    change relation n (t^2) at h
    simp only [value,multiply,eval_add,eval_shift _ _ h,ih _ h]
    ring

private theorem eval_insert (n : ℕ) (t : ℂ) (h : relation n t) (a : ℤ) (e : ℕ) (v : Coeff n) :
    value n t (insertTerm n a e v) = value n t v + a*t^e := by
  induction n generalizing t e with
  | zero =>
    change t^2=t-1 at h
    have cube : t^3 = -1 := by linear_combination (t+1)*h
    have six : t^6=1 := by rw [show 6=3*2 by decide,pow_mul,cube]; norm_num
    have periodic : t^e = t^(e%6) := calc
      _ = t^(e%6 + 6*(e/6)) := congrArg (t^·) (Nat.mod_add_div e 6).symm
      _ = _ := by rw [pow_add,pow_mul,six,one_pow,mul_one]
    have four : t^4 = -t := by rw [show 4=3+1 by decide,pow_succ,cube]; ring
    have five : t^5 = 1-t := by rw [show 5=4+1 by decide,pow_succ,four]; linear_combination -h
    rw [periodic]
    have bound := Nat.mod_lt e (by decide : 0<6)
    simp only [insertTerm,value]
    generalize e%6=k at *
    interval_cases k <;> norm_num [h,cube,four,five] <;> ring
  | succ n ih =>
    change relation n (t^2) at h
    have step := Nat.mod_add_div e 2
    by_cases even : e%2=0
    · have pow : (t^2)^(e/2)=t^e := by rw [←pow_mul]; congr 1; omega
      rw [insertTerm, ite_eq_left even]
      simp only [value,ih _ h,pow]; ring
    · have pow : t*(t^2)^(e/2)=t^e := by rw [←pow_mul,←pow_succ']; congr 1; omega
      rw [insertTerm, ite_eq_right even]
      simp only [value,ih _ h]
      rw [←pow]; ring

private theorem root_relation : relation 4 characterRoot := by
  have ne : characterRoot^16 ≠ -1 := by
    intro h
    have eq : characterRoot^32=1 := by rw [show 32=16*2 by decide,pow_mul,h]; norm_num
    exact (by decide : ¬96 ∣ 32) (root_order.dvd_of_pow_eq_one _ eq)
  have factor : (characterRoot^16+1)*((characterRoot^16)^2-characterRoot^16+1)=0 := by
    linear_combination half_power
  have h := (mul_eq_zero.mp factor).resolve_left (by intro q; apply ne; linear_combination q)
  simp only [relation]
  ring_nf at h ⊢
  linear_combination h


private abbrev Index := Fin 192

private def pair (i : Index) : Parameter :=
  (⟨i.val / 48, by omega⟩, ⟨2*(i.val%48)+1-((i.val/48)%2), by omega⟩)

private theorem pair_odd (i : Index) : ((pair i).1.val+(pair i).2.val)%2=1 := by
  exact (show ∀ i : Index, ((pair i).1.val+(pair i).2.val)%2=1 by decide +kernel) i

private theorem pair_injective : Function.Injective pair := by unfold Function.Injective; decide +kernel

private theorem pair_surjective (p : Parameter) (h : (p.1.val+p.2.val)%2=1) : ∃ i, pair i=p := by
  revert p
  decide +kernel

private def sumCoeffs (p : Parameter) : List ℕ → Coeff 4
  | [] => constant 4 0
  | a :: rest =>
    if a.Coprime (level p) then insertTerm 4 a (exponent p a) (sumCoeffs p rest)
    else sumCoeffs p rest

private def numerator (i : Index) := sumCoeffs (pair i) (List.range (level (pair i)))

private theorem eval_sum (p : Parameter) (l : List ℕ) :
    value 4 characterRoot (sumCoeffs p l) =
      (l.map fun a => if a.Coprime (level p) then (a:ℂ)*characterRoot^(exponent p a) else 0).sum := by
  induction l with
  | nil => simp [sumCoeffs,eval_constant]
  | cons a l ih =>
    rw [sumCoeffs, List.map_cons, List.sum_cons]
    by_cases cop : a.Coprime (level p)
    · rw [ite_eq_left cop, ite_eq_left cop, eval_insert _ _ root_relation, ih, add_comm, Int.cast_natCast]
    · rw [ite_eq_right cop, ite_eq_right cop, zero_add, ih]

private noncomputable def oddCharacter (i : Index) : Character := parameter.symm (pair i)

private theorem as_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    firstBernoulli χ = (∑ a ∈ range N, (a : ℂ)*χ (a : ZMod N)) / N := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N =>
    rw [firstBernoulli,←Fin.sum_univ_eq_sum_range]
    congr 1
    apply sum_congr rfl
    intro j _
    change (j.val : ℂ) * χ j = (j.val : ℂ) * χ ((j.val : ℕ) : ZMod (N+1))
    rw [ZMod.natCast_zmod_val]

private theorem bernoulli_value (i : Index) :
    primitiveBernoulli (oddCharacter i) =
      value 4 characterRoot (numerator i) / (level (pair i) : ℂ) := by
  let χ := oddCharacter i
  have coord : parameter χ = pair i := parameter.apply_symm_apply _
  have lev : χ.conductor = level (pair i) := (conductor_eq χ).trans (congrArg level coord)
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  change firstBernoulli χ.primitiveCharacter = _
  rw [as_range,numerator,eval_sum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,←lev]
  congr 1
  apply sum_congr rfl
  intro a ha
  by_cases cop : a.Coprime χ.conductor
  · rw [ite_eq_left cop, primitive_value χ ((mem_range.mp ha).trans_le
      (Nat.le_of_dvd (by decide : 0<485) χ.conductor_dvd_level)) cop, coord]
  · rw [ite_eq_right cop,χ.primitiveCharacter.map_nonunit
      (fun u => cop ((ZMod.isUnit_iff_coprime ..).mp u)),mul_zero]

private def prodCoeffs : List Index → Coeff 4
  | [] => constant 4 1
  | i :: rest => multiply 4 (numerator i) (prodCoeffs rest)

private def denominator (l : List Index) : ℕ := (l.map (fun i => level (pair i))).prod

private theorem eval_prod (l : List Index) :
    (l.map fun i => primitiveBernoulli (oddCharacter i)).prod =
      value 4 characterRoot (prodCoeffs l) / (denominator l : ℂ) := by
  induction l with
  | nil => simp [denominator,prodCoeffs,eval_constant]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,bernoulli_value,ih,prodCoeffs,eval_multiply _ _ root_relation]
    simp only [denominator,List.map_cons,List.prod_cons,Nat.cast_mul]
    ring



private def allIndices := List.finRange 192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3200000 in
private theorem product_certificate :
    multiply 4 (constant 4 1940) (prodCoeffs allIndices) =
      constant 4 ((2:ℤ)^192 * (multiplier:ℤ) * (denominator allIndices:ℤ)) := by
  decide +kernel

/-- The signed product uses the character at its primitive conductor. -/
theorem actual_product :
    (∏ χ ∈ oddChars, primitiveBernoulli χ) = 2^192 * (multiplier : ℂ) / 1940 := by
  classical
  have indexed : (allIndices.map fun i => primitiveBernoulli (oddCharacter i)).prod =
      ∏ χ ∈ oddChars, primitiveBernoulli χ := by
    rw [allIndices, ← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    apply prod_bij (fun i _ => oddCharacter i)
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _, (odd_iff _).mpr (by simpa [oddCharacter] using pair_odd i)⟩
    · intro i _ k _ h
      exact pair_injective (parameter.symm.injective h)
    · intro χ h
      obtain ⟨i,hi⟩ := pair_surjective (parameter χ) ((odd_iff _).mp (mem_filter.mp h).2)
      exact ⟨i,mem_univ _,parameter.injective (by simpa [oddCharacter] using hi)⟩
    · intro i _; rfl
  have numeric := congrArg (value 4 characterRoot) product_certificate
  rw [eval_multiply 4 _ root_relation, eval_constant, eval_constant] at numeric
  push_cast at numeric
  rw [←indexed, eval_prod]
  have hd : denominator allIndices ≠ 0 := by decide +kernel
  apply (div_eq_div_iff (by exact_mod_cast hd) (by norm_num : (1940:ℂ)≠0)).mpr
  linear_combination numeric

theorem odd_product :
    (∏ χ ∈ oddChars, ‖primitiveBernoulli χ‖) = 2^192 * (multiplier : ℝ) / 1940 := by
  rw [←norm_prod,actual_product]
  simp [norm_pow]

/-- The analytic route to the exponent-97 class input now needs only
the even log product in terms of the orbit-unit lattice. -/
theorem criterion_of_even_product
    (even : (∏ χ ∈ evenChars, ‖primitiveLog χ‖) =
      2 * NumberField.Units.regulator E * (orbitUnits.index : ℝ)) :
    NoInvertedFiveClasses :=
  criterion_of_parity_products odd_product even

end Proofs.Beal.NinetySevenBernoulliProduct
