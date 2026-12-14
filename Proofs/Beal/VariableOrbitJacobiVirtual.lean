module

public import Proofs.Beal.VariableOrbitJacobiPrimes
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic

/-! # Ideal-power criterion for products with disjoint opposite supports

At a prime above the auxiliary prime, each Jacobi value contributes
either zero or the full valuation of the auxiliary prime. Divisibility
of the weighted sums suffices even before multiplying by that valuation.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiVirtual
open NumberField VariableOrbitUnits VariableOrbitJacobi VariableOrbitJacobiPrimes
open UniqueFactorizationMonoid
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500

variable {N : ℕ} [NeZero N]

open scoped Classical in
def v (Q : Ideal (O N)) (x : O N) : ℕ := (normalizedFactors (Ideal.span {x} : Ideal (O N))).count Q

theorem v_mul (Q : Ideal (O N)) {x y : O N} (hx : x ≠ 0) (hy : y ≠ 0) :
    v Q (x*y) = v Q x + v Q y := by
  unfold v
  rw [←Ideal.span_singleton_mul_span_singleton, normalizedFactors_mul
    (mt Ideal.span_singleton_eq_bot.mp hx) (mt Ideal.span_singleton_eq_bot.mp hy),
    Multiset.count_add]

theorem v_pow (Q : Ideal (O N)) (x : O N) (n : ℕ) :
    v Q (x^n) = n * v Q x := by
  induction n with
  | zero => simp [v,Ideal.span_singleton_one, ← Ideal.one_eq_top]
  | succ n ih =>
      by_cases hx : x = 0
      · have hz : v Q 0 = 0 := by
          unfold v
          rw [show (Ideal.span {0} : Ideal (O N)) = 0 from Ideal.span_singleton_eq_bot.mpr rfl,
            normalizedFactors_zero, Multiset.count_zero]
        rw [hx,zero_pow (Nat.succ_ne_zero n),hz,mul_zero]
      rw [pow_succ,v_mul Q (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

theorem v_prod (Q : Ideal (O N)) (f : ZMod N → O N) (s : Finset (ZMod N))
    (hs : ∏ i ∈ s, f i ≠ 0) : v Q (∏ i ∈ s, f i) = ∑ i ∈ s, v Q (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using v_pow Q 1 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hs ⊢
    rw [v_mul Q (left_ne_zero_of_mul hs) (right_ne_zero_of_mul hs),
      ih (right_ne_zero_of_mul hs),Finset.sum_insert ha]

theorem v_away {Q : Ideal (O N)} {x : O N} (hx : x ∉ Q) : v Q x = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro h
  apply hx
  rw [←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le]
  exact dvd_of_mem_normalizedFactors h

variable {B ℓ q : ℕ} [hl : Fact ℓ.Prime]
    (coeff weight : ZMod N → ℕ) (support : ZMod N → Prop) [DecidablePred support]
    (hN : 1<N)
    (correlation : ∀ d : ZMod N,
      (∑ i : ZMod N, coeff (d+i) * coeff i) = B + if d = 0 then ℓ else 0)
    (cop : ∀ i, weight i ≠ 0 → i.val.Coprime N)
    {root : ZMod ℓ} (prim : IsPrimitiveRoot root N) (hn : (N : ZMod ℓ) ≠ 0)
    (table : ∀ a : ZMod N, a.val.Coprime N → (J coeff (root^a.val) = 0 ↔ support a))
    (opposite : ∀ i : ZMod N, i.val.Coprime N →
      (-i).val.Coprime N ∧ (support i → ¬ support (-i)))
    (half : ∀ a : ZMod N, a.val.Coprime N →
       q ∣ ∑ i : ZMod N, if support (a*i) then weight i else 0)

include hN correlation

omit [Fact ℓ.Prime] in
theorem reverse (i : ZMod N) (hi : i.val.Coprime N) :
    J coeff (gen N^i.val) * J coeff (gen N^(-i).val) = (ℓ:O N) := by
  refine pair coeff hN correlation ((primitive N).pow_of_coprime _ hi) ?_
  rw [←pow_add,pow_eq_pow_mod _ (primitive N).pow_eq_one,←ZMod.val_add,add_neg_cancel,
    ZMod.val_zero,pow_zero]

include cop prim hn table opposite half
variable [IsCMField (E N)]

theorem divisible (Q : Ideal (O N)) [Q.IsPrime] (hQ : (ℓ:O N) ∈ Q) :
    q ∣ v Q (A coeff weight) := by
  obtain ⟨a,ha,red⟩ := lookup_at coeff support prim hn table Q hQ
  have nz := nonzero coeff weight hN correlation cop hl.out.ne_zero
  have he : v Q (A coeff weight) =
      (∑ i : ZMod N, if support (a*i) then weight i else 0) * v Q ℓ := by
    rw [A,v_prod Q _ _ nz,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [v_pow]
    by_cases hw : weight i = 0
    · simp [hw]
    have hi := cop i hw
    split_ifs with h
    · have hneg : J coeff (gen N^(-i).val) ∉ Q := by
        rw [red (-i) (opposite i hi).1,mul_neg]
        apply (opposite (a*i) _).2 h
        rw [ZMod.val_mul,ZMod.coprime_mod_iff_coprime]
        exact ha.mul_left hi
      have nzp : J coeff (gen N^i.val) * J coeff (gen N^(-i).val) ≠ 0 := by
        rw [reverse coeff hN correlation i hi]
        exact Nat.cast_ne_zero.mpr hl.out.ne_zero
      rw [←reverse coeff hN correlation i hi,
        v_mul Q (left_ne_zero_of_mul nzp) (right_ne_zero_of_mul nzp),v_away hneg,add_zero]
    · rw [v_away ((red i hi).not.mpr h),mul_zero,zero_mul]
  rw [he]
  exact dvd_mul_of_dvd_left (half a ha) _

theorem ideal_power : ∃ I : Ideal (O N), Ideal.span {A coeff weight} = I^q := by
  classical
  let s := normalizedFactors (Ideal.span {A coeff weight} : Ideal (O N))
  refine ⟨∏ Q ∈ s.toFinset, Q^(v Q (A coeff weight) / q), ?_⟩
  rw [←Finset.prod_pow]
  have nz := nonzero coeff weight hN correlation cop hl.out.ne_zero
  have eq : s.prod = Ideal.span {A coeff weight} :=
    associated_iff_eq.mp (prod_normalizedFactors (mt Ideal.span_singleton_eq_bot.mp nz))
  calc
    _ = ∏ Q ∈ s.toFinset, Q^(s.count Q) := by
      simpa only [id_eq,Multiset.map_id',eq] using Finset.prod_multiset_map_count s id
    _ = _ := by
      refine Finset.prod_congr rfl fun Q hQ => ?_
      have hm := Multiset.mem_toFinset.mp hQ
      have h := Ideal.isPrime_of_prime (prime_of_normalized_factor Q hm)
      have hp : A coeff weight ∈ Q := by
        rw [←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le]
        exact dvd_of_mem_normalizedFactors hm
      have ht : (ℓ:O N)^(∑ i, weight i) ∈ Q := by
        rw [←anti coeff weight hN correlation cop]
        exact Q.mul_mem_right _ hp
      have hq := divisible coeff weight support hN correlation cop prim hn table opposite half Q
        (h.mem_of_pow_mem _ ht)
      rw [←pow_mul,Nat.div_mul_cancel hq]
      rfl

#print axioms divisible
#print axioms ideal_power
end
end Proofs.Beal.VariableOrbitJacobiVirtual
