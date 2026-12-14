module

public import Proofs.Beal.VariableLocalMatrix
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! # Certificates for full rank of the local relative units

For each odd m there is a single vector in the cyclic group ring of
order p. Its difference under a shift by q must equal the numerator of
the signed logarithmic derivative. The multiplicative translates of this
vector have an explicit left inverse in the prime field. When q has
full order modulo p, evaluation at any primitive pth root loses only the
constant vector. A Vandermonde argument separates the remaining index.
-/

@[expose] public section
namespace Proofs.Beal.VariableLocalRank
open Polynomial VariableLocalMatrix VariableOrbit
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

abbrev Half (p : ℕ) := Fin (p/2)

variable {p q : ℕ}

private theorem separate [hq : Fact q.Prime] (odd : Odd q) (v : Half q → ZMod q)
    (h : ∀ m : ℕ, Odd m → m+2 ≤ q → ∑ b, v b * ((b.val+1:ℕ):ZMod q)^m = 0) :
    v = 0 := by
  let t := fun i : Half q => ((i.val+1:ℕ):ZMod q)
  have bound (i : Half q) : i.val+1 < q := by
    have := hq.out.two_le
    omega
  have ne (i : Half q) : t i ≠ 0 := by
    change ((i.val+1:ℕ) : ZMod q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (bound i)
  have inj : Function.Injective (fun i => t i ^ 2) := by
    intro i j eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with he|he
    · have := congrArg ZMod.val he
      simp only [t, ZMod.val_natCast, Nat.mod_eq_of_lt (bound i),
        Nat.mod_eq_of_lt (bound j)] at this
      exact Fin.ext (Nat.succ.inj this)
    · have zero : t i + t j = 0 := eq_neg_iff_add_eq_zero.mp he
      simp only [t, ←Nat.cast_add, ZMod.natCast_eq_zero_iff] at zero
      obtain ⟨k,hk⟩ := odd
      have := Nat.le_of_dvd (by omega) zero
      omega
  let M := Matrix.vandermonde (fun i => t i ^ 2)
  have det : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr inj
  have zero : Matrix.vecMul (fun i => v i * t i) M = 0 := by
    funext j
    have bound' : (2*j.val+1)+2 ≤ q := by obtain ⟨k,hk⟩ := odd; omega
    change ∑ i, v i * t i * (t i ^ 2)^j.val = 0
    simpa only [t, pow_succ' _ (2*j.val), pow_mul, mul_assoc] using h (2*j.val+1) ⟨j.val,rfl⟩ bound'
  have hz := Matrix.eq_zero_of_vecMul_eq_zero det zero
  funext i
  exact (mul_eq_zero.mp (congrFun hz i)).resolve_right (ne i)

def index (i : Half p) : Fin p := ⟨i.val+1, by omega⟩

def spike (q : ℕ) (s r : Fin p) : ZMod q := if r = s then 1 else 0

def numerator [NeZero p] (q m : ℕ) (r : Fin p) : ZMod q :=
  -∑ k ∈ Finset.range q, ((k+1:ℕ):ZMod q)^(m-1) *
    (spike q (Fin.ofNat p (k+1)) r + spike q (Fin.ofNat p (q-(k+1))) r)

def entry [NeZero p] (d : Fin p → ZMod q) (inv : Half p → Fin p)
    (i j : Half p) := d (index i * inv j) - d 0

/-- Three checks for one derivative order. -/
structure Layer (p q m : ℕ) [NeZero p] where
  d : Fin p → ZMod q
  inv : Half p → Fin p
  dual : Half p → Half p → ZMod q
  difference : ∀ r, d r - d (r - Fin.ofNat p q) = numerator q m r
  inverse : ∀ i, index i * inv i = 1
  left : ∀ i j, ∑ k, dual i k * entry d inv k j = if i = j then 1 else 0

variable {K : Type*} [Field K] [Algebra (ZMod q) K] {z : K}

private def value (z : K) (v : Fin p → ZMod q) : K :=
  ∑ r, algebraMap (ZMod q) K (v r) * z^r.val

private theorem value_spike (q : ℕ) [Algebra (ZMod q) K] [NeZero p]
    (hz : IsPrimitiveRoot z p) (n : ℕ) :
    value z (spike q (Fin.ofNat p n)) = z^n := by
  have eq : z^(Fin.ofNat p n).val = z^n := by
    rw [←pow_mod_orderOf z n, ←hz.eq_orderOf]
    rfl
  simp [value, spike, apply_ite, ite_mul]
  exact eq

private theorem value_step [NeZero p] (hz : IsPrimitiveRoot z p) (d : Fin p → ZMod q) :
    value z (fun r => d r - d (r - Fin.ofNat p q)) = (1-z^q) * value z d := by
  simp only [value, map_sub, sub_mul, Finset.sum_sub_distrib, one_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight (Fin.ofNat p q))
  intro r
  have hpow : z ^ (r-Fin.ofNat p q).val * z^q = z^r.val := by
    have eq : z^q = z^(Fin.ofNat p q).val := by
      rw [←pow_mod_orderOf z q, ←hz.eq_orderOf]
      rfl
    rw [eq, ← pow_add, ← pow_mod_orderOf, ← hz.eq_orderOf]
    change z ^ ((r-Fin.ofNat p q+Fin.ofNat p q : Fin p).val) = _
    rw [sub_add_cancel]
  change _ = z^q * (algebraMap (ZMod q) K (d (r-Fin.ofNat p q)) * z^(r-Fin.ofNat p q).val)
  rw [← hpow]
  ring

private theorem value_numerator [NeZero p] (hz : IsPrimitiveRoot z p) (m : ℕ) :
    value z (numerator (p:=p) q m) =
      -(∑ k ∈ Finset.range q, ((k+1:ℕ):K)^(m-1) * z^(k+1)) -
      z^q * ∑ k ∈ Finset.range q, ((k+1:ℕ):K)^(m-1) * (z⁻¹)^(k+1) := by
  simp only [value, numerator, map_neg, neg_mul, map_sum, Finset.sum_mul,
    Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, ← neg_add', ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [map_mul, map_pow, map_natCast, map_add, mul_assoc, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have step := value_spike q hz (k+1)
  have back := value_spike q hz (q-(k+1))
  unfold value at step back
  rw [step, back, pow_sub₀ _ (hz.ne_zero (NeZero.ne p)) (show k+1 ≤ q from Finset.mem_range.mp hk),
    ← inv_pow]
  ring
variable [Fact q.Prime]

private theorem coordinates_aux {n : ℕ} (hz : IsPrimitiveRoot z (n+1)) (hn : 0 < n)
    (deg : (minpoly (ZMod q) z).natDegree = n)
    (v : Fin (n+1) → ZMod q) (h : value z v = 0) (i : Fin (n+1)) :
    v i = v (Fin.last n) := by
  have g : value z (fun _ : Fin (n+1) => v (Fin.last n)) = 0 := by
    have sum : ∑ r : Fin (n+1), z^r.val = 0 := by
      simpa [Fin.sum_univ_eq_sum_range] using hz.geom_sum_eq_zero (by omega : 1 < n+1)
    rw [value, ← Finset.mul_sum, sum, mul_zero]
  have li := linearIndependent_pow (K := ZMod q) z
  rw [deg] at li
  have hs : ∑ j : Fin n, (v j.castSucc - v (Fin.last n)) • z^j.val = 0 := by
    have zero : value z (fun r => v r - v (Fin.last n)) = 0 := by
      simp only [value, map_sub, sub_mul, Finset.sum_sub_distrib] at h g ⊢
      rw [h,g,sub_zero]
    rw [value, Fin.sum_univ_castSucc] at zero
    simpa only [sub_self, map_zero, zero_mul, add_zero, Algebra.smul_def, Fin.val_castSucc] using zero
  refine Fin.lastCases rfl (fun i => ?_) i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp li _ hs i)

variable [hp : Fact p.Prime]
private theorem coordinates (hz : IsPrimitiveRoot z p) (cop : q.Coprime p)
    (irred : Irreducible (cyclotomic p (ZMod q))) (v : Fin p → ZMod q)
    (h : value z v = 0) (i : Fin p) : v i = v 0 := by
  let : NeZero (p : ZMod q) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp cop⟩
  have deg : (minpoly (ZMod q) z).natDegree = p-1 := by
    rw [← hz.minpoly_eq_cyclotomic_of_irreducible irred, natDegree_cyclotomic,
      Nat.totient_prime hp.out]
  have two := hp.out.two_le
  cases p with
  | zero => omega
  | succ n =>
    have aux := coordinates_aux hz (by omega) deg v h
    exact (aux i).trans (aux 0).symm

variable {m : ℕ} (l : Layer p q m)

omit [Fact q.Prime] in
private theorem value_d (hz : IsPrimitiveRoot z p) (cop : q.Coprime p) :
    value z l.d = D q m z - D q m z⁻¹ := by
  have h := congrArg (value z) (funext l.difference)
  rw [value_step hz, value_numerator hz] at h
  have nz := hz.ne_zero hp.out.ne_zero
  have nq : 1-z^q ≠ 0 := sub_ne_zero.mpr ((hz.pow_of_coprime q cop).ne_one hp.out.one_lt).symm
  have eq : 1-(z⁻¹)^q = -(1-z^q)/z^q := by rw [inv_pow]; field_simp; ring
  apply mul_left_cancel₀ nq
  rw [h, D, D, eq, div_div_eq_mul_div]
  field_simp

private def column (i : Half p) (r : Fin p) : ZMod q := l.d (r * l.inv i)

omit [Fact q.Prime] in
private theorem column_value (hz : IsPrimitiveRoot z p) (cop : q.Coprime p)
    (i : Half p) : value z (column l i) =
      D q m (z^(i.val+1)) - D q m ((z^(i.val+1))⁻¹) := by
  rw [← value_d l (hz.pow_of_coprime _ (exponent_coprime hp.out i)) cop]
  let perm : Fin p ≃ Fin p :=
    ⟨fun r => r * l.inv i, fun r => r * index i,
      fun r => by simp only [mul_assoc, mul_comm (l.inv i), l.inverse, mul_one],
      fun r => by simp only [mul_assoc, l.inverse, mul_one]⟩
  apply Fintype.sum_equiv perm
  intro r
  change _ = algebraMap (ZMod q) K (l.d (r * l.inv i)) * (z^(index i).val)^(r * l.inv i).val
  rw [← pow_mul, ← pow_mod_orderOf z ((index i).val * (r * l.inv i).val), ← hz.eq_orderOf]
  have hindex : index i * (r * l.inv i) = r := by rw [mul_left_comm, l.inverse, mul_one]
  rw [show ((index i).val * (r * l.inv i).val)%p = r.val from congrArg Fin.val hindex]
  rfl

include l in
theorem layer_independent (hz : IsPrimitiveRoot z p) (cop : q.Coprime p)
    (irred : Irreducible (cyclotomic p (ZMod q))) (e : Half p → ZMod q)
    (h : ∑ a, algebraMap (ZMod q) K (e a) *
      (D q m (z^(a.val+1)) - D q m ((z^(a.val+1))⁻¹)) = 0) : e = 0 := by
  let v : Fin p → ZMod q := fun r => ∑ j, column l j r * e j
  have hv : value z v = 0 := by
    rw [← h]
    simp_rw [← column_value l hz cop]
    simp only [value, v, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    ring
  let M : Matrix (Half p) (Half p) (ZMod q) := Matrix.of (entry l.d l.inv)
  let A : Matrix (Half p) (Half p) (ZMod q) := Matrix.of l.dual
  have left : A*M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact l.left i j
  apply matrix_kernel M A left e
  intro i
  simpa only [M, Matrix.of_apply, v, column, entry, zero_mul, sub_mul,
    Finset.sum_sub_distrib, sub_eq_zero] using coordinates hz cop irred v hv (index i)
/-- A full-order Frobenius and one certificate per odd derivative suffice. -/
theorem full_rank (hz : IsPrimitiveRoot z p) (cop : q.Coprime p) (odd : Odd q)
    (ord : orderOf (ZMod.unitOfCoprime q cop) = p-1)
    (layers : ∀ m : ℕ, Odd m → m+2 ≤ q → Nonempty (Layer p q m)) :
    FullRank p q z := by
  have irred : Irreducible (cyclotomic p (ZMod q)) := by
    apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree
      ((Fact.out : q.Prime).coprime_iff_not_dvd.mp cop) (dvd_refl _)
    rw [natDegree_cyclotomic, Nat.totient_prime hp.out]
    exact ord.symm
  intro e h
  funext i
  apply congrFun (separate odd (fun b => e (i.1,b)) ?_) i.2
  intro m hm bnd
  let v := fun a : Half p => ∑ b : Half q, e (a,b) * ((b.val+1 : ℕ) : ZMod q)^m
  obtain ⟨cert⟩ := layers m hm bnd
  have hv : v = 0 := by
    apply layer_independent cert hz cop irred
    simpa only [v, map_sum, map_mul, map_pow, map_natCast, Finset.sum_mul, row,
      Fintype.sum_prod_type] using h m hm bnd
  exact congrFun hv i.1

section Packed

/-- Least significant digit first, matrices in row order. -/
def digit (q t n : ℕ) : ZMod q := ((t / q^n % q : ℕ) : ZMod q)

def digits (q t : ℕ) (r : Fin p) : ZMod q := digit q t r.val

def inverses [NeZero p] (t : ℕ) (i : Half p) := Fin.ofNat p (t / p^i.val)

def dual (q t : ℕ) (i j : Half p) := digit q t (p/2*i.val+j.val)

theorem packed (p q m d inv t : ℕ) [NeZero p]
    (diff : ∀ r : Fin p, digits q d r - digits q d (r - Fin.ofNat p q) = numerator q m r)
    (inv_eq : ∀ i : Half p, index i * inverses inv i = 1)
    (left : ∀ i j : Half p, ∑ k, dual q t i k * entry (digits q d) (inverses inv) k j =
      if i = j then 1 else 0) : Nonempty (Layer p q m) :=
  ⟨⟨digits q d, inverses inv, dual q t, diff, inv_eq, left⟩⟩
end Packed

section Seventeen

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private theorem seventeen_layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 7) :
    Nonempty (Layer 17 7 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 := by obtain ⟨k,h⟩ := hm; omega
  rcases this with rfl|rfl|rfl
  · apply packed 17 7 1 180028191720475 6280677915
      86872584583046035571941277212792923370607272352727313 <;> decide +kernel
  · apply packed 17 7 3 204538881313949 6280677915
      684406541488015636722888871435175007118183873746927076 <;> decide +kernel
  · apply packed 17 7 5 118797934971695 6280677915
      1023302468276416521872160217501296808437223557517778956 <;> decide +kernel

/-- The 24 relative factors at conductor 119 pass the residue test. -/
theorem seventeen [Algebra (ZMod 7) K] (hz : IsPrimitiveRoot z 17) :
    FullRank 17 7 z := by
  refine full_rank hz (by decide) (by decide) ?_ seventeen_layers
  exact (orderOf_eq_iff (by decide : 0 < 17-1)).mpr (by decide +kernel)

end Seventeen

#print axioms layer_independent
#print axioms full_rank
#print axioms packed
#print axioms seventeen

end
end Proofs.Beal.VariableLocalRank
