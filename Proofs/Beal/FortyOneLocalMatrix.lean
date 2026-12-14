module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Tactic

/-! # Three local derivatives for the conductor-287 circular units

In characteristic seven, the logarithmic derivatives of orders one, three
and five detect all sixty exponents. Cyclic differences of coefficients
verify the numerators after clearing the denominators. Three inverse
matrices certify independence in the residue field, and the remaining
three by three matrix separates the powers of the seventh root of unity.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneLocalMatrix
open Polynomial
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

/-- The first five logarithmic derivatives of 1 − u exp(T) at zero.
Only orders one, three and five occur in the final test. -/
def D {K : Type*} [Field K] (m : ℕ) (u : K) : K :=
  match m with
  | 1 => -u / (1-u)
  | 2 => -u / (1-u)^2
  | 3 => -u*(1+u) / (1-u)^3
  | 4 => -u*(1+4*u+u^2) / (1-u)^4
  | 5 => -u*(1+11*u+11*u^2+u^3) / (1-u)^5
  | _ => 0

private abbrev F := ZMod 7
private abbrev G := Fin 41
private abbrev J := Fin 20
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : NeZero ((41 : ℕ) : F) := ⟨by decide⟩

-- Coefficients for the difference D_m(z) − D_m(z⁻¹) in the cyclic
-- group ring. The least significant base-seven digit is the constant.
private def digits (m : ℕ) (r : G) : F :=
  let t : ℕ := if m = 1 then 23698222643649902527211147048462795
    else if m = 3 then 15549768561671287265466736426494912
    else 18222716499966760929107676112358976
  ((t / 7^r.val % 7 : ℕ) : F)

private def delta (v : G → F) (r : G) := v (r-1) - v r
private def spike (s r : G) : F := if r = s then 1 else 0

-- The omitted multiples of the geometric sum are 5, 3 and 1.
private theorem first : delta (digits 1) = fun r => spike 0 r + spike 1 r - 5 := by
  funext r
  revert r
  decide +kernel

private theorem third : delta (delta (delta (digits 3))) =
    fun r => 2 * (spike 1 r + spike 2 r) - 3 := by
  funext r
  revert r
  decide +kernel

private theorem fifth : delta (delta (delta (delta (delta (digits 5))))) =
    fun r => 2 * (spike 1 r + 11 * spike 2 r + 11 * spike 3 r + spike 4 r) - 1 := by
  funext r
  revert r
  decide +kernel

private def index (i : J) : G := ⟨i.val+1, by omega⟩
private def inverse (i : J) : G := Fin.ofNat 41 (172816140068046379951414901115685 / 41^i.val)
private theorem inverse_spec : ∀ i, index i * inverse i = 1 := by decide +kernel

private def column (m : ℕ) (j : J) (r : G) : F := digits m (r * inverse j)

-- Subtract the coefficient at z⁴⁰ to reduce modulo Φ₄₁.
private def entry (m : ℕ) (i j : J) : F := column m j (index i) - column m j 40

-- Row-major left inverses in base seven, one for each derivative.
private def dual (m : ℕ) (i j : J) : F :=
  let t : ℕ := if m = 1 then
      14204609032049718017029499978857035223213618774570690233578059900474641049405351287641684951690140308623287066608128606019236146875845462202991317400403823281927168355443465052380331102363017769526657639656334378440724098172040446845959884811010512370750612683276249922143548679000547849620232771592134513587011035632864817096531849607019
    else if m = 3 then
      75442094321062571384578904615558459252017727395233741269852354629727538431872419627323479058148299805629129566515222977116251605028903105986805568306143908140822383434635706882751768917375990108274574036842482061604569635792080408121378997543679141029718082881701109972195784768395195400252620967882943322145687636880892607395553994469744
    else
      5649715946622353615818154710668553808279451018993127847942017831109180791463064093950508150314739910603284445275596215937476194398350782237731185840311924212917893669075872854778022922310733576501123285744188961683285735385641101819018099328255350897272548320397162985590038295308608506840748306030105901889376386939208803748311575734728
  ((t / 7^(20*i.val+j.val) % 7 : ℕ) : F)

private theorem dual_spec (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5) :
    ∀ i j, ∑ k, dual m i k * entry m k j = if i = j then 1 else 0 := by
  rcases hm with rfl|rfl|rfl <;> decide +kernel

private theorem matrix_detection (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5)
    (e : J → F) (h : ∀ i, ∑ j, entry m i j * e j = 0) : e = 0 := by
  funext i
  calc
    e i = ∑ j : J, (if i = j then (1 : F) else 0) * e j := by simp
    _ = ∑ j, (∑ k, dual m i k * entry m k j) * e j := by simp_rw [dual_spec m hm]
    _ = ∑ k, dual m i k * (∑ j, entry m k j * e j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [h]

private theorem irred : Irreducible (cyclotomic 41 F) := by
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (by decide : ¬ 7 ∣ 41) (dvd_refl _)
  rw [natDegree_cyclotomic, show Nat.totient 41 = 40 by decide]
  symm
  exact (orderOf_eq_iff (by decide : 0 < 40)).mpr (by decide +kernel)

section Field
variable {K : Type*} [Field K] [Algebra (ZMod 7) K] {z : K}

private def value (z : K) (v : G → F) : K :=
  ∑ r, algebraMap F K (v r) * z^r.val

private theorem geometric (hz : IsPrimitiveRoot z 41) (a : F) :
    value z (fun _ => a) = 0 := by
  have sum : ∑ r : G, z^r.val = 0 := by
    simpa [Fin.sum_univ_eq_sum_range] using hz.geom_sum_eq_zero (by decide : 1 < 41)
  rw [value, ← Finset.mul_sum, sum, mul_zero]

private theorem coordinates (hz : IsPrimitiveRoot z 41) (v : G → F)
    (h : value z v = 0) (i : J) : v (index i) = v 40 := by
  have hd : (minpoly F z).natDegree = 40 := by
    rw [← hz.minpoly_eq_cyclotomic_of_irreducible irred, natDegree_cyclotomic]
    decide
  have li := linearIndependent_pow (K := F) z
  rw [hd] at li
  have hs : ∑ j : Fin 40, (v j.castSucc - v 40) • z^j.val = 0 := by
    have zero : value z (fun r => v r - v 40) = 0 := by
      have g := geometric hz (v 40)
      simp only [value, map_sub, sub_mul, Finset.sum_sub_distrib] at h g ⊢
      rw [h,g,sub_zero]
    rw [value, Fin.sum_univ_castSucc] at zero
    simpa only [show Fin.last 40 = (40:G) from rfl, sub_self, map_zero, zero_mul,
      add_zero, Algebra.smul_def, Fin.val_castSucc] using zero
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp li _ hs ⟨i.val+1, by omega⟩)

private theorem step (hz : IsPrimitiveRoot z 41) (v : G → F) :
    value z (delta v) = (z-1) * value z v := by
  simp only [delta, value, map_sub, sub_mul, Finset.sum_sub_distrib, one_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight (1 : G))
  intro r
  have hpow : z ^ (r-1).val * z = z^r.val := by
    rw [← pow_succ, ← pow_mod_orderOf, ← hz.eq_orderOf]
    change z ^ ((r-1+1 : G).val) = _
    rw [sub_add_cancel]
  change _ = z * (algebraMap F K (v (r-1)) * z^(r-1).val)
  rw [← hpow]
  ring

private theorem value_add (v w : G → F) :
    value z (fun r => v r + w r) = value z v + value z w := by
  simp [value, add_mul, Finset.sum_add_distrib]

private theorem value_sub (v w : G → F) :
    value z (fun r => v r - w r) = value z v - value z w := by
  simp [value, sub_mul, Finset.sum_sub_distrib]

private theorem value_scale (a : F) (v : G → F) :
    value z (fun r => a * v r) = algebraMap F K a * value z v := by
  simp [value, Finset.mul_sum, mul_assoc]

private theorem value_spike (s : G) : value z (spike s) = z^s.val := by
  simp [value, spike, apply_ite, ite_mul]

private theorem digits_value (hz : IsPrimitiveRoot z 41) (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5) :
    value z (digits m) = D m z - D m z⁻¹ := by
  have hn := hz.ne_zero (by decide)
  have h1 := sub_ne_zero.mpr (hz.ne_one (by decide : 1 < 41))
  have hsub : 1 - z⁻¹ = (z-1)/z := by field_simp
  have hneg : 1-z = -(z-1) := by ring
  rcases hm with rfl|rfl|rfl
  · have h := congrArg (value z) first
    rw [step hz, value_sub, geometric hz, value_add, value_spike, value_spike] at h
    change (z-1)*value z (digits 1) = z^0 + z^1 - 0 at h
    rw [D, D, hsub, hneg]
    field_simp
    linear_combination h
  · have h := congrArg (value z) third
    rw [step hz, step hz, step hz, value_sub, geometric hz, value_scale, map_ofNat,
      value_add, value_spike, value_spike] at h
    change (z-1)*((z-1)*((z-1)*value z (digits 3))) = 2*(z^1 + z^2) - 0 at h
    rw [D, D, hsub, hneg]
    field_simp
    linear_combination h
  · have h := congrArg (value z) fifth
    rw [step hz, step hz, step hz, step hz, step hz, value_sub, geometric hz, value_scale,
      value_add, value_add, value_add, value_scale, value_scale, map_ofNat, map_ofNat,
      value_spike, value_spike, value_spike, value_spike] at h
    change (z-1)*((z-1)*((z-1)*((z-1)*((z-1)*value z (digits 5))))) =
      2*(z^1 + 11*z^2 + 11*z^3 + z^4) - 0 at h
    rw [D, D, hsub, hneg]
    field_simp
    linear_combination h

private theorem column_value (hz : IsPrimitiveRoot z 41) (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5)
    (i : J) : value z (column m i) =
      D m (z^(i.val+1)) - D m ((z^(i.val+1))⁻¹) := by
  have cop : ∀ i : J, Nat.Coprime (i.val+1) 41 := by decide +kernel
  rw [← digits_value (hz.pow_of_coprime _ (cop i)) m hm]
  let perm : G ≃ G :=
    ⟨fun r => r * inverse i, fun r => r * index i,
      fun r => by simp only [mul_assoc, mul_comm (inverse i), inverse_spec, mul_one],
      fun r => by simp only [mul_assoc, inverse_spec, mul_one]⟩
  apply Fintype.sum_equiv perm
  intro r
  change _ = algebraMap F K (digits m (r * inverse i)) * (z^(index i).val)^(r * inverse i).val
  rw [← pow_mul, ← pow_mod_orderOf z ((index i).val * (r * inverse i).val), ← hz.eq_orderOf]
  have hindex : index i * (r * inverse i) = r := by rw [mul_left_comm, inverse_spec, mul_one]
  rw [show ((index i).val * (r * inverse i).val)%41 = r.val from congrArg Fin.val hindex]
  rfl

/-- Each of the three derivative orders gives twenty independent values. -/
theorem layer_independent (hz : IsPrimitiveRoot z 41) (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5)
    (e : Fin 20 → ZMod 7) (h : ∑ a, algebraMap (ZMod 7) K (e a) *
      (D m (z^(a.val+1)) - D m ((z^(a.val+1))⁻¹)) = 0) : e = 0 := by
  let v : G → F := fun r => ∑ j, column m j r * e j
  have hv : value z v = 0 := by
    rw [← h]
    simp_rw [← column_value hz m hm]
    simp only [value, v, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    ring
  apply matrix_detection m hm e
  intro i
  simpa only [v, entry, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using coordinates hz v hv i

private theorem separate (e : Fin 3 → F)
    (h : ∀ m : ℕ, m = 1 ∨ m = 3 ∨ m = 5 →
      ∑ b, e b * ((b.val+1 : ℕ) : F)^m = 0) : e = 0 := by
  have one := h 1 (by simp)
  have three := h 3 (by simp)
  have five := h 5 (by simp)
  simp only [Fin.sum_univ_three] at one three five
  have det : ∀ a b c : F, a + b*2 + c*3 = 0 → a + b*2^3 + c*3^3 = 0 →
      a + b*2^5 + c*3^5 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by decide +kernel
  have eq := det (e 0) (e 1) (e 2)
  have small : ∀ i : Fin 3, ((i.val+1 : ℕ) : F) = i.val + (1 : F) := by decide
  norm_num [small, Fin.val_one] at one three five
  obtain ⟨a,b,c⟩ := eq one three five
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

/-- The three vanishing logarithmic derivatives force all sixty exponents
of the paired factors to vanish modulo seven. -/
theorem independent (hz : IsPrimitiveRoot z 41) (e : Fin 20 → Fin 3 → ZMod 7)
    (h : ∀ m : ℕ, m = 1 ∨ m = 3 ∨ m = 5 →
      ∑ a, ∑ b, algebraMap (ZMod 7) K (e a b) * ((b.val+1 : ℕ) : K)^m *
        (D m (z^(a.val+1)) - D m ((z^(a.val+1))⁻¹)) = 0) : e = 0 := by
  funext a
  apply separate (e a)
  intro m hm
  let v : J → F := fun i => ∑ b, e i b * ((b.val+1 : ℕ) : F)^m
  have hv : v = 0 := by
    apply layer_independent hz m hm
    simpa only [v, map_sum, map_mul, map_pow, map_natCast, Finset.sum_mul] using h m hm
  exact congrFun hv a

end Field

#print axioms layer_independent
#print axioms independent

end Proofs.Beal.FortyOneLocalMatrix
