module

public import Proofs.Beal.VariableRealUnit
import Mathlib.Tactic

/-! # Three substitutions in odd degree

Write δ = 2−ζ−ζ⁻¹. Each alternative yields a point on
Y² = X^q + α² (δ−4)/δ, with a different choice of the scale α.
The axis admits two rational reference points over the trace field.
-/

@[expose] public section
namespace Proofs.Beal.VariableSubstitution
open NumberField VariableRealFactor VariableRealUnit VariableQuotient VariableSlope
noncomputable section
set_option maxHeartbeats 800000

section Substitutions
variable {L : Type*} [Field L]

/-- The square of the branch ratio, expressed in the real conductor parameter. -/
def ratioSquared (d : L) : L := (d-4)/d

theorem ratio_square {z : L} (hz : z ≠ 0) (h1 : z ≠ 1) :
    ratioSquared (2-(z+z⁻¹)) = ((1+z)/(1-z))^2 := by
  have hd : 2-(z+z⁻¹) ≠ 0 := by
    have eq : (2-(z+z⁻¹))*z = -(1-z)^2 := by field_simp; ring
    intro h
    rw [h,zero_mul] at eq
    exact (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr h1.symm))) eq.symm
  unfold ratioSquared
  rw [div_eq_iff hd]
  field_simp [sub_ne_zero.mpr h1.symm]
  ring

/-- The same expression for each of the three curves. -/
def constant (d α : L) : L := α^2 * ratioSquared d

variable [CharZero L] {q : ℕ} {d a b y u : L}

omit [CharZero L] in
/-- A common substitution for sum scale β, ordinate factor γ and
abscissa numerator x. -/
private theorem substitution (hd : d ≠ 0) (hu : u ≠ 0) {β γ x : L}
    (hs : a+b = β*u^q)
    (hQ : 4*γ^2*((a+b)^2-d*(a*b)) = d*x^q) :
    (γ*(a-b)/u^q)^2 = (x/u^2)^q + constant d (γ*β) := by
  rw [div_pow, div_pow, ← pow_mul u 2 q, Nat.mul_comm 2 q, pow_mul u q 2]
  unfold constant ratioSquared
  field_simp
  linear_combination hQ + (d-4)*γ^2*(a+b+β*u^q)*hs

theorem axis_point (ho : Odd q) (hd : d ≠ 0) (hu : u ≠ 0)
    (hs : a+b = u^q) (hQ : (a+b)^2-d*(a*b) = y^q) :
    (d^((q-1)/2+1)*(a-b)/(2*u^q))^2 =
      (d*y/u^2)^q + constant d (d^((q-1)/2+1)/2) := by
  have he : ((q-1)/2+1)*2 = q+1 := by obtain ⟨m,hm⟩ := ho; omega
  have h := substitution (γ:=d^((q-1)/2+1)/2) (x:=d*y) (β:=1) hd hu
    (by simpa using hs : a+b = 1*u^q) (by
      rw [hQ,div_pow,← pow_mul,he,pow_succ,mul_pow]
      ring)
  rw [mul_one,div_mul_eq_mul_div,div_div] at h
  exact h

theorem axis_reference (ho : Odd q) (hd : d ≠ 0) {ε : L} (hε : ε^2 = 1) :
    (ε*d^((q-1)/2+1)/2)^2 = d^q + constant d (d^((q-1)/2+1)/2) := by
  have he : ((q-1)/2+1)*2 = q+1 := by obtain ⟨m,hm⟩ := ho; omega
  unfold constant ratioSquared
  rw [div_pow,mul_pow,hε,div_pow,← pow_mul,he,pow_succ]
  field_simp
  ring

theorem unramified_point (hd : d ≠ 0) (hu : u ≠ 0) {P : L} {k : ℕ}
    (hs : a+b = u^q) (hQ : P^(2*k)*((a+b)^2-d*(a*b)) = d*y^q) :
    (P^k*(a-b)/(2*u^q))^2 = (y/u^2)^q + constant d (P^k/2) := by
  have h := substitution (γ:=P^k/2) (x:=y) (β:=1) hd hu
    (by simpa using hs : a+b = 1*u^q) (by
      rw [div_pow,← pow_mul,Nat.mul_comm k 2,← hQ]
      ring)
  rw [mul_one,div_mul_eq_mul_div,div_div] at h
  exact h

omit [CharZero L] in
theorem ramified_point (hq : 0 < q) (hd : d ≠ 0) (hu : u ≠ 0) {P : L}
    (hs : a+b = P^(q-1)*u^q) (hQ : (a+b)^2-d*(a*b) = d*y^q) :
    (2^(q-1)*(a-b)/u^q)^2 = (4*y/u^2)^q + constant d (2^(q-1)*P^(q-1)) := by
  apply substitution hd hu hs
  have hs : ((2:L)^(q-1))^2 = 4^(q-1) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [hQ,hs,← pow_succ',Nat.sub_add_cancel (show 1 ≤ q from hq),mul_pow]
  ring

end Substitutions

variable {K : Type*} [Field K] [NumberField K] {p q : ℕ} [hp : Fact p.Prime]
variable {z : K} (hz : IsPrimitiveRoot z p)

/-- The integral conductor parameter in the maximal real subfield. -/
def D : F K := (delta hz : F K)

theorem D_ne_zero [IsCMField K] : D hz ≠ 0 :=
  fun h => delta_ne_zero hz (RingOfIntegers.ext h)

theorem map_D [IsCMField K] : algebraMap (F K) K (D hz) = 2 - (z+z⁻¹) := map_delta hz

theorem map_constant [IsCMField K] (α : F K) : algebraMap (F K) K (constant (D hz) α) =
    (algebraMap (F K) K α * ((1+z)/(1-z)))^2 := by
  unfold constant ratioSquared
  rw [map_mul,map_pow,map_div₀,map_sub,map_ofNat,map_D,mul_pow,
    ← ratio_square (hz.ne_zero hp.out.ne_zero) (hz.ne_one hp.out.one_lt)]
  rfl

/-- The axis branch, with an integral root and a reference point. -/
def Axis (q : ℕ) (a b u : ℤ) (y : O K) : Prop :=
  ¬ (p : ℤ) ∣ a+b ∧ (q : ℤ)^2 ∣ a*b ∧ ¬ (q : ℤ) ∣ u ∧
    a+b = u^q ∧ quadratic hz a b = y^q ∧
    ((D hz)^((q-1)/2+1)*((a : F K)-b)/(2*(u : F K)^q))^2 =
      (D hz*(y : F K)/(u : F K)^2)^q + constant (D hz) ((D hz)^((q-1)/2+1)/2)

/-- The unramified diagonal, with the least inverse scale. -/
def Unramified (q : ℕ) (a b u : ℤ) (y : O K) : Prop :=
  ¬ (p : ℤ) ∣ a+b ∧ (q : ℤ)^2 ∣ a+b ∧ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ a*b ∧
    a+b = u^q ∧ (p : O K)^(2*scale p q)*quadratic hz a b = delta hz*y^q ∧
    ((p : F K)^(scale p q)*((a : F K)-b)/(2*(u : F K)^q))^2 =
      ((y : F K)/(u : F K)^2)^q + constant (D hz) ((p : F K)^(scale p q)/2)

/-- The ramified diagonal, with the factor p^(q−1) in the sum. -/
def Ramified (q : ℕ) (a b u : ℤ) (y : O K) : Prop :=
  (p : ℤ) ∣ a+b ∧ (q : ℤ)^2 ∣ a+b ∧ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ a*b ∧
    a+b = (p : ℤ)^(q-1)*u^q ∧ quadratic hz a b = delta hz*y^q ∧
    (2^(q-1)*((a : F K)-b)/(u : F K)^q)^2 =
      (4*(y : F K)/(u : F K)^2)^q + constant (D hz) (2^(q-1)*(p : F K)^(q-1))

/-- A signed solution gives one of these three points over the real field. -/
def Points (q : ℕ) (a b : ℤ) : Prop :=
  IsCoprime a b ∧ ∃ (u : ℤ) (y : O K), u ≠ 0 ∧ y ≠ 0 ∧
    (Axis hz q a b u y ∨ Unramified hz q a b u y ∨ Ramified hz q a b u y)

theorem points [IsCMField K] (ho : Odd q) {a b : ℤ}
    (branches : RealBranches hz q a b) : Points hz q a b := by
  obtain ⟨hab,u,y,hu,hy,br⟩ := branches
  have hu' : (u : F K) ≠ 0 := by exact_mod_cast hu
  have hd := D_ne_zero hz
  refine ⟨hab,u,y,hu,hy,?_⟩
  rcases br with ⟨h1,h2,h3,hs,hQ⟩ | ⟨h1,h2,h3,h4,hs,hQ⟩ | ⟨h1,h2,h3,h4,hs,hQ⟩
  · refine .inl ⟨h1,h2,h3,hs,hQ,?_⟩
    apply axis_point ho hd hu' (by exact_mod_cast hs)
    simpa only [quadratic,D,map_sub,map_add,map_mul,map_pow,map_intCast] using
      congrArg (algebraMap (O K) (F K)) hQ
  · refine .inr (.inl ⟨h1,h2,h3,h4,hs,hQ,?_⟩)
    apply unramified_point hd hu' (by exact_mod_cast hs)
    simpa only [quadratic,D,map_sub,map_add,map_mul,map_pow,map_intCast,map_natCast] using
      congrArg (algebraMap (O K) (F K)) hQ
  · refine .inr (.inr ⟨h1,h2,h3,h4,hs,hQ,?_⟩)
    apply ramified_point ho.pos hd hu' (P:=p) (by exact_mod_cast hs)
    simpa only [quadratic,D,map_sub,map_add,map_mul,map_pow,map_intCast] using
      congrArg (algebraMap (O K) (F K)) hQ

variable [hq : Fact q.Prime] [IsCyclotomicExtension {p} ℚ K]

theorem descent [IsCMField K] (h : q < p) (hl : 2 < q) (ht : ScalarTests p q)
    (minus : NoInvertedClasses q K) (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    Points hz q a b :=
  points hz (hq.out.odd_of_ne_two hl.ne') (roots hz h hl ht minus classes detect hg he hc)

theorem descent_of_classNumber (h : q < p) (hl : 2 < q) (ht : ScalarTests p q)
    (classes : ¬ q ∣ classNumber K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0) :
    Points hz q a b := by
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p,rfl,hl.trans h⟩
  exact points hz (hq.out.odd_of_ne_two hl.ne')
    (roots_of_classNumber hz h hl ht classes detect hg he hc)

#print axioms ratio_square
#print axioms axis_point
#print axioms axis_reference
#print axioms unramified_point
#print axioms ramified_point
#print axioms D_ne_zero
#print axioms map_D
#print axioms map_constant
#print axioms points
#print axioms descent
#print axioms descent_of_classNumber

end
end Proofs.Beal.VariableSubstitution
