module

public import Proofs.Beal.VariableConductorFourBound
public import Proofs.Beal.VariableConductorFourPrimes
public import Proofs.Beal.VariableConductorRelation
public import Proofs.Beal.VariableConductorTwo
import Mathlib.Tactic

/-! # The two quartic class tests in conductor 55

The real witnesses v−1 and 1+wv have norms 5 and 11. In the imaginary
model, coprime factorizations of 4 and 5 yield ideals with principal
squares, of norms 4 and 5. Thus every class in either field has order
dividing six, which excludes five-torsion.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorFourClass
open NumberField Ideal VariableConductorQuartic VariableConductorMinkowski
open VariableConductorRelation
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

private theorem norm_two {B F : Type*} [Field B] [Field F] [Algebra B F]
    [FiniteDimensional B F] [IsGalois B F] (deg : Module.finrank B F = 2)
    {v : F} (out : v ∉ Set.range (algebraMap B F)) (s d : B)
    (eq : v^2 - algebraMap B F s*v + algebraMap B F d = 0) (a b : B) :
    Algebra.norm B (algebraMap B F a + algebraMap B F b*v) =
      a^2 + s*a*b + d*b^2 := by
  classical
  obtain ⟨σ,ne⟩ := not_forall.mp (mt (IsGalois.mem_range_algebraMap_iff_fixed (F:=B) v).mpr out)
  have neq : (1:Gal(F/B)) ≠ σ := by rintro rfl; exact ne rfl
  have all : Finset.univ = ({1,σ}:Finset Gal(F/B)) := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair neq,Finset.card_univ,←Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank,deg]
  have eq' := congrArg σ eq
  rw [map_add,map_sub,map_mul,map_pow,σ.commutes,σ.commutes,map_zero] at eq'
  have hσ : σ v = algebraMap B F s - v := by
    have aux : (σ v - v)*(σ v - (algebraMap B F s - v)) = 0 := by linear_combination eq' - eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp aux).resolve_left (sub_ne_zero.mpr ne))
  apply (algebraMap B F).injective
  rw [Algebra.norm_eq_prod_automorphisms,all,Finset.prod_pair neq,AlgEquiv.one_apply]
  rw [map_add,map_mul,σ.commutes,σ.commutes,hσ]
  simp only [map_add,map_mul,map_pow]
  linear_combination -(algebraMap B F b)^2*eq

theorem norm_base (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ Base a + algebraMap ℚ Base b*t) =
      a^2-a*b-b^2 := by
  let _ := IsCyclotomicExtension.isAbelianGalois {5} ℚ Cyclo
  let _ := IsAbelianGalois.tower_bot ℚ Base Cyclo
  have eq : t^2 - algebraMap ℚ Base (-1)*t + algebraMap ℚ Base (-1) = 0 := by
    rw [map_neg,map_one]
    linear_combination t_eq
  rw [norm_two base_degree t_outside _ _ eq]
  ring

variable {F : Type*} [Field F] [NumberField F] {e : Bool}

theorem norm_tower (m : Model F e) (a b : Base) (x : 𝓞 F) (hx : (x:F) = m.ι a + m.ι b*m.v)
    (c r : ℚ) (h : a^2 + (if e then t else 1)*a*b + (if e then 3*t^2-11 else 3)*b^2 =
      algebraMap ℚ Base c + algebraMap ℚ Base r*t) :
    (Algebra.norm ℤ x : ℚ) = c^2-c*r-r^2 := by
  let _ := m.ι.toAlgebra
  let _ : FiniteDimensional Base F := Module.Finite.of_restrictScalars_finite ℚ _ _
  let _ := m.galois
  let _ := IsGalois.tower_top_of_isGalois ℚ Base F
  let s := if e then t else 1
  let d := if e then 3*t^2-11 else 3
  have eq : (m.v:F)^2 - algebraMap Base F s * (m.v:F) + algebraMap Base F d = 0 := by
    have he := congrArg (algebraMap (𝓞 F) F) m.quadratic
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero,apply_ite] at he
    simp only [s,d,map_sub,map_pow,map_mul,map_ofNat,map_one,apply_ite]
    exact he
  change (x:F) = algebraMap Base F a + algebraMap Base F b*(m.v:F) at hx
  change a^2 + s*a*b + d*b^2 = _ at h
  rw [Algebra.coe_norm_int,←Algebra.norm_norm (S:=Base),hx,
    norm_two m.relative_degree m.outside s d eq,h,norm_base]

private theorem real5 (m : Model F true) : Witness F 5 := by
  have eq := norm_tower m (-1) 1 (m.v-1) (by
    rw [map_neg,map_one,one_mul]
    change (m.v:F)-1 = _
    ring) (-7) (-4) (by
      simp only [ite_true,map_neg,map_ofNat]
      linear_combination 3*t_eq)
  norm_num at eq
  have n : Algebra.norm ℤ (m.v-1) = 5 := by exact_mod_cast eq
  exact principal (x:=m.v-1) (by rw [n]; decide)

private theorem real11 (m : Model F true) : Witness F 11 := by
  have eq := norm_tower m 1 t (1+m.w*m.v) (by rw [map_one]; rfl) (-3) 1 (by
    simp only [ite_true,map_neg,map_ofNat,map_one]
    linear_combination (3*t^2-3*t-4)*t_eq)
  norm_num at eq
  have n : Algebra.norm ℤ (1+m.w*m.v) = 11 := by exact_mod_cast eq
  exact principal (x:=1+m.w*m.v) (by rw [n]; decide)

private theorem root_witness {x y z : 𝓞 F} {n : ℕ}
    (cop : IsCoprime x y) (eq : x*y = z^2) (hn : (Algebra.norm ℤ x).natAbs = n^2) :
    Witness F n := by
  have gcd := Ideal.isCoprime_iff_gcd.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr cop)
  have power : Ideal.span {x} * Ideal.span {y} = (Ideal.span {z})^2 := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_pow,eq]
  obtain ⟨I,hi⟩ := exists_associated_pow_of_mul_eq_pow (gcd ▸ isUnit_one) power
  have span := associated_iff_eq.mp hi
  refine ⟨I,?_,?_⟩
  · apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    change Ideal.absNorm I ^ 2 = n ^ 2
    rw [←map_pow,span,Ideal.absNorm_span_singleton,hn]
  · rw [Good,show 6=2*3 from rfl,pow_mul,span,Ideal.span_singleton_pow]
    exact ⟨_,rfl⟩

private theorem imaginary4 (m : Model F false) : Witness F 4 := by
  have eq := norm_tower m t 1 (m.w+m.v) (by rw [map_one,one_mul]; rfl) 4 0 (by
    simp only [Bool.false_eq_true,ite_false,map_ofNat,map_zero]
    linear_combination t_eq)
  norm_num at eq
  have n : Algebra.norm ℤ (m.w+m.v) = 16 := by exact_mod_cast eq
  have h : m.v^2 - 1*m.v + 3 = 0 := m.quadratic
  have prod : (m.w+m.v)*(m.w+1-m.v) = 2^2 := by linear_combination m.trace - h
  have cop : IsCoprime (m.w+m.v) (m.w+1-m.v) := by
    refine ⟨m.w+m.v,2*m.w+1,?_⟩
    linear_combination 4*m.trace - prod
  exact root_witness cop prod (by rw [n]; decide)

private theorem imaginary5 (m : Model F false) : Witness F 5 := by
  have eq := norm_tower m 1 1 (1+m.v) (by rw [map_one,one_mul]; rfl) 5 0 (by
    simp only [Bool.false_eq_true,ite_false,map_ofNat,map_zero]
    ring)
  norm_num at eq
  have n : Algebra.norm ℤ (1+m.v) = 25 := by exact_mod_cast eq
  have h : m.v^2 - 1*m.v + 3 = 0 := m.quadratic
  have prod : (1+m.v)*(2-m.v) = (2*m.w+1)^2 := by linear_combination -h - 4*m.trace
  have cop : IsCoprime (1+m.v) (2-m.v) := by
    refine ⟨m.v,2,?_⟩
    linear_combination h
  exact root_witness cop prod (by rw [n]; decide)

private theorem reduction {B : ℕ} (hb : bound F < ↑(B+1))
    (good : ∀ P : Ideal (𝓞 F), P.IsMaximal → P ≠ 0 → P.absNorm ≤ B → Good P) :
    Nat.Coprime 5 (classNumber F) := by
  apply (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
  intro h
  have hc : 5 ∣ Nat.card (ClassGroup (𝓞 F)) := by rw [Nat.card_eq_fintype_card]; exact h
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 5 hc
  have killed : x^6 = 1 := by
    obtain ⟨I,rfl,hn⟩ := exists_ideal_in_class_of_norm_le x
    have lt := Nat.cast_lt (α:=ℝ) |>.mp (hn.trans_lt hb)
    apply (good_iff I).mp
    apply good_of_factors (nonZeroDivisors.coe_ne_zero I)
    intro P hp hd
    have hle := Nat.le_of_dvd (absNorm_pos_of_nonZeroDivisors I)
      (absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hd))
    exact good P hp (hp.ne_bot_of_isIntegral_int P) (hle.trans (Nat.le_of_lt_succ lt))
  have dvd := orderOf_dvd_of_pow_eq_one killed
  rw [hx] at dvd
  exact (by decide : ¬5 ∣ 6) dvd

theorem real_classes [IsTotallyReal F] (m : Model F true) : Nat.Coprime 5 (classNumber F) := by
  let _ := m.galois
  apply reduction (B:=11) (by simpa using real_bound m)
  intro P hp ne bd
  rcases VariableConductorFourPrimes.real m hp ne bd with n|n
  · exact small (p:=5) (by decide) hp (by rw [n]) (real5 m) (by decide) (by decide) n.ge
  · exact small (p:=11) (by decide) hp (by rw [n]) (real11 m) (by decide) (by decide) n.ge

theorem imaginary_classes (m : Model F false) : Nat.Coprime 5 (classNumber F) := by
  let _ := m.galois
  apply reduction (B:=8) (by simpa using imaginary_bound m)
  intro P hp ne bd
  rcases VariableConductorFourPrimes.imaginary m hp ne bd with n|n
  · exact small (p:=2) (by decide) hp (by rw [n]; decide) (imaginary4 m) (by decide) (by decide) n.ge
  · exact small (p:=5) (by decide) hp (by rw [n]) (imaginary5 m) (by decide) (by decide) n.ge

theorem tests (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {11*5} ℚ E]
    (h : VariableAwayFields.Range 11 5) (odd : Odd 5) :
    VariableConductorTwo.Tests E h odd := by
  let _ := real E h odd
  exact ⟨real_classes (real_model E h odd),imaginary_classes (imaginary_model E h odd)⟩

#print axioms real_classes
#print axioms imaginary_classes
#print axioms tests

end
end Proofs.Beal.VariableConductorFourClass
