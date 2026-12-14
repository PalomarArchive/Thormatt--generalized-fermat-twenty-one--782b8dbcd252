module

public import Proofs.Beal.FortyOneTargets
import all Proofs.Beal.FortyOneTargets
public import Proofs.Beal.FortyOneWitt

/-! # The three signed obstructions over the unramified ring modulo 49

The sample parameters are Teichmüller lifts from the fixed field. For
each parameter the square root with residue one and the signed ratio
are constructed in the length-two ring. The logarithm coordinates use
the finite residue formula, before any comparison with an abelian log.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneSamples
open FortyOneWitt FortyOneCharacter FortyOneDigit FortyOneLocalSpan FortyOneTargets

noncomputable section

def j : K →+* K := iterateFrobenius K 7 20
theorem j_def (x : K) : j x = x^(7^20 : ℕ) := by
  rfl

abbrev Index := Negative j
instance : Fintype Index := Fintype.ofFinite _

private theorem nonvanishing {k : Type*} [Field k] [CharP k 7]
    {v : k} (hv : IsPrimitiveRoot v 41) (b : Branch) :
    den b v ≠ 0 ∧ num b v ≠ 0 ∧ scale v ≠ 0 := by
  obtain ⟨hn,hm,hp⟩ := FortyOneTargets.nonzero hv
  have h₂ : (2 : k) ≠ 0 := by grind only
  have h₄ : (41 : k) ≠ 0 := by grind only
  cases b <;> simp [den,num,scale,hn,hm,hp,h₂,h₄]

theorem unit_facts (b : Branch) :
    IsUnit (den b w) ∧ IsUnit (num b w) ∧ IsUnit (scale w) := by
  simp only [isUnit_iff]
  have h := nonvanishing residue_primitive b
  cases b <;> simp only [den,num,scale,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat] at * <;>
    exact h

theorem unit_den (b : Branch) : IsUnit (den b (w^7)) := by
  rw [isUnit_iff]
  have h := (nonvanishing (residue_primitive.pow_of_coprime 7 (by decide)) b).1
  cases b <;> simp only [den,map_mul,map_pow,map_sub,map_one,map_ofNat] at * <;> exact h

def Γ (b : Branch) : R := num b w * (↑((unit_facts b).1.unit⁻¹) : R)
def β (b : Branch) : R := num b (w^7) * (↑((unit_den b).unit⁻¹) : R)

theorem gamma_spec (b : Branch) : Γ b * den b w = num b w := by
  rw [Γ,mul_assoc,show (↑((unit_facts b).1.unit⁻¹) : R)*den b w=1 from (unit_facts b).1.unit.inv_mul,
    mul_one]

theorem beta_spec (b : Branch) : β b * den b (w^7) = num b (w^7) := by
  rw [β,mul_assoc,show (↑((unit_den b).unit⁻¹) : R)*den b (w^7)=1 from (unit_den b).unit.inv_mul,
    mul_one]

theorem gamma_nonzero (b : Branch) : π (Γ b) ≠ 0 := by
  have hu := (unit_facts b).2.1
  rw [← gamma_spec b,isUnit_iff,map_mul] at hu
  exact left_ne_zero_of_mul hu

theorem gamma_negative (b : Branch) : j (π (Γ b)) = -π (Γ b) := by
  have hg := congrArg π (gamma_spec b)
  have hd := (isUnit_iff _).mp (unit_facts b).1
  rw [map_mul] at hg
  rw [(eq_div_iff hd).mpr hg]
  have hw := invert j j_def residue_primitive
  have hn := residue_primitive.ne_zero (by decide : 41 ≠ 0)
  rw [map_div₀, ← neg_div, div_eq_div_iff ((map_ne_zero_iff j j.injective).mpr hd) hd]
  cases b <;>
    simp only [num, den, map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, hw] <;>
    field_simp <;> ring

def parameter (b : Branch) (i : Index) : R :=
  reduce (WittVector.teichmuller 7 ((i:K) / π (Γ b)))

theorem parameter_fixed (b : Branch) (i : Index) : j (π (parameter b i)) = π (parameter b i) := by
  change j ((i:K) / π (Γ b)) = (i:K) / π (Γ b)
  rw [map_div₀,i.property,gamma_negative,neg_div_neg_eq]

theorem parameter_normalization (b : Branch) (i : Index) : π (Γ b * parameter b i) = i := by
  rw [map_mul]
  exact mul_div_cancel₀ _ (gamma_nonzero b)

theorem beta_reduces (b : Branch) : π (β b) = π (Γ b)^7 := by
  obtain ⟨E,h,_⟩ := beta_digit π residue_primitive b (unit_facts b).2.2 (unit_den b)
    (unit_facts b).1 (gamma_spec b) (beta_spec b)
  rw [h, map_mul, map_pow, map_add, map_one, map_mul, map_ofNat,
    show (7:K)=0 from CharP.cast_eq_zero K 7, zero_mul, add_zero, mul_one]

def offset (b : Branch) (i : Index) : R := β b * parameter b i ^ 7
def square (b : Branch) (i : Index) : R :=
  (1-(Γ b*parameter b i)^2)^7 + offset b i ^ 2
def S (b : Branch) (i : Index) : R := 25*(1+square b i)

theorem offset_reduces (b : Branch) (i : Index) : π (offset b i) = (i:K)^7 := by
  rw [offset,map_mul,map_pow,beta_reduces,← mul_pow,← map_mul,parameter_normalization]

theorem square_reduces (b : Branch) (i : Index) : π (square b i) = 1 := by
  simp only [square, map_add, map_pow, map_sub, map_one, parameter_normalization, offset_reduces]
  grind only

private theorem lift_identity {A : Type*} [CommRing A] [CharP A 49] {d : A} (h : 7 ∣ d-1) :
    (25*(1+d))^2 = d ∧ 7 ∣ 25*(1+d)-1 := by
  obtain ⟨k,hk⟩ := h
  rw [sub_eq_iff_eq_add.mp hk]
  exact ⟨by grind only, ⟨25*k,by grind only⟩⟩

theorem S_spec (b : Branch) (i : Index) :
    S b i ^ 2 = square b i ∧ 7 ∣ S b i - 1 :=
  lift_identity (reduction.ker _ (square_reduces b i))

theorem S_reduces (b : Branch) (i : Index) : π (S b i) = 1 :=
  sub_eq_zero.mp (by rw [← map_one π,← map_sub]; exact (π_zero _).mpr (S_spec b i).2)

private theorem neg_units {x : K} (hx : j x = -x) : 1+x ≠ 0 ∧ 1-x ≠ 0 := by
  have h₁ : x ≠ -1 := by
    rintro rfl
    rw [map_neg,map_one] at hx
    grind only
  have h₂ : x ≠ 1 := by
    rintro rfl
    rw [map_one] at hx
    grind only
  grind only

theorem parameter_units (b : Branch) (i : Index) :
    IsUnit (1+Γ b*parameter b i) ∧ IsUnit (1-Γ b*parameter b i) := by
  simp only [isUnit_iff,map_add,map_sub,map_one,parameter_normalization]
  exact neg_units i.property

theorem ratio_units (b : Branch) (i : Index) :
    IsUnit (S b i+offset b i) ∧ IsUnit (S b i-offset b i) := by
  simp only [isUnit_iff,map_add,map_sub,S_reduces,offset_reduces]
  apply neg_units
  rw [map_pow,i.property]
  ring

def signed (b : Branch) (i : Index) : Rˣ :=
  (ratio_units b i).2.unit / (ratio_units b i).1.unit

theorem signed_spec (b : Branch) (i : Index) :
    (signed b i : R) * (S b i+offset b i) = S b i-offset b i := by
  exact congrArg Units.val (div_mul_cancel (ratio_units b i).2.unit (ratio_units b i).1.unit)

/-- For each of the three branches and every possible nonzero rational
leading digit, explicit sample ratios realize all three finite targets.
Their product is nontrivial modulo seventh powers. -/
theorem obstructed (b : Branch) {a : K} (ha : a^6 = 1) :
    ∃ weight : Index → ℤ,
      combine Finset.univ weight Subtype.val first = a*firstTarget b (ratio (π w)) ∧
      combine Finset.univ weight Subtype.val third = a*higherTarget 2 b (ratio (π w)) ∧
      combine Finset.univ weight Subtype.val fifth = a*higherTarget 4 b (ratio (π w)) ∧
      ¬ ∃ y : R, ((∏ i : Index, signed b i ^ weight i : Rˣ) : R) = y^7 := by
  obtain ⟨m,h₁,h₃,h₅⟩ := target_weights j j_def residue_primitive ha b
  refine ⟨m,h₁,h₃,h₅,?_⟩
  apply signed_obstruction reduction residue_primitive b (unit_facts b).2.2
    (unit_den b) (unit_facts b).1 (gamma_spec b) (beta_spec b)
    Finset.univ m (parameter b) (S b) (signed b) _ ha
  · simpa only [parameter_normalization] using h₁
  · simp only [parameter_normalization,h₁,h₃,h₅]
    exact total b a _
  · intro i _
    exact ⟨(S_spec b i).1, (S_spec b i).2, (parameter_units b i).1,
      (parameter_units b i).2, (ratio_units b i).1, signed_spec b i⟩

#print axioms gamma_negative
#print axioms parameter_fixed
#print axioms S_spec
#print axioms signed_spec
#print axioms obstructed

end
end Proofs.Beal.FortyOneSamples
