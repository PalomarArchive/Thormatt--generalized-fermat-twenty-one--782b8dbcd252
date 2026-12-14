module

public import Proofs.Beal.Variable755Involution
public import Proofs.Beal.Variable755Power
import all Proofs.Beal.VariableTransfer
import Mathlib.Tactic

/-! # Lifting the two fifth-power relations to ideal classes

For each witness x take the ideal I with I⁵ = (x), then form
I · s(I)⁴. Its class is inverted by s. After extension to E it is
fixed by J because J fixes the generators of the fifth powers.
-/

@[expose] public section
namespace Proofs.Beal.Variable755Ideal

open NumberField FractionalIdeal VariableClassAction Variable755Field
open Variable755Involution (s t emb j lift s_square)
open Variable755Power (ratio ratio_apply)
open scoped Variable755Field nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

abbrev I₀ := (Ideal (𝓞 K))⁰

theorem get_root {x : 𝓞 K} (h : ∃ u : 𝓞 K, x*u = 2861^5 ∧ IsCoprime x u) :
    ∃ I : I₀, I.val^5 = Ideal.span {x} := by
  obtain ⟨u,prod,cop⟩ := h
  have nx : x ≠ 0 := left_ne_zero_of_mul
    (prod ▸ (show (2861:𝓞 K)^5 ≠ 0 by norm_num) : x*u ≠ 0)
  have gcd := Ideal.isCoprime_iff_gcd.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr cop)
  have eq : Ideal.span {x} * Ideal.span {u} = Ideal.span {(2861:𝓞 K)}^5 := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_pow,prod]
  obtain ⟨I,hI⟩ := exists_associated_pow_of_mul_eq_pow (gcd ▸ isUnit_one) eq
  have he : I^5 = Ideal.span {x} := associated_iff_eq.mp hI
  have hn : I ≠ 0 := by
    intro zero
    rw [zero,zero_pow (by decide), eq_comm] at he
    exact nx (Ideal.span_singleton_eq_bot.mp he)
  exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hn⟩,he⟩

theorem action_on_ideal {F : Type*} [Field F] [NumberField F]
    (g : F ≃+* F) (A B : (Ideal (𝓞 F))⁰)
    (rel : Ideal.map (RingOfIntegers.mapRingEquiv g).toRingHom A.val = B.val) :
    action F g (ClassGroup.mk0 A) = ClassGroup.mk0 B := by
  rw [← ClassGroup.mk_mk0 F, ← ClassGroup.mk_mk0 F B, action_mk]
  apply congrArg (ClassGroup.mk F)
  apply Units.ext
  change ringEquivOfRingEquiv F F (RingOfIntegers.mapRingEquiv g)
    (A.val : VariableQuotient.FI F) = (B.val : VariableQuotient.FI F)
  rw [VariableTransfer.transport,rel]

def transform (A : I₀) : I₀ :=
  ⟨Ideal.map t.toRingHom A.val, mem_nonZeroDivisors_of_ne_zero (by
    intro z
    exact (nonZeroDivisors.ne_zero A.prop)
      ((Ideal.map_eq_bot_iff_of_injective t.injective).mp z))⟩

private theorem fixed {x : 𝓞 K} (A : I₀) (eq : A.val^5 = Ideal.span {x})
    (hx : j (emb x) = emb x) : ratio K E J (ClassGroup.mk0 A) = 1 := by
  rw [ratio_apply,ClassGroup.extendedHom_mk0,div_eq_one,eq_comm]
  apply action_on_ideal
  change Ideal.map j.toRingHom (Ideal.map emb A.val) = Ideal.map emb A.val
  suffices h : (Ideal.map j.toRingHom (Ideal.map emb A.val))^5 = (Ideal.map emb A.val)^5 from
    associated_iff_eq.mp (dvd_dvd_iff_associated.mp
      ⟨(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 5 ≠ 0)).mp (dvd_of_eq h),
       (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 5 ≠ 0)).mp (dvd_of_eq h.symm)⟩)
  rw [←Ideal.map_pow,←Ideal.map_pow,eq,Ideal.map_span,Set.image_singleton,
    Ideal.map_span,Set.image_singleton]
  exact congrArg (fun y => Ideal.span {y}) hx

theorem twist {x : 𝓞 K} (h : ∃ u : 𝓞 K, x*u = 2861^5 ∧ IsCoprime x u)
    (hx : J (algebraMap K E (x:K)) = algebraMap K E (x:K)) :
    ∃ A : I₀, A.val^5 = Ideal.span {x*(t x)^4} ∧ (ClassGroup.mk0 A)^5 = 1 ∧
      action K s (ClassGroup.mk0 A) = (ClassGroup.mk0 A)⁻¹ ∧
      ratio K E J (ClassGroup.mk0 A) = 1 := by
  obtain ⟨I,hI⟩ := get_root h
  have hT : (transform I).val^5 = Ideal.span {t x} := by
    change Ideal.map t.toRingHom I.val ^ 5 = _
    rw [←Ideal.map_pow,hI,Ideal.map_span,Set.image_singleton]
    rfl
  have kill : ClassGroup.mk0 I ^ 5 = 1 := by
    rw [←map_pow]
    exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨_,hI⟩
  have act : action K s (ClassGroup.mk0 I) = ClassGroup.mk0 (transform I) :=
    action_on_ideal s I _ rfl
  let A := I * (transform I)^4
  have eq : A.val^5 = Ideal.span {x*(t x)^4} := by
    change (I.val * (transform I).val ^ 4)^5 = _
    rw [mul_pow,hI,←pow_mul,Nat.mul_comm,pow_mul,hT,Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  refine ⟨A,eq,?_,?_,?_⟩
  · rw [←map_pow]
    exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨_,eq⟩
  · have a2 : action K s (action K s (ClassGroup.mk0 I)) = ClassGroup.mk0 I := by
      rw [← MulAut.mul_apply,←map_mul,←sq,s_square,map_one,MulAut.one_apply]
    have inv (a : ClassGroup (𝓞 K)) (k : a^5=1) : a^4=a⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [←pow_succ,k])
    have tk : (action K s (ClassGroup.mk0 I))^5 = 1 := by rw [←map_pow,kill,map_one]
    rw [show A=I*(transform I)^4 from rfl,map_mul,map_pow,←act,inv _ tk,
      map_mul,map_inv,a2,mul_inv_rev,inv_inv]
  · obtain ⟨_,f,g⟩ := lift x hx
    rw [show A=I*(transform I)^4 from rfl,map_mul,map_pow,map_mul,map_pow,
      fixed I hI f, fixed _ hT g,one_pow,mul_one]

theorem dependence {A B : I₀} {x y : 𝓞 K} (hx : A.val^5 = Ideal.span {x})
    (hy : B.val^5 = Ideal.span {y}) {m n : ℕ}
    (eq : ClassGroup.mk0 A ^ m * ClassGroup.mk0 B ^ n = 1) :
    ∃ (e : (𝓞 K)ˣ) (z : 𝓞 K), x^m*y^n = (e:𝓞 K)*z^5 := by
  rw [←map_pow,←map_pow,←map_mul] at eq
  obtain ⟨z,hz⟩ := ((ClassGroup.mk0_eq_one_iff _).mp eq).principal
  change A.val^m * B.val^n = Ideal.span {z} at hz
  have h5 := congrArg (fun I : Ideal (𝓞 K) => I^5) hz
  change (A.val^m * B.val^n)^5 = Ideal.span {z}^5 at h5
  rw [mul_pow,←pow_mul,mul_comm m,pow_mul,hx,←pow_mul,mul_comm n,pow_mul,hy,
    Ideal.span_singleton_pow,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_pow] at h5
  obtain ⟨e,he⟩ := Ideal.span_singleton_eq_span_singleton.mp h5.symm
  exact ⟨e,z,he.symm.trans (mul_comm _ _)⟩

#print axioms twist
#print axioms dependence
end
end Proofs.Beal.Variable755Ideal
