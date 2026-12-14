module

public import Proofs.Beal.VariableClassAction
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic

/-! # Descending a stable ideal by traces

Suppose the conjugates of a p-th root distinguish the automorphisms.
The Fourier sum of the traces of x times its powers gives p x. Thus
a stable integral ideal prime to p is extended from its contraction.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorTrace
open NumberField Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {K E : Type*} [Field K] [Field E] [NumberField K]
  [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

abbrev act (σ : Gal(E/K)) := RingOfIntegers.mapRingEquiv σ.toRingEquiv

omit [NumberField K] [FiniteDimensional K E] [IsGalois K E] in
theorem act_mul (σ τ : Gal(E/K)) (x : 𝓞 E) : act (σ*τ) x = act σ (act τ x) := rfl

variable (K)

theorem fixed {x : 𝓞 E} (h : ∀ σ : Gal(E/K), act σ x = x) :
    ∃ a : 𝓞 K, algebraMap (𝓞 K) (𝓞 E) a = x := by
  have hb : (x:E) ∈ (⊥ : IntermediateField K E) :=
    (IsGalois.mem_bot_iff_fixed _).mpr (fun σ => congrArg (fun a : 𝓞 E => (a:E)) (h σ))
  rw [IntermediateField.mem_bot] at hb
  obtain ⟨a,ha⟩ := hb
  have hi : IsIntegral ℤ a := by
    rw [←isIntegral_algebraMap_iff (B:=E),ha]
    exact x.property
  exact ⟨⟨a,hi⟩,RingOfIntegers.ext ha⟩

variable (I : Ideal (𝓞 E))
abbrev extension := Ideal.map (algebraMap (𝓞 K) (𝓞 E)) (I.comap (algebraMap (𝓞 K) (𝓞 E)))

theorem down {x : 𝓞 E} (hx : x ∈ I) (h : ∀ σ : Gal(E/K), act σ x = x) :
    x ∈ extension K I := by
  obtain ⟨a,rfl⟩ := fixed K h
  exact Ideal.mem_map_of_mem _ hx

variable (stab : ∀ σ : Gal(E/K), ∀ x ∈ I, act σ x ∈ I)
include stab

omit [NumberField K] [IsGalois K E] in
theorem trace_mem_aux {x : 𝓞 E} (hx : x ∈ I) :
    ∑ σ : Gal(E/K), act σ x ∈ I :=
  I.sum_mem fun σ _ => stab σ x hx

theorem trace_mem {x : 𝓞 E} (hx : x ∈ I) :
    ∑ σ : Gal(E/K), act σ x ∈ extension K I := by
  classical
  refine down K I (trace_mem_aux K I stab hx) ?_
  intro σ
  rw [map_sum]
  simp only [← act_mul]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Gal(E/K) => act τ x)

theorem norm_mem {x : 𝓞 E} (hx : x ∈ I) :
    ∏ σ : Gal(E/K), act σ x ∈ extension K I := by
  classical
  refine down K I ?_ ?_
  · rw [←mul_prod_erase _ _ (mem_univ (1 : Gal(E/K)))]
    exact I.mul_mem_right _ (stab 1 x hx)
  intro σ
  rw [map_prod]
  simp only [← act_mul]
  exact Equiv.prod_comp (Equiv.mulLeft σ) (fun τ : Gal(E/K) => act τ x)

omit stab [NumberField K] [IsGalois K E] in
theorem fourier {p : ℕ} {z t : 𝓞 E} (hz : z^p=1) (ht : t*z=1)
    (sep : ∀ σ : Gal(E/K), act σ z = z → σ=1) (x : 𝓞 E) :
    ∑ i ∈ range p, t^i*(∑ σ : Gal(E/K), act σ (z^i*x)) = p*x := by
  classical
  simp only [map_mul,map_pow,mul_sum,←mul_assoc,←mul_pow]
  rw [sum_comm,sum_eq_single (1 : Gal(E/K))]
  · change ∑ i ∈ range p, (t*z)^i*x = p*x
    simp [ht]
  · intro σ _ hn
    have ne : t * act σ z ≠ 1 := by
      intro e
      exact hn (sep σ (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ht) (e.trans ht.symm)))
    have one : (t * act σ z)^p = 1 := by
      rw [mul_pow,←map_pow,hz,map_one,mul_one]
      simpa [mul_pow,hz] using congrArg (· ^ p) ht
    have zero := (mul_eq_zero.mp ((geom_sum_mul (t*act σ z) p).trans
      (sub_eq_zero.mpr one))).resolve_right (sub_ne_zero.mpr ne)
    rw [←sum_mul,zero,zero_mul]
  · simp

variable {p : ℕ}
theorem prime_mul {z t : 𝓞 E} (hz : z^p=1) (ht : t*z=1)
    (sep : ∀ σ : Gal(E/K), act σ z = z → σ=1) {x : 𝓞 E} (hx : x ∈ I) :
    (p:𝓞 E)*x ∈ extension K I := by
  rw [←fourier K hz ht sep x]
  exact (extension K I).sum_mem fun i _ =>
    (extension K I).mul_mem_left _ (trace_mem K I stab (I.mul_mem_left _ hx))

theorem descended {z t : 𝓞 E} (hz : z^p=1) (ht : t*z=1)
    (sep : ∀ σ : Gal(E/K), act σ z = z → σ=1)
    (cop : ∃ u ∈ I, (p:𝓞 E) ∣ 1-u) :
    extension K I = I := by
  classical
  refine le_antisymm Ideal.map_comap_le ?_
  obtain ⟨u,hu,b,hb⟩ := cop
  let V := ∏ σ : Gal(E/K), act σ u
  let R := Ideal.span ({(p:𝓞 E)} : Set (𝓞 E))
  let f := Ideal.Quotient.mk R
  have eu (σ : Gal(E/K)) : f (act σ u) = 1 := by
    have h := congrArg (act σ) hb
    rw [map_sub,map_one,map_mul,map_natCast] at h
    have zero : f (1-act σ u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ⟨_,h⟩)
    rwa [map_sub,map_one,sub_eq_zero,eq_comm] at zero
  have hv : (p:𝓞 E) ∣ 1-V := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (1-V) = 0
    simp [V,map_prod,eu]
  obtain ⟨w,hw⟩ := hv
  intro x hx
  have a := (extension K I).mul_mem_left w (prime_mul K I stab hz ht sep hx)
  have d := (extension K I).mul_mem_left x (norm_mem K I stab hu)
  have sum := (extension K I).add_mem a d
  change w * ((p:𝓞 E)*x) + x*V ∈ _ at sum
  rwa [←mul_assoc,mul_comm w,←hw,sub_mul,one_mul,mul_comm V,sub_add_cancel] at sum

#print axioms fixed
#print axioms fourier
#print axioms descended
end
end Proofs.Beal.VariableConductorTrace
