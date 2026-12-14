module

public import Proofs.Beal.VariableSplitInflation
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Tactic

/-! # Cyclic descent of a fixed power class

For a lift H inverting the 29th roots of unity and centralizing
the relative Galois group, symmetrize before applying Hilbert 90.
The norm of the initial ratio root can be any 29th root of unity.
The symmetrized root has norm one.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitHilbert
open VariableCover VariableDetection VariableLocalization VariableSplitInflation
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 1300000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  [FiniteDimensional E L] [IsGalois E L]

omit [IsGalois E L] in
theorem norm_root (τ : Gal(L/E)) (w : Lˣ) {v : L}
    (eq : τ (w:L) = (w:L)*v^29) : (∏ g : Gal(L/E), g v)^29 = 1 := by
  have h : ∏ g : Gal(L/E), g (τ (w:L)) = ∏ g : Gal(L/E), g (w:L) :=
    Equiv.prod_comp (Equiv.mulRight τ) (fun g => g (w:L))
  rw [eq] at h
  simp only [map_mul,map_pow,Finset.prod_mul_distrib,Finset.prod_pow] at h
  have ne : ∏ g : Gal(L/E), g (w:L) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun g _ => (map_ne_zero_iff g g.injective).mpr w.ne_zero)
  exact mul_left_cancel₀ ne (h.trans (mul_one _).symm)

theorem norm_symm {H : L ≃+* L}
    (hc : ∀ (g : Gal(L/E)) (x : L), H (g x) = g (H x))
    {ξ : L} (hξ : IsPrimitiveRoot ξ 29) (hi : H ξ = ξ⁻¹)
    {v : L} (hv : (∏ g : Gal(L/E), g v)^29 = 1) :
    Algebra.norm E (v*H v) = 1 := by
  have e := inverse_root hξ hi hv
  have ne : (∏ g : Gal(L/E), g v) ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 29 ≠ 0)] at hv
    exact zero_ne_one hv
  apply (algebraMap E L).injective
  rw [Algebra.norm_eq_prod_automorphisms,map_one]
  simp only [map_mul,Finset.prod_mul_distrib,←hc]
  rw [←map_prod,e,mul_inv_cancel₀ ne]

variable {τ : Gal(L/E)} (gen : ∀ g, g ∈ Subgroup.zpowers τ)

include gen in
theorem invariant {x : L} (h : τ x = x) : ∃ a : E, algebraMap E L a = x := by
  apply IntermediateField.mem_bot.mp
  rw [IsGalois.mem_bot_iff_fixed]
  intro g
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff g τ).mp
    ((isOfFinOrder_of_finite τ).mem_powers_iff_mem_zpowers.mpr (gen g))
  rw [←hn]
  clear hn
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ,AlgEquiv.mul_apply,h,ih]

variable [IsCyclic Gal(L/E)]

include gen in
theorem descend {H : L ≃+* L}
    (hc : ∀ (g : Gal(L/E)) (x : L), H (g x) = g (H x))
    {ξ : L} (hξ : IsPrimitiveRoot ξ 29) (hi : H ξ = ξ⁻¹)
    {c : PowerClasses 29 L} (fixed : act τ.toRingEquiv c = c)
    (pos : act H c = c) :
    ∃ y : Eˣ, res E L (powerClass 29 y) = c := by
  obtain ⟨w,rfl⟩ := onto c
  rw [component,VariableR203Principal.eq_class] at fixed
  obtain ⟨v,hv⟩ := fixed
  change τ (w:L) = (w:L)*v^29 at hv
  have hn := norm_symm hc hξ hi (norm_root τ w hv)
  obtain ⟨z,hz⟩ := groupCohomology.exists_div_of_norm_eq_one gen hn
  let u := w * Units.map H.toMonoidHom w
  have tw : τ (u:L) = (u:L)*(v*H v)^29 := by
    change τ ((w:L)*H (w:L)) = (w:L)*H (w:L)*(v*H v)^29
    rw [map_mul,←hc,hv,map_mul,map_pow,mul_pow]
    ring
  have eq : τ ((u:L)*(z:L)^29) = (u:L)*(z:L)^29 := by
    rw [map_mul,map_pow,tw,mul_assoc,←mul_pow,←hz,div_mul_cancel₀ _
      ((map_ne_zero_iff τ τ.injective).mpr z.ne_zero)]
  obtain ⟨y,hy⟩ := invariant gen eq
  have ne : y ≠ 0 := by
    intro h
    rw [h,map_zero] at hy
    exact mul_ne_zero u.ne_zero (pow_ne_zero _ z.ne_zero) hy.symm
  let a := Units.mk0 y ne
  have he : res E L (powerClass 29 a) = powerClass 29 u := by
    change powerClass 29 (extUnit E L a) = _
    exact VariableR203Principal.eq_class.mpr ⟨(z:L),hy⟩
  have hu : powerClass 29 u = powerClass 29 w * powerClass 29 w := by
    rw [show u = w * Units.map H.toMonoidHom w from rfl,map_mul,←component,pos]
  exact ⟨a^15,by rw [map_pow,map_pow,he,hu,halves]⟩

#print axioms norm_root
#print axioms norm_symm
#print axioms invariant
#print axioms descend
end
end Proofs.Beal.VariableSplitHilbert
