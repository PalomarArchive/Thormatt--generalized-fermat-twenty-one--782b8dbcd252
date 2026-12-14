module

public import Proofs.Beal.VariableSplitSymbolCoordinate
public import Proofs.Beal.VariableOrbitSymbolRestriction
import Mathlib.Tactic

/-! # Evaluating a formal exterior relation on any two automorphisms

A boundary certificate can be stated entirely over the base field.
Use additive coordinates to produce the first Kummer character from
the actual radical and identify the second and both symbol characters.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSymbolExterior
open VariableSplitSymbolCochain VariableSplitSymbolCoordinate
open VariableOrbitSymbolKummer VariableSplitCocycle
noncomputable section
variable {ℓ : ℕ} [Fact ℓ.Prime]
set_option maxHeartbeats 1000000

variable {E M : Type*} [Field E] [Field M] [Algebra E M] {I : Type*} [Fintype I]

def Boundary (A : I → E) (a : I → ZMod ℓ) (w y : E) : Prop :=
  ∀ φ ψ : E → ZMod ℓ, Functional φ → Functional ψ →
    ∑ i, a i * (φ (A i) * ψ (1-A i) - φ (1-A i) * ψ (A i)) =
      φ w * ψ y - φ y * ψ w

theorem identify {ξ : E} (prim : IsPrimitiveRoot ξ ℓ)
    {g : Gal(M/E)} {φ : E → ZMod ℓ}
    (spec : ∀ x r, r^ℓ = algebraMap E M x →
      g r = (algebraMap E M ξ)^(φ x).val * r)
    {k : ZMod ℓ} {r : M} {x : E} (hr : r^ℓ = algebraMap E M x)
    (nz : r ≠ 0) (e : g r = (algebraMap E M ξ)^k.val * r) : k = φ x := by
  apply VariableSplitSymbolCochain.unique (prim.map_of_injective (algebraMap E M).injective)
  apply mul_right_cancel₀ nz
  rw [←e,spec x r hr]

theorem relation [Algebra.IsAlgebraic E M] {ξ : E} (prim : IsPrimitiveRoot ξ ℓ)
    {A : I → E} {a : I → ZMod ℓ} {w : E} {y : Eˣ}
    (bound : Boundary A a w (y:E)) {u : M} (hu : u^ℓ = algebraMap E M w)
    {η : Gal(M/E) → ZMod ℓ} (hy : Represents (algebraMap E M ξ) η y)
    {α β γ : I → M}
    (D : ∀ i, Data ℓ Gal(M/E) (algebraMap E M ξ) (α i) (β i) (γ i))
    (root : ∀ i, α i ^ ℓ = algebraMap E M (A i)) :
    ∃ T : Gal(M/E) → ZMod ℓ,
      (∀ g, g u = (algebraMap E M ξ)^(T g).val * u) ∧
      ∀ g t, ∑ i, a i * wedge (D i).m (D i).n g t = wedge T η g t := by
  choose φ hφ spec using fun g : Gal(M/E) => coordinate prim g
  have hm (g : Gal(M/E)) (i : I) : (D i).m g = φ g (A i) :=
    identify prim (spec g) (root i) (D i).a ((D i).m_spec g)
  have hn (g : Gal(M/E)) (i : I) : (D i).n g = φ g (1-A i) := by
    apply identify prim (spec g) _ (D i).b ((D i).n_spec g)
    rw [(D i).pair,root,map_sub,map_one]
  obtain ⟨r,hr,act⟩ := hy
  have nz : r ≠ 0 := by
    intro e
    rw [e,zero_pow (NeZero.ne ℓ)] at hr
    exact y.ne_zero ((algebraMap E M).map_eq_zero_iff.mp hr)
  have he (g : Gal(M/E)) : η g = φ g (y:E) := identify prim (spec g) hr.symm nz (act g)
  refine ⟨fun g => φ g w,fun g => spec g w u hu,fun g t => ?_⟩
  simp only [wedge,hm,hn,he]
  exact bound _ _ (hφ g) (hφ t)

#print axioms identify
#print axioms relation

end
end Proofs.Beal.VariableOrbitSymbolExterior
