module

public import Proofs.Beal.VariableSplitSymbolFiveChange
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Defs
import Mathlib.Tactic

/-! # Five-term vanishing over field extensions

Embed an algebraic closure of the base into an algebraic closure of
the extension. An automorphism over the base extends to the latter
and restricts to the former. Independence of compatible choices of
roots compares the two evaluations there.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolExtension
open VariableSplitSymbolProduct VariableSplitSymbolCochain
open VariableSplitSymbolSwap VariableSplitSymbolFiveChange
open VariableSplitCocycle (alternating)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

variable {q : ℕ} [Fact q.Prime]

section Map
variable {L M : Type*} [Field L] [Field M]
    {Γ Δ : Type*} [Group Γ] [Group Δ] [MulSemiringAction Γ L]
    [MulSemiringAction Δ M] {ξ : L} (f : L →+* M)

omit [Fact q.Prime] in
private theorem data {u v w : L} (d : Data q Γ ξ u v w)
    (fix : ∀ t : Δ, t • f ξ = f ξ)
    (fu : ∀ t : Δ, t • f (u^q) = f (u^q)) :
    Data q Δ (f ξ) (f u) (f v) (f w) where
  prim := d.prim.map_of_injective f.injective
  fix := fix
  a := (map_ne_zero_iff f f.injective).mpr d.a
  b := (map_ne_zero_iff f f.injective).mpr d.b
  pair := by rw [←map_pow,d.pair,map_sub,map_one,map_pow]
  invariant t := by rw [←map_pow,fu]
  root := by rw [←map_pow,d.root,map_div₀,map_G,map_G,map_one]

private theorem mapped {u v w : L} {u' v' w' : M} (d : Data q Γ ξ u v w)
    (e : Data q Δ (f ξ) u' v' w') (hu : f u = u') (hv : f v = v') (hw : f w = w')
    {s : Δ} {g : Γ} (he : ∀ z : L, s • f z = f (g • z)) :
    C e s = C d g := by
  subst u' v' w'
  obtain ⟨m,n,c⟩ := VariableSplitSymbolTransport.mapped d f rfl e he
  rw [C,C,alternating,alternating,c,m,n]

theorem map_tuple (d : Five q Γ ξ)
    (fix : ∀ t : Δ, t • f ξ = f ξ)
    (hx : ∀ t : Δ, t • f (d.x^q) = f (d.x^q))
    (hy : ∀ t : Δ, t • f (d.y^q) = f (d.y^q))
    {s : Δ} {g : Γ} (he : ∀ z : L, s • f z = f (g • z)) :
    ∃ e : Five q Δ (f ξ), e.x^q = f (d.x^q) ∧ e.y^q = f (d.y^q) ∧ e.χ s = d.χ g := by
  have ha : ∀ t : Δ, t • f (d.a^q) = f (d.a^q) := fun t => by
    rw [d.X.pair,map_sub,map_one,smul_sub,smul_one,hx]
  have hb : ∀ t : Δ, t • f (d.b^q) = f (d.b^q) := fun t => by
    rw [d.Y.pair,map_sub,map_one,smul_sub,smul_one,hy]
  have hd {u v : L} (hu : ∀ t : Δ, t • f (u^q) = f (u^q))
      (hv : ∀ t : Δ, t • f (v^q) = f (v^q)) (t : Δ) :
      t • f ((u/v)^q) = f ((u/v)^q) := by
    rw [div_pow,map_div₀,div_eq_mul_inv,smul_mul',smul_inv'',hu,hv]
  have hm {u v : L} (hu : ∀ t : Δ, t • f (u^q) = f (u^q))
      (hv : ∀ t : Δ, t • f (v^q) = f (v^q)) (t : Δ) :
      t • f ((u*v)^q) = f ((u*v)^q) := by rw [mul_pow,map_mul,smul_mul',hu,hv]
  let e : Five q Δ (f ξ) := {
    x := f d.x, y := f d.y, a := f d.a, b := f d.b, t := f d.t
    γX := f d.γX, γY := f d.γY, γR := f d.γR, γS := f d.γS, γZ := f d.γZ
    X := data f d.X fix hx
    Y := data f d.Y fix hy
    R := by simpa only [map_div₀] using data f d.R fix (hd hy hx)
    S := by simpa only [map_div₀,map_mul] using data f d.S fix (hd (hm hy ha) (hm hx hb))
    Z := by simpa only [map_div₀] using data f d.Z fix (hd ha hb) }
  refine ⟨e,(map_pow f d.x q).symm,(map_pow f d.y q).symm,?_⟩
  rw [Five.χ,Five.χ,mapped f d.X e.X rfl rfl rfl he,mapped f d.Y e.Y rfl rfl rfl he,
    mapped f d.R e.R (map_div₀ f _ _) (map_div₀ f _ _) rfl he,
    mapped f d.S e.S (by simp only [map_div₀,map_mul]; rfl)
      (by simp only [map_div₀,map_mul]; rfl) rfl he,
    mapped f d.Z e.Z (map_div₀ f _ _) (map_div₀ f _ _) rfl he]
end Map

variable {K Ω M : Type*} [Field K] [Field Ω] [Field M] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra K M]

/-- Lift an arbitrary automorphism to the common overfield. -/
private theorem lift_automorphism (g : Gal(M/K)) :
    ∃ s : Gal(AlgebraicClosure M/K), ∀ x : M,
      s (algebraMap M (AlgebraicClosure M) x) = algebraMap M (AlgebraicClosure M) (g x) := by
  let r := IsAlgClosure.equivOfEquiv (AlgebraicClosure M) (AlgebraicClosure M) g.toRingEquiv
  have h (x : M) : r (algebraMap M (AlgebraicClosure M) x) =
      algebraMap M (AlgebraicClosure M) (g x) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ g.toRingEquiv x
  have hs (x : K) : r (algebraMap K (AlgebraicClosure M) x) =
      algebraMap K (AlgebraicClosure M) x := by
    rw [IsScalarTower.algebraMap_apply K M (AlgebraicClosure M),h,g.commutes]
  exact ⟨{ r with commutes' := hs },h⟩

/-- It suffices to check one compatible tuple in one algebraic closure
of the base. No algebraicity condition on the extension M is needed. -/
theorem extend {ζ X Y : K}
    (d : Five q Gal(Ω/K) (algebraMap K Ω ζ)) (dx : d.x^q = algebraMap K Ω X)
    (dy : d.y^q = algebraMap K Ω Y) (vanish : ∀ g, d.χ g = 0)
    {ξ : M} (e : Five q Gal(M/K) ξ) (he : ξ = algebraMap K M ζ)
    (ex : e.x^q = algebraMap K M X) (ey : e.y^q = algebraMap K M Y)
    (g : Gal(M/K)) : e.χ g = 0 := by
  obtain ⟨s,hs⟩ := lift_automorphism g
  let f : Ω →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  let : Algebra Ω (AlgebraicClosure M) := f.toRingHom.toAlgebra
  let : IsScalarTower K Ω (AlgebraicClosure M) :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let t := s.restrictNormal Ω
  have ht (x : Ω) : s • f.toRingHom x = f.toRingHom (t • x) :=
    (s.restrictNormal_commutes Ω x).symm
  have hf (z : K) : f.toRingHom (algebraMap K Ω z) =
      algebraMap K (AlgebraicClosure M) z := f.commutes z
  have hm (z : K) : algebraMap M (AlgebraicClosure M) (algebraMap K M z) =
      algebraMap K (AlgebraicClosure M) z :=
    (IsScalarTower.algebraMap_apply K M _ z).symm
  have fix (z : K) (a : Gal(AlgebraicClosure M/K)) :
      a • algebraMap K (AlgebraicClosure M) z = algebraMap K (AlgebraicClosure M) z := a.commutes z
  obtain ⟨D,Dx,Dy,De⟩ := map_tuple f.toRingHom d
    (fun a => by rw [hf,fix]) (fun a => by rw [dx,hf,fix]) (fun a => by rw [dy,hf,fix]) ht
  obtain ⟨E,Ex,Ey,Ee⟩ := map_tuple (algebraMap M (AlgebraicClosure M)) e
    (s := s) (g := g) (fun a => by rw [he,hm,fix])
    (fun a => by rw [ex,hm,fix]) (fun a => by rw [ey,hm,fix]) hs
  rw [←Ee,change_of_eq D E (by rw [he,hm,hf])
    (by rw [Ex,Dx,ex,dx,hm,hf]) (by rw [Ey,Dy,ey,dy,hm,hf]),De,vanish]

#print axioms extend
end
end Proofs.Beal.VariableSplitSymbolExtension
