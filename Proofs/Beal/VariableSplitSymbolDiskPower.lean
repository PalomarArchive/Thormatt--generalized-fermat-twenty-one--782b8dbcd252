module

public import Proofs.Beal.VariableSplitSymbolTuple
public import Proofs.Beal.VariableSplitSymbolSpecialize
public import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic

/-! # A generic Kummer representative is a power on each good formal disk

At a residue point where none of the five basic factors vanishes,
the tuple lifts to the fraction field M of the formal disk. Hence every
automorphism over M kills the generic character on restriction. The
image of the Kummer root belongs to M by Galois descent.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolDiskPower
open VariableSplitSymbolCochain VariableSplitSymbolSwap
open VariableSplitSymbolFiveChange VariableSplitSymbolExtension
open VariableSplitSymbolDisk VariableSplitSymbolSpecialize VariableSplitSymbolParameters
open VariableSplitCocycle (alternating)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

variable {q : ℕ} [Fact q.Prime]

private theorem at_one {L Γ : Type*} [Field L] [Group Γ] [MulSemiringAction Γ L]
    {ξ : L} (d : Five q Γ ξ) : d.χ 1 = 0 := by
  have h {u v w : L} (e : Data q Γ ξ u v w) : C e 1 = 0 := by
    have hm : e.m 1 = 0 := by simpa using (e.m_mul 1 1).symm
    have hc : e.c 1 = 0 := by simpa [hm] using e.c_mul 1 1
    rw [C,alternating,hc,hm,zero_mul,zero_div,zero_add]
  rw [Five.χ,h,h,h,h,h]
  simp

section BaseChange
variable {B Ω M : Type*} [Field B] [Field Ω] [Field M] [Algebra B Ω]
  [IsAlgClosure B Ω] [Algebra B M] [CharZero M]

theorem power_of_tuple {ζ X Y H : B}
    (d : Five q Gal(Ω/B) (algebraMap B Ω ζ)) (dx : d.x^q = algebraMap B Ω X)
    (dy : d.y^q = algebraMap B Ω Y) {z : Ω} (hz : z^q = algebraMap B Ω H)
    (rep : ∀ g : Gal(Ω/B), g z = (algebraMap B Ω ζ)^(d.χ g).val * z)
    {ξ : M} (e : Five q Gal(M/B) ξ) (he : ξ = algebraMap B M ζ)
    (ex : e.x^q = algebraMap B M X) (ey : e.y^q = algebraMap B M Y) :
    ∃ w : M, algebraMap B M H = w^q := by
  let f : Ω →ₐ[B] AlgebraicClosure M := IsAlgClosed.lift
  let : Algebra Ω (AlgebraicClosure M) := f.toRingHom.toAlgebra
  let : IsScalarTower B Ω (AlgebraicClosure M) :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have hf (b : B) : f.toRingHom (algebraMap B Ω b) =
      algebraMap B (AlgebraicClosure M) b := f.commutes b
  have hm (b : B) : algebraMap M (AlgebraicClosure M) (algebraMap B M b) =
      algebraMap B (AlgebraicClosure M) b :=
    (IsScalarTower.algebraMap_apply B M _ b).symm
  have fix (b : B) (a : Gal(AlgebraicClosure M/B)) :
      a • algebraMap B (AlgebraicClosure M) b = algebraMap B (AlgebraicClosure M) b := a.commutes b
  have fixed (r : Gal(AlgebraicClosure M/M)) : r (f.toRingHom z) = f.toRingHom z := by
    let s := r.restrictScalars B
    let t := s.restrictNormal Ω
    have ht (x : Ω) : s • f.toRingHom x = f.toRingHom (t • x) :=
      (s.restrictNormal_commutes Ω x).symm
    have hs (x : M) : s • algebraMap M (AlgebraicClosure M) x =
        algebraMap M (AlgebraicClosure M) ((1 : Gal(M/B)) • x) := r.commutes x
    obtain ⟨D,Dx,Dy,De⟩ := map_tuple f.toRingHom d
      (fun a => by rw [hf,fix]) (fun a => by rw [dx,hf,fix]) (fun a => by rw [dy,hf,fix]) ht
    obtain ⟨E,Ex,Ey,Ee⟩ := map_tuple (algebraMap M (AlgebraicClosure M)) e
      (fun a => by rw [he,hm,fix]) (fun a => by rw [ex,hm,fix]) (fun a => by rw [ey,hm,fix]) hs
    have ht0 : d.χ t = 0 := by
      rw [←De,change_of_eq E D (by rw [he,hm,hf])
        (by rw [Ex,Dx,ex,dx,hm,hf]) (by rw [Ey,Dy,ey,dy,hm,hf]),Ee,at_one]
    change s • f.toRingHom z = _
    rw [ht]
    change f.toRingHom (t z) = _
    rw [rep,ht0,ZMod.val_zero,pow_zero,one_mul]
  obtain ⟨w,hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  refine ⟨w,(algebraMap M (AlgebraicClosure M)).injective ?_⟩
  rw [map_pow,hw,←map_pow,hz,hm,hf]

end BaseChange

variable {k Ω L : Type*} [Field k] [Field Ω] [Field L] [CharZero L] [IsAlgClosed L]
  [Algebra (K k) Ω] [IsAlgClosure (K k) Ω] {ζ : k} {H : K k}

theorem power
    (d : Five q Gal(Ω/K k) (algebraMap (K k) Ω (ground k ζ)))
    (dx : d.x^q = algebraMap (K k) Ω (coord k 0))
    (dy : d.y^q = algebraMap (K k) Ω (coord k 1))
    {z : Ω} (hz : z^q = algebraMap (K k) Ω H)
    (rep : ∀ g : Gal(Ω/K k), g z = (algebraMap (K k) Ω (ground k ζ))^(d.χ g).val * z)
    (ι : k →+* L) (u : I → L) (nx : u 0 ≠ 0) (ny : u 1 ≠ 0)
    (na : 1-u 0 ≠ 0) (nb : 1-u 1 ≠ 0) (nt : u 0-u 1 ≠ 0) :
    ∃ w : F L, emb ι u H = w^q := by
  have p : IsPrimitiveRoot ζ q :=
    (d.X.prim.of_map_of_injective (algebraMap (K k) Ω).injective).of_map_of_injective
      (ground k).injective
  have fix (x : L) (g : Gal(L/L)) : g • x = x := g.commutes x
  obtain ⟨d₁,x₁,y₁⟩ := VariableSplitSymbolTuple.tuple
    (p.map_of_injective ι.injective) (fix _) (fix _) (fix _) nx ny na nb nt
  let : Algebra (K k) (F L) := (emb ι u).toAlgebra
  have he : const L (ι ζ) = algebraMap (K k) (F L) (ground k ζ) := (emb_ground ι u ζ).symm
  have h (v : K k) (t : Gal(F L/K k)) :
      t • algebraMap (K k) (F L) v = algebraMap (K k) (F L) v := t.commutes v
  have rx : Reads (algebraMap (K k) (F L) (coord k 0)) (d₁.x^q) := x₁.symm ▸ read_coord ι u 0
  have ry : Reads (algebraMap (K k) (F L) (coord k 1)) (d₁.y^q) := y₁.symm ▸ read_coord ι u 1
  obtain ⟨e,ex,ey,_⟩ := lift_five d₁
    (Δ := Gal(F L/K k)) (fun t => by rw [he,h]) (h _) (h _) rx ry
  have : CharZero (F L) := charZero_of_injective_ringHom (const L).injective
  exact power_of_tuple d dx dy hz rep e he ex ey

#print axioms power_of_tuple
#print axioms power
end
end Proofs.Beal.VariableSplitSymbolDiskPower
