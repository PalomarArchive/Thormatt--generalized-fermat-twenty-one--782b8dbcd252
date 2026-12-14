module

public import Proofs.Beal.VariableSplitUnitLocalData
public import Proofs.Beal.VariableSplitUnitFixedRoot
import Mathlib.Tactic

/-! # A real additive lift on all global factors

Extend the given automorphism on the first radicals to an algebraic
closure of their field. For a global factor x, take the unique fixed
29th root of x·bar(x). The resulting multiplicative function agrees
with the products of paired radicals on the two entries of every row.
After local embedding and evaluation by the torsion coordinate, it
gives twice an additive, conjugation-invariant lift. No real basis or
independence of the global factors is needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitRealLift
open VariableR203OrbitUnits VariableSplitUnitAction VariableSplitUnitObstruction
open VariableSplitUnitClosed VariableSplitUnitLocalData VariableSplitSymbolTorsionLift
open VariableSplitFiltrationStep
open VariableSplitUnitTorsion (bar)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

def X (k : J) : E := b k.1 (A k.2)

theorem bar_sq (x : E) : b bar (b bar x) = x := by
  rw [←AlgEquiv.mul_apply,←map_mul,show bar*bar = 1 by decide,map_one]
  rfl

theorem bar_inv : b bar ξ = ξ⁻¹ := by
  rw [b_ξ]
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ,show bar.2.val.val + 1 = 29 by decide]
  exact VariableR203Kernel.hξ.pow_eq_one

theorem X_flip (k : J) : X (flip k) = b bar (X k) := by
  rw [X,VariableSplitUnitLocalData.flip,X]
  exact DFunLike.congr_fun (map_mul b bar k.1) _

theorem flip_flip (k : J) : flip (flip k) = k := by
  simp only [VariableSplitUnitLocalData.flip,←mul_assoc,show bar*bar = 1 by decide,one_mul]

theorem X_ne (k : J) : X k ≠ 0 :=
  (map_ne_zero_iff _ (b k.1).injective).mpr (terms k.2).1

theorem Y_ne (k : J) : 1-X k ≠ 0 :=
  sub_ne_zero.mpr fun e => (terms k.2).2.1 ((b k.1).injective (e.symm.trans (map_one _).symm))

private theorem canonical {F : Type*} [Field F] [IsAlgClosed F]
    (i : E →+* F) (σ : F ≃+* F) (ext : ∀ x, σ (i x) = i (b bar x)) :
    ∃ s : E → F, (∀ x, (s x)^29 = i (x*b bar x)) ∧
      (∀ x y, s (x*y) = s x*s y) ∧ (∀ x, s (b bar x) = s x) ∧
      ∀ x y, y^29 = i (x*b bar x) → σ y = y → s x = y := by
  have inv : σ (i ξ) = (i ξ)⁻¹ := by rw [ext,bar_inv,map_inv₀]
  have prim := VariableR203Kernel.hξ.map_of_injective i.injective
  have fixed (x : E) : σ (i (x*b bar x)) = i (x*b bar x) := by
    rw [ext,map_mul (b bar),bar_sq,mul_comm]
  choose s hs using fun x => (VariableSplitUnitFixedRoot.fixed prim inv
    (by decide : Odd 29) (fixed x)).exists
  have eq (x : E) (y : F) (e : y^29 = i (x*b bar x)) (f : σ y = y) : s x = y :=
    VariableSplitUnitFixedRoot.unique prim inv (by decide) (hs x).2 f ((hs x).1.trans e.symm)
  refine ⟨s,fun x => (hs x).1,?_,?_,eq⟩
  · intro x y
    apply eq
    · rw [mul_pow,(hs x).1,(hs y).1,←map_mul,mul_mul_mul_comm,map_mul (b bar)]
    · rw [map_mul,(hs x).2,(hs y).2]
  · intro x
    exact eq _ _ (by rw [(hs x).1,bar_sq,mul_comm]) (hs x).2

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {ι : E →+* K}
  {α β : J → Ω}

theorem roots [IsAlgClosed Ω] (h : RealRoots ι α β) :
    ∃ s : E → Ω, (∀ x, (s x)^29 = algebraMap K Ω (ι (x*b bar x))) ∧
      (∀ x y, s (x*y) = s x*s y) ∧ (∀ x, s (b bar x) = s x) ∧
      (∀ k, s (X k) = α k * α (flip k)) ∧
      ∀ k, s (1-X k) = β k * β (flip k) := by
  obtain ⟨M,fm,am,σ,e,u,v,ex,ext,hu,hv,au,av,eu,ev⟩ := h
  let F := AlgebraicClosure M
  let j := algebraMap M F
  let i := j.comp (algebraMap E M)
  let t := IsAlgClosure.equivOfEquiv F F σ
  have lift (x : M) : t (j x) = j (σ x) :=
    IsAlgClosure.equivOfEquiv_algebraMap F F σ x
  have te (x : E) : t (i x) = i (b bar x) := by rw [RingHom.comp_apply,lift,ext]; rfl
  obtain ⟨s,p,m,r,uniq⟩ := canonical i t te
  let : Algebra M Ω := e.toAlgebra
  let l : F →ₐ[M] Ω := IsAlgClosed.lift
  have le (x : M) : l (j x) = e x := l.commutes x
  have pair (x : J → E) (w : J → M)
      (px : ∀ k, w k ^ 29 = algebraMap E M (x k)) (fx : ∀ k, x (flip k) = b bar (x k))
      (aw : ∀ k, σ (w k) = w (flip k)) (k : J) :
      l (s (x k)) = e (w k) * e (w (flip k)) := by
    have f : s (x k) = j (w k*w (flip k)) := by
      apply uniq
      · rw [←map_pow,mul_pow,px,px,fx,←map_mul]; rfl
      · rw [lift,map_mul,aw,aw,flip_flip,mul_comm]
    rw [f,le,map_mul]
  refine ⟨fun x => l (s x),?_,fun x y => by simp only [m,map_mul],fun x => by simp only [r],?_,?_⟩
  · intro x
    rw [←map_pow,p,RingHom.comp_apply,le,ex]
  · intro k
    exact (pair X u hu X_flip au k).trans (by rw [eu,eu])
  · intro k
    have fy (z : J) : 1-X (flip z) = b bar (1-X z) := by rw [map_sub,map_one,X_flip]
    exact (pair (fun z => 1-X z) v hv fy av k).trans (by rw [ev,ev])


theorem entries (h : RealRoots ι α β) (k : J) :
    Rad 29 K (α k) ∧ Rad 29 K (β k) := by
  obtain ⟨M,fm,am,σ,e,u,v,ex,_,hu,hv,_,_,eu,ev⟩ := h
  refine ⟨⟨_,(map_ne_zero_iff ι ι.injective).mpr (X_ne k),?_⟩,
    ⟨_,(map_ne_zero_iff ι ι.injective).mpr (Y_ne k),?_⟩⟩
  · rw [←eu,←map_pow,hu,ex]; rfl
  · rw [←ev,←map_pow,hv,ex]; rfl

structure EvenLift (h : Base ι) (φ : E → ZMod (29^2)) : Prop where
  lin : Character φ
  stable : ∀ x, φ (b bar x) = φ x
  red_real : ∀ {x}, x ≠ 0 → 2 * red (φ x) = h.R (ι x) + h.R (ι (b bar x))

theorem lift [IsAlgClosed Ω] (h : Base ι) {r : Ω → ZMod (29^2)}
    (hr : Lift h.R r) (d : RealRoots ι α β) :
    ∃ φ : E → ZMod (29^2), EvenLift h φ ∧
      (∀ k, r (α k) + r (α (flip k)) = 2 * φ (X k)) ∧
      ∀ k, r (β k) + r (β (flip k)) = 2 * φ (1-X k) := by
  obtain ⟨s,p,m,e,pa,pb⟩ := roots d
  have nz {x : E} (nx : x ≠ 0) : ι (x*b bar x) ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr
      (mul_ne_zero nx ((map_ne_zero_iff _ (b bar).injective).mpr nx))
  have rad {x : E} (nx : x ≠ 0) : Rad 29 K (s x) := ⟨_,nz nx,p x⟩
  let φ := fun x : E => (421:ZMod (29^2)) * r (s x)
  have eq (x : E) : 2 * φ x = r (s x) := by
    rw [show φ x = 421 * r (s x) from rfl,←mul_assoc,show (2:ZMod (29^2))*421 = 1 by decide,one_mul]
  refine ⟨φ,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x y nx ny
    simp only [φ,m,hr.mul (rad nx) (rad ny),mul_add]
  · intro x
    simp only [φ,e]
  · intro x nx
    have u := congrArg red (eq x)
    rw [map_mul,map_ofNat,hr.reduce (nz nx) (p x),map_mul ι,h.add
      ((map_ne_zero_iff ι ι.injective).mpr nx)
      ((map_ne_zero_iff ι ι.injective).mpr ((map_ne_zero_iff _ (b bar).injective).mpr nx))] at u
    exact u
  · intro k
    rw [eq,pa,hr.mul (entries d k).1 (entries d (flip k)).1]
  · intro k
    rw [eq,pb,hr.mul (entries d k).2 (entries d (flip k)).2]

#print axioms roots
#print axioms lift
end
end Proofs.Beal.VariableSplitUnitRealLift
