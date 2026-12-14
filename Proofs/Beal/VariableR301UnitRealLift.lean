module

public import Proofs.Beal.VariableR301UnitFixedRoot
public import Proofs.Beal.VariableR301UnitLocalData
import Mathlib.Tactic

/-! # A conjugation-invariant lift on the entries of every unit row -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitRealLift
open VariableR301UnitAction VariableR301UnitObstruction
open VariableR301UnitTorsion (bar)
open VariableR301Admissible (ξ hξ)
open VariableR301Centered (Good)
open scoped VariableR301GlobalField
local notation "E" => VariableOrbitUnits.E 301
open VariableR301UnitClosed VariableR301UnitLocalData VariableR301LocalData
open VariableSplitSymbolTorsionLift VariableSplitFiltrationStep
open VariableR301UnitFixedRoot
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {m : ℕ} (hm : Good m)

def X (k : J m) : E := b k.1 (A m k.2)

theorem X_flip (k : J m) : X (flip k) = b bar (X k) := by
  rw [X,VariableR301UnitLocalData.flip,X]
  exact DFunLike.congr_fun (map_mul b bar k.1) _

theorem flip_flip (k : J m) : flip (flip k) = k := by
  simp only [VariableR301UnitLocalData.flip,←mul_assoc,show bar*bar = 1 by decide,one_mul]

include hm in
theorem X_ne (k : J m) : X k ≠ 0 :=
  (map_ne_zero_iff _ (b k.1).injective).mpr (terms hm k.2).1

include hm in
theorem Y_ne (k : J m) : 1-X k ≠ 0 :=
  sub_ne_zero.mpr fun e => (terms hm k.2).2.1 ((b k.1).injective (e.symm.trans (map_one _).symm))

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {ι : E →+* K}
  {α β : J m → Ω}

theorem roots [IsAlgClosed Ω] (h : RealRoots m ι α β) :
    ∃ s : E → Ω, (∀ x, (s x)^43 = algebraMap K Ω (ι (x*b bar x))) ∧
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
  obtain ⟨s,p,hmul,r,uniq⟩ := canonical i t te
  let : Algebra M Ω := e.toAlgebra
  let l : F →ₐ[M] Ω := IsAlgClosed.lift
  have le (x : M) : l (j x) = e x := l.commutes x
  have pair (x : J m → E) (w : J m → M)
      (px : ∀ k, w k ^ 43 = algebraMap E M (x k)) (fx : ∀ k, x (flip k) = b bar (x k))
      (aw : ∀ k, σ (w k) = w (flip k)) (k : J m) :
      l (s (x k)) = e (w k) * e (w (flip k)) := by
    have f : s (x k) = j (w k*w (flip k)) := by
      apply uniq
      · rw [←map_pow,mul_pow,px,px,fx,←map_mul]; rfl
      · rw [lift,map_mul,aw,aw,flip_flip,mul_comm]
    rw [f,le,map_mul]
  refine ⟨fun x => l (s x),?_,fun x y => by simp only [hmul,map_mul],fun x => by simp only [r],?_,?_⟩
  · intro x
    rw [←map_pow,p,RingHom.comp_apply,le,ex]
  · intro k
    exact (pair X u hu X_flip au k).trans (by rw [eu,eu])
  · intro k
    have fy (z : J m) : 1-X (flip z) = b bar (1-X z) := by rw [map_sub,map_one,X_flip]
    exact (pair (fun z => 1-X z) v hv fy av k).trans (by rw [ev,ev])


include hm in
theorem entries (h : RealRoots m ι α β) (k : J m) :
    Rad 43 K (α k) ∧ Rad 43 K (β k) := by
  obtain ⟨M,fm,am,σ,e,u,v,ex,_,hu,hv,_,_,eu,ev⟩ := h
  refine ⟨⟨_,(map_ne_zero_iff ι ι.injective).mpr (X_ne hm k),?_⟩,
    ⟨_,(map_ne_zero_iff ι ι.injective).mpr (Y_ne hm k),?_⟩⟩
  · rw [←eu,←map_pow,hu,ex]; rfl
  · rw [←ev,←map_pow,hv,ex]; rfl

structure EvenLift (h : Base m ι) (φ : E → ZMod (43^2)) : Prop where
  lin : Character φ
  stable : ∀ x, φ (b bar x) = φ x
  red_real : ∀ {x}, x ≠ 0 → 2 * red (φ x) = h.R (ι x) + h.R (ι (b bar x))

include hm in
theorem lift [IsAlgClosed Ω] (h : Base m ι) {r : Ω → ZMod (43^2)}
    (hr : Lift h.R r) (d : RealRoots m ι α β) :
    ∃ φ : E → ZMod (43^2), EvenLift h φ ∧
      (∀ k, r (α k) + r (α (flip k)) = 2 * φ (X k)) ∧
      ∀ k, r (β k) + r (β (flip k)) = 2 * φ (1-X k) := by
  obtain ⟨s,p,hmul,e,pa,pb⟩ := roots d
  have nz {x : E} (nx : x ≠ 0) : ι (x*b bar x) ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr
      (mul_ne_zero nx ((map_ne_zero_iff _ (b bar).injective).mpr nx))
  have rad {x : E} (nx : x ≠ 0) : Rad 43 K (s x) := ⟨_,nz nx,p x⟩
  let φ := fun x : E => (925:ZMod (43^2)) * r (s x)
  have eq (x : E) : 2 * φ x = r (s x) := by
    rw [show φ x = 925 * r (s x) from rfl,←mul_assoc,show (2:ZMod (43^2))*925 = 1 by decide,one_mul]
  refine ⟨φ,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x y nx ny
    simp only [φ,hmul,hr.mul (rad nx) (rad ny),mul_add]
  · intro x
    simp only [φ,e]
  · intro x nx
    have u := congrArg red (eq x)
    rw [map_mul,map_ofNat,hr.reduce (nz nx) (p x),map_mul ι,h.add
      ((map_ne_zero_iff ι ι.injective).mpr nx)
      ((map_ne_zero_iff ι ι.injective).mpr ((map_ne_zero_iff _ (b bar).injective).mpr nx))] at u
    exact u
  · intro k
    rw [eq,pa,hr.mul (entries hm d k).1 (entries hm d (flip k)).1]
  · intro k
    rw [eq,pb,hr.mul (entries hm d k).2 (entries hm d (flip k)).2]

#print axioms roots
#print axioms lift
end
end Proofs.Beal.VariableR301UnitRealLift
