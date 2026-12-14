module

public import Proofs.Beal.VariableR301LiftAction
import Mathlib.Tactic

/-! # Conjugation on the two relative Galois groups -/

@[expose] public section
namespace Proofs.Beal.VariableR301LiftWeights
open NumberField Polynomial VariableOrbitUnits
open VariableR301Centered (Z ξ hZ hξ t T Good)
open VariableR301Eigen (eigen)
open VariableSplitSection (Extends)
open scoped VariableR301GlobalField
open VariableR301LiftAction
open VariableR301GlobalField (tameGal signGal)
open VariableR301UnitAction (two)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

/-- Exponent on the left when moving a relative automorphism past the tame lift.
The other direction uses its inverse modulo 43. -/
def multiplier (m : ℕ) : ℕ := if m=7 then 21 else 31
def weight (m : ℕ) : ℕ := if m=7 then 41 else 25

private theorem ratio {D : Type*} [Field D] {z x y : D} (hz : IsPrimitiveRoot z 43)
    (e : x^43 = y^43) : ∃ j : ℕ, x = z^j*y := by
  rw [← mem_nthRoots (by decide : 0<43),hz.nthRoots_eq (rfl : y^43 = y^43)] at e
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp e
  exact ⟨j,hj.symm⟩

local notation "Base" => E 301

variable {m : ℕ} (hm : Good m)
variable (L : Type*) [Field L] [NumberField L] [Algebra Base L] [IsSplittingField Base L (poly m)]

omit [NumberField L] [IsSplittingField Base L (poly m)] in
theorem apply_pow (τ : Gal(L/Base)) (n : ℕ) (x : L) : (τ^n) x = τ^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,ih,Function.iterate_succ_apply']

include hm

theorem cross (σ : Gal(Base/ℚ)) (r : Fin 6) (b : Fin 42)
    (hr : σ Z = Z^(r.val+1)) (hb : σ ξ = ξ^(b.val+1))
    {g : Gal(L/ℚ)} (hg : Extends σ g) (n l : ℕ)
    (pair : eigen m r b * l ≡ (b.val+1)*n [MOD 43])
    (τ : Gal(L/Base)) (x : L) :
    g ((τ^n) x) = (τ^l) (g x) := by
  let ι := algebraMap Base L
  let z := ι ξ
  have hz := hξ.map_of_injective ι.injective
  obtain ⟨_,α,_,_,hα,_⟩ := rotate hm L
  have he : α^43 = ι (value m) := hα
  have adjoin := Algebra.adjoin_root_eq_top_of_isSplittingField roots (irreducible hm) hα
  have hx : x ∈ Algebra.adjoin Base {α} := adjoin.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | algebraMap x => rw [AlgEquiv.commutes,hg,AlgEquiv.commutes]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy,map_mul,map_mul]
  | mem x hx =>
    rw [show x = α from Set.mem_singleton_iff.mp hx]
    obtain ⟨j,hj⟩ := ratio hz (show (τ α)^43 = α^43 by rw [←map_pow,hα,τ.commutes])
    have power (k : ℕ) : (τ^k) α = (z^j)^k * α := by
      induction k with
      | zero => simp
      | succ k ih =>
        have fix : τ (z^j) = z^j := by rw [map_pow]; exact congrArg (·^j) (τ.commutes ξ)
        rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,fix,hj,pow_succ,mul_assoc]
    obtain ⟨d,hd⟩ := action hm σ r b hr hb
    obtain ⟨i,hi⟩ := ratio hz
      (show (g α)^43 = (α^(eigen m r b)*ι d)^43 by
        rw [←map_pow,he,show g (ι _) = ι _ from hg (value m),hd,map_mul,map_pow,map_pow,
          mul_pow,pow_right_comm α,he])
    have fix : (τ^l) z = z := AlgEquiv.commutes _ ξ
    have fix' : (τ^l) (ι d) = ι d := AlgEquiv.commutes _ d
    have gz : g z = z^(b.val+1) := (hg ξ).trans (by rw [hb,map_pow])
    have key : ((z^j)^l)^eigen m r b = ((z^(b.val+1))^j)^n := by
      rw [←pow_mul,mul_comm l,pow_right_comm z j,pow_eq_pow_of_modEq pair hz.pow_eq_one,
        pow_mul,pow_right_comm (z^(b.val+1)) n j]
    change g α = z^i * (α^(eigen m r b) * ι d) at hi
    rw [power,map_mul,map_pow,map_pow,gz,hi,map_mul,map_pow,fix,map_mul,map_pow,power,fix',
      mul_pow,key]
    ring

theorem conjugate {S : Gal(L/ℚ)} (hS : Extends tameGal S) (τ : Gal(L/Base)) (x : L) :
    S (τ x) = (τ^multiplier m) (S x) := by
  have z : tameGal Z = Z := VariableR301GlobalField.tame_z
  have w : tameGal ξ = ξ^3 := VariableR301GlobalField.tame_ξ
  simpa only [pow_one] using cross hm L tameGal 0 2 (by simpa using z) w hS 1 (multiplier m)
    (by rcases hm with rfl|rfl <;> decide) τ x

theorem tame {S : Gal(L/ℚ)} (hS : Extends tameGal S) (τ : Gal(L/Base)) (x : L) :
    τ (S x) = S (τ^[weight m] x) := by
  have z : tameGal Z = Z := VariableR301GlobalField.tame_z
  have w : tameGal ξ = ξ^3 := VariableR301GlobalField.tame_ξ
  rw [←apply_pow]
  simpa only [pow_one] using (cross hm L tameGal 0 2 (by simpa using z) w hS (weight m) 1
    (by rcases hm with rfl|rfl <;> decide) τ x).symm

theorem cubic {R : Gal(L/ℚ)} (hR : Extends two R) (τ : Gal(L/Base)) (x : L) :
    τ (R x) = R (τ^[6] x) := by
  have fix : two ξ = ξ := VariableR301UnitAction.two_ξ
  rw [←apply_pow]
  simpa only [pow_one] using (cross hm L two 1 0 VariableR301UnitAction.two_z
    (by simpa using fix) hR 6 1 (by rcases hm with rfl|rfl <;> decide) τ x).symm

theorem sign {J : Gal(L/ℚ)} (hJ : Extends signGal J) (τ : Gal(L/Base)) (x : L) :
    τ (J x) = J (τ⁻¹ x) := by
  have z : signGal Z = Z⁻¹ := VariableR301Admissible.jz VariableR301GlobalField.hj
  have w : signGal ξ = ξ := VariableR301Admissible.fix VariableR301GlobalField.hj
  have hp : τ^43=1 := by rw [←card hm L]; exact pow_card_eq_one'
  have hi : τ^42 = τ⁻¹ := by rw [eq_inv_iff_mul_eq_one,←pow_succ]; exact hp
  have h : Z^6 = Z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ]
    exact hZ.pow_eq_one
  simpa only [pow_one,hi] using (cross hm L signGal 5 0 (z.trans h.symm)
    (by simpa using w) hJ 42 1 (by rcases hm with rfl|rfl <;> decide) τ x).symm

#print axioms cross
#print axioms conjugate
#print axioms tame
#print axioms cubic
#print axioms sign

end
end Proofs.Beal.VariableR301LiftWeights
