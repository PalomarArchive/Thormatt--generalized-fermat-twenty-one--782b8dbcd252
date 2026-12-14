module

public import Proofs.Beal.VariableSplitSymbolProduct
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-! # The unique fixed odd root

An automorphism inverting a primitive q-th root inverts all q-th roots
of unity. Every fixed element admitting a q-th root then has a unique
fixed q-th root for odd q. No finite-order hypothesis is imposed on
the automorphism, even in the ambient algebraic closure.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitFixedRoot
noncomputable section
set_option maxHeartbeats 750000

variable {q : ℕ} [NeZero q] {F : Type*} [Field F] {σ : F ≃+* F} {ξ : F}
  (prim : IsPrimitiveRoot ξ q) (inv : σ ξ = ξ⁻¹)

include prim inv

theorem inverts {x : F} (hx : x^q = 1) : σ x = x⁻¹ := by
  obtain ⟨i,_,rfl⟩ := prim.eq_pow_of_pow_eq_one hx
  rw [map_pow,inv,inv_pow]

theorem unique (odd : Odd q) {x y : F} (hx : σ x = x) (hy : σ y = y)
    (eq : x^q = y^q) : x = y := by
  by_cases ny : y = 0
  · rw [ny,zero_pow (NeZero.ne q)] at eq
    exact (eq_zero_of_pow_eq_zero eq).trans ny.symm
  have h : (x/y)^q = 1 := by rw [div_pow,eq,div_self (pow_ne_zero q ny)]
  have f := inverts prim inv h
  rw [map_div₀,hx,hy] at f
  have ne : x/y ≠ 0 := fun z => one_ne_zero (by rw [←h,z,zero_pow (NeZero.ne q)])
  have sqr : (x/y)^2 = 1 := by
    rw [sq]
    nth_rw 1 [f]
    exact inv_mul_cancel₀ ne
  obtain ⟨n,hn⟩ := odd
  rw [hn,pow_succ,pow_mul,sqr,one_pow,one_mul] at h
  exact (div_eq_one_iff_eq ny).mp h

theorem normalize (odd : Odd q) {x : F} (hx : σ x = x) {u : F} (hu : u^q = x) :
    ∃ y, y^q = x ∧ σ y = y := by
  by_cases zero : x = 0
  · exact ⟨0,by rw [zero,zero_pow (NeZero.ne q)],map_zero σ⟩
  have nu : u ≠ 0 := by
    intro e
    exact zero (hu.symm.trans (by rw [e,zero_pow (NeZero.ne q)]))
  let z := σ u / u
  have hz : z^q = 1 := by rw [show z = _ from rfl,div_pow,←map_pow,hu,hx,div_self zero]
  have nz : z ≠ 0 := div_ne_zero ((map_ne_zero_iff σ σ.injective).mpr nu) nu
  obtain ⟨n,hn⟩ := odd
  refine ⟨z^(n+1)*u,by rw [mul_pow,pow_right_comm,hz,one_pow,one_mul,hu],?_⟩
  have sqr : z^(n+1)*z^(n+1) = z := by
    rw [←pow_add,show n+1+(n+1) = q+1 by omega,pow_succ,hz,one_mul]
  apply mul_left_cancel₀ (pow_ne_zero (n+1) nz)
  rw [map_mul,map_pow,inverts prim inv hz,inv_pow,←mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero (n+1) nz),one_mul,←mul_assoc,sqr]
  exact (div_mul_cancel₀ _ nu).symm

theorem fixed [IsAlgClosed F] (odd : Odd q) {x : F} (hx : σ x = x) :
    ∃! y, y^q = x ∧ σ y = y := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq x (NeZero.pos q)
  obtain ⟨y,hy,ey⟩ := normalize prim inv odd hx hu
  exact ⟨y,⟨hy,ey⟩,fun z h => unique prim inv odd h.2 ey (h.1.trans hy.symm)⟩

#print axioms unique
#print axioms fixed
end
end Proofs.Beal.VariableSplitUnitFixedRoot
