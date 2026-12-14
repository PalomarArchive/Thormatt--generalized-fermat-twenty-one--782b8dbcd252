module

public import Proofs.Beal.VariableSplitUnitRealLift
import Mathlib.Tactic

/-! # Removing all radical choices from the doubled residual

On the two entries of each unit argument the logarithmic coordinate
is unchanged under simultaneous inversion. This uses its vanishing
on ξ. Pairing each orbit row with its inverse therefore replaces the
two lifted torsion coordinates by a single additive functional on E.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitUnitRealResidue
open VariableR203OrbitUnits VariableSplitUnitAction VariableSplitUnitObstruction
open VariableSplitUnitClosed VariableSplitUnitLocalData VariableSplitUnitRealLift
open VariableSplitSymbolTorsionLift VariableSplitFiltrationStep
open VariableSplitUnitTorsion (bar)
noncomputable section
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

abbrev B := ZMod (29^2)

theorem bar_root {x : E} (hx : x^406 = 1) : b bar x = x⁻¹ := by
  have inv (y : E) (hy : y^203 = 1) : b bar y = y⁻¹ := by
    have r : residue bar = -1 := by
      apply crt.injective
      change crt (crt.symm _) = _
      rw [RingEquiv.apply_symm_apply,map_neg,map_one]
      decide
    rw [b_pow bar hy,r]
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,show (-1:ZMod 203).val+1=203 by decide,hy]
  have h : (x^203)^2 = 1 := by rw [←pow_mul]; exact hx
  rcases sq_eq_one_iff.mp h with h|h
  · exact inv x h
  have t := inv (-x) (by rw [Odd.neg_pow (by decide : Odd 203),h,neg_neg])
  rwa [map_neg,inv_neg,neg_inj] at t

theorem char_pow {φ : E → B} (lin : Character φ) {x : E} (nx : x ≠ 0) (n : ℕ) :
    φ (x^n) = n * φ x := by
  induction n with
  | zero => simp [lin.one]
  | succ n ih =>
    rw [pow_succ,lin (pow_ne_zero _ nx) nx,ih,Nat.cast_succ,add_mul,one_mul]

theorem kill_root {φ : E → B} (lin : Character φ) (kill : φ ξ = 0)
    {x : E} (hx : x^406 = 1) : φ x = 0 := by
  have nx : x ≠ 0 := by
    intro e
    exact one_ne_zero (hx.symm.trans (by rw [e,zero_pow (by decide)]))
  have eq : (x^14)^29 = 1 := by rw [←pow_mul]; exact hx
  obtain ⟨i,_,e⟩ := VariableR203Kernel.hξ.eq_pow_of_pow_eq_one eq
  have k : φ (x^14) = 14 * φ x := by simpa using char_pow lin nx 14
  have t : φ (ξ^i) = i * φ ξ := by
    exact char_pow lin (VariableR203Kernel.hξ.ne_zero (by decide)) i
  rw [←e,t,kill,mul_zero] at k
  calc
    φ x = (781*14:B) * φ x := by rw [show (781*14:B)=1 by decide,one_mul]
    _ = 0 := by rw [mul_assoc,←k,mul_zero]

theorem stable {φ : E → B} (lin : Character φ) (kill : φ ξ = 0) (k : J) :
    φ (X (flip k)) = φ (X k) ∧ φ (1-X (flip k)) = φ (1-X k) := by
  have h := VariableSplitSymbolAssembled.argument_map (b k.1).toRingHom (terms k.2).2.2
  change VariableSplitSymbolUnits.Argument (X k) at h
  obtain ⟨u,v,hu,hv,eq⟩ := h
  have nu : u ≠ 0 := fun e => one_ne_zero (hu.symm.trans (by rw [e,zero_pow (by decide)]))
  have nv : v ≠ 0 := fun e => one_ne_zero (hv.symm.trans (by rw [e,zero_pow (by decide)]))
  have nd : 1-u*v ≠ 0 := fun e => X_ne k (by rw [eq,e,div_zero])
  have n' : 1-u⁻¹*v⁻¹ ≠ 0 := by
    rw [←mul_inv,sub_ne_zero]
    exact fun e => nd (sub_eq_zero.mpr (inv_eq_one.mp e.symm).symm)
  have first : X (flip k) = v * X k := by
    rw [X_flip,eq,map_div₀,map_sub,map_one,map_sub,map_one,map_mul,bar_root hu,bar_root hv]
    rw [div_eq_iff n',←mul_div_assoc,div_mul_eq_mul_div,eq_div_iff nd]
    field_simp
    ring
  have second : 1-X (flip k) = (1-X k)/u := by
    rw [first,eq,eq_div_iff nu,←mul_div_assoc,one_sub_div nd,one_sub_div nd,
      div_mul_eq_mul_div,div_left_inj₀ nd]
    ring
  rw [second,lin.div (Y_ne k) nu,kill_root lin kill hu,sub_zero,first,
    lin nv (X_ne k),kill_root lin kill hv,zero_add]
  exact ⟨rfl,rfl⟩


theorem coeff_flip (k : J) : coeff (flip k) = coeff k := by
  rcases k with ⟨d,i⟩
  have e : a (bar*d,i) = a (d,i) := by
    rw [scale,show sign bar * (bar.2:ZMod 29)^9 = 1 by decide,one_mul]
  change ((a (bar*d,i)).val : B) = _
  rw [e]; rfl

private theorem doubled (f : J → B) : 2 * ∑ k, f k = ∑ k, (f k + f (flip k)) := by
  let p : Equiv.Perm J :=
    ⟨VariableSplitUnitLocalData.flip,VariableSplitUnitLocalData.flip,flip_flip,flip_flip⟩
  rw [two_mul,Finset.sum_add_distrib,show ∑ k, f (flip k) = ∑ k, f k from Equiv.sum_comp p f]

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {ι : E →+* K}
  (h : Base ι)

def realResidue (φ : E → B) : B :=
  ∑ k : J, coeff k * (h.D (arg ι k) -
    (h.L (arg ι k) * φ (1-X k) - h.L (1-arg ι k) * φ (X k)))

omit [Field Ω] [Algebra K Ω] in
theorem compare (kill : h.L (ι ξ) = 0) {r : Ω → B} {α β : J → Ω}
    {φ : E → B} (e : EvenLift h φ)
    (pa : ∀ k, r (α k) + r (α (flip k)) = 2 * φ (X k))
    (pb : ∀ k, r (β k) + r (β (flip k)) = 2 * φ (1-X k)) :
    h.residue r α β = realResidue h φ := by
  have lin : Character (h.L ∘ ι) := fun {x y} nx ny => by
    simp only [Function.comp_apply,map_mul]
    exact h.linear ((map_ne_zero_iff ι ι.injective).mpr nx)
      ((map_ne_zero_iff ι ι.injective).mpr ny)
  suffices eq : 2 * h.residue r α β = 2 * realResidue h φ by
    calc
      _ = (421*2:B) * h.residue r α β := by rw [show (421*2:B)=1 by decide,one_mul]
      _ = _ := by rw [mul_assoc,eq,←mul_assoc,show (421*2:B)=1 by decide,one_mul]
  rw [Base.residue,realResidue,doubled,doubled]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨l,m⟩ := stable lin kill k
  simp only [Function.comp_apply,map_sub,map_one] at l m
  have la : h.L (arg ι (flip k)) = h.L (arg ι k) := l
  have lb : h.L (1-arg ι (flip k)) = h.L (1-arg ι k) := m
  have fb : φ (1-X (flip k)) = φ (1-X k) := by
    rw [X_flip,←map_one (b bar),←map_sub,e.stable,map_one]
  rw [coeff_flip,la,lb,fb,X_flip,e.stable]
  linear_combination coeff k * h.L (1-arg ι k) * pa k - coeff k * h.L (arg ι k) * pb k

theorem nonzero (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (kill : h.L (ι ξ) = 0)
    (nz : ∀ φ, EvenLift h φ → realResidue h φ ≠ 0) : h.Nonzero Ω := by
  intro r hr α β d
  obtain ⟨φ,e,pa,pb⟩ := VariableSplitUnitRealLift.lift h hr d
  rw [compare h kill e pa pb]
  exact nz φ e

#print axioms stable
#print axioms compare
#print axioms nonzero
end
end Proofs.Beal.VariableSplitUnitRealResidue
