module

public import Proofs.Beal.VariableSplitTwo
public import Proofs.Beal.VariableProbe
import Mathlib.Tactic

/-! # The branch generator has digit twice the shift

The normalized leading ratio is −(2β)⁻². Multiplying by the q-th power
of −(2γ)² gives the square of the quotient of two principal units.
This also accounts for the sign in the definition of Reads.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitDigit
open VariableCover VariableCharacter VariableCusp
noncomputable section

variable {R K k : Type*} [CommRing R] [Field K] [Field k] {q g : ℕ}
    [hq : Fact q.Prime] [CharP K q] (π : R →+* K) {ι : R →+* k} {β γ E : R}

/-- Signed evaluation of a branch generator in the split case. -/
theorem reads (hg : 2*g+1=q) (hv : β = γ^q*(1+q*E))
    (z : kˣ) (hz : (z:k) = -((2*ι β)^2)⁻¹) :
    Reads q π ι (QuotientGroup.mk' (powers q k) z) (2*shift q (π E)) := by
  obtain ⟨a,ha,da⟩ := VariableSplitTwo.lift π hg
  have odd : Odd q := ⟨g,hg.symm⟩
  have nz : 2*ι β ≠ 0 := by
    intro he
    exact z.ne_zero (by rw [hz,he]; simp)
  obtain ⟨nt,nb⟩ := mul_ne_zero_iff.mp nz
  have eb : ι β = (ι γ)^q * ι (1+q*E) := by rw [hv,map_mul,map_pow]
  rw [eb] at nb
  obtain ⟨ng,nv⟩ := mul_ne_zero_iff.mp nb
  have nc : ι γ ≠ 0 := by
    intro e
    exact ng (by rw [e,zero_pow hq.out.ne_zero])
  let U := Units.mk0 ((2:k)^(q-1)) (pow_ne_zero _ nt)
  let V := Units.mk0 (ι (1+q*E)) nv
  let W := Units.mk0 (-((2:k)*ι γ)^2)
    (neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero nt nc)))
  let C := QuotientGroup.mk' (powers q k)
  have u : Reads q π ι (C U) (-π a) := by
    refine ⟨a,U,?_,rfl,rfl⟩
    rw [←ha,map_pow,map_ofNat]
    rfl
  have v : Reads q π ι (C V) (-π E) := ⟨E,V,rfl,rfl,rfl⟩
  have eq : z * W^q = (U/V)^2 := by
    apply Units.ext
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,
      U,V,W,Units.val_mk0,hz,eb,odd.neg_pow,neg_mul_neg]
    rw [pow_right_comm,mul_pow (2:k) (ι γ),show (2:k)^q = 2^(q-1)*2 by
      rw [←pow_succ,Nat.sub_add_cancel hq.out.pos]]
    field_simp
  have kill : C (W^q) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨W,rfl⟩
  have rel : C z = (C U / C V)^2 := by
    rw [←_root_.map_div C,←map_pow C,←eq,map_mul,kill]
    exact (_root_.mul_one (C z)).symm
  change Reads q π ι (C z) _
  rw [rel]
  have d := (u.div v).pow 2
  rw [da,nsmul_eq_mul,Nat.cast_two,neg_sub_neg] at d
  exact d

#print axioms reads

end
end Proofs.Beal.VariableSplitDigit
