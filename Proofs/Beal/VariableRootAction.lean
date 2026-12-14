module

public import Proofs.Beal.VariableFields
import Mathlib.Tactic

/-! # Two-power roots of partial inversion

An element of order 2^(a+1) modulo p has 2^a-th power minus one.
Lifting it with residue one modulo q gives the required root of the
Galois automorphism inverting the p-th roots and fixing the q-th roots.
-/

@[expose] public section
namespace Proofs.Beal.VariableRootAction

open NumberField
noncomputable section
set_option maxHeartbeats 800000

variable {p q a : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem root_mod (hd : 2^(a+1) ∣ p-1) : ∃ t : ZMod p, t^(2^a) = -1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  let t : ZMod p := ↑(g^(orderOf g / 2^(a+1)))
  have ht : orderOf t = 2^(a+1) := by
    rw [show t = ↑(g^(orderOf g / 2^(a+1))) from rfl,orderOf_units]
    exact orderOf_pow_orderOf_div (by rw [hg]; exact (Nat.sub_pos_of_lt hp.out.one_lt).ne')
      (by rwa [hg])
  have hs : (t^(2^a))^2 = 1 := by
    rw [← pow_mul,← pow_succ,← ht,pow_orderOf_eq_one]
  refine ⟨t,(sq_eq_one_iff.mp hs).resolve_left ?_⟩
  intro e
  have hd' := orderOf_dvd_of_pow_eq_one e
  rw [ht] at hd'
  exact (Nat.not_dvd_of_pos_of_lt (by positivity)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self a))) hd'

theorem root_exponent (h : q < p) (hd : 2^(a+1) ∣ p-1) :
    ∃ u : (ZMod (p*q))ˣ, u^(2^a) = VariableFields.exponent h := by
  obtain ⟨t,ht⟩ := root_mod hd
  let crt := ZMod.chineseRemainder ((Nat.coprime_primes hp.out hq.out).mpr h.ne')
  let r := crt.symm (t,1)
  have hr : r^(2^a) = VariableFields.residue h := by
    change (crt.symm (t,1))^(2^a) = crt.symm (-1,1)
    rw [← map_pow]
    apply congrArg crt.symm
    exact Prod.ext (by simp [ht]) (by simp)
  have hpow : IsUnit (r^(2^a)) := hr.symm ▸ (VariableFields.exponent h).isUnit
  have hu : IsUnit r := (isUnit_pow_iff (by positivity : 2^a ≠ 0)).mp hpow
  refine ⟨hu.unit,Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  exact hr

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]

private def forget : (E ≃ₐ[ℚ] E) →* (E ≃+* E) where
  toFun σ := σ.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A 2^a-th root of the partial inversion on the conductor-pq field. -/
theorem root (h : q < p) (hd : 2^(a+1) ∣ p-1) :
    ∃ σ : E ≃+* E, σ^(2^a) = VariableFields.j E h := by
  obtain ⟨u,hu⟩ := root_exponent h hd
  let gal := (IsCyclotomicExtension.Rat.galEquivZMod (p*q) E).symm
  refine ⟨forget E (gal u),?_⟩
  rw [← map_pow,← map_pow,hu]
  rfl

#print axioms root_mod
#print axioms root_exponent
#print axioms root

end
end Proofs.Beal.VariableRootAction
