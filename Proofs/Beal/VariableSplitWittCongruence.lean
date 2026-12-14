module

public import Proofs.Beal.VariableSplitWittMultiplicity
public import Proofs.Beal.VariableR203OrbitUnits
import Mathlib.Tactic

/-! # Detection of divisibility by 29 via six truncated evaluations -/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittCongruence
open Polynomial VariableR203OrbitUnits VariableLocalMatrix VariableSplitWittJet
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : IsCyclotomicExtension {203} ℚ E := CyclotomicField.isCyclotomicExtension 203 ℚ
variable {L : Type*} [Field L] [CharP L 29]

theorem seventh_root : IsPrimitiveRoot (7:L) 7 := by
  let i : F →+* L := ZMod.castHom dvd_rfl L
  have h : IsPrimitiveRoot (7:F) 7 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
  simpa only [map_ofNat] using h.map_of_injective (f:=i) i.injective

omit [CharP L 29] in
theorem evaluate (φ : O →+* Truncated 29 L) (p : ℤ[X]) :
    φ (aeval gen p) = eval₂ (scalar 29) (φ gen) (p.map (Int.castRingHom L)) := by
  rw [aeval_def,hom_eval₂,eval₂_map,RingHom.ext_int (φ.comp (algebraMap ℤ O))
    ((scalar 29).comp (Int.castRingHom L))]

theorem divides (x : O) (h : ∀ n : ℕ, 1 ≤ n → n ≤ 6 →
    ∃ φ : O →+* Truncated 29 L, φ gen = point ((7:L)^n) ∧ φ x = 0) :
    (29:O) ∣ x := by
  obtain ⟨p,deg,hp⟩ := generator_primitive.integralPowerBasis.exists_eq_aeval x
  rw [generator_primitive.integralPowerBasis_dim,show Nat.totient 203 = 168 by decide] at deg
  rw [generator_primitive.integralPowerBasis_gen] at hp
  change x = aeval gen p at hp
  have hz : p.map (Int.castRingHom L) = 0 := by
    apply VariableSplitWittMultiplicity.vanish (natDegree_map_le.trans_lt deg) seventh_root
    intro n hn hn'
    obtain ⟨φ,hg,hx⟩ := h n hn hn'
    rwa [hp,evaluate,hg] at hx
  have hd : C (29:ℤ) ∣ p := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro k
    have e := congrArg (fun q : L[X] => q.coeff k) hz
    rw [coeff_map,coeff_zero] at e
    exact (CharP.intCast_eq_zero_iff L 29 _).mp e
  obtain ⟨q,hq⟩ := hd
  refine ⟨aeval gen q,?_⟩
  rw [hp,hq,map_mul,aeval_C]
  simp

#print axioms seventh_root
#print axioms divides

end
end Proofs.Beal.VariableSplitWittCongruence
