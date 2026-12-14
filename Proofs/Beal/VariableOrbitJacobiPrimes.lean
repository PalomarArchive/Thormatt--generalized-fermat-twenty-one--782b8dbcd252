module

public import Proofs.Beal.VariableOrbitJacobi
import Mathlib.Tactic

/-! # Lifting a single Jacobi residue table to every prime above a split prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiPrimes
open NumberField Polynomial VariableOrbitUnits VariableOrbitJacobi
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {N ℓ : ℕ} [NeZero N] [hl : Fact ℓ.Prime]
    (coeff : ZMod N → ℕ) (support : ZMod N → Prop)
    {root : ZMod ℓ} (prim : IsPrimitiveRoot root N) (hn : (N : ZMod ℓ) ≠ 0)
    (table : ∀ a : ZMod N, a.val.Coprime N → (J coeff (root^a.val) = 0 ↔ support a))

include prim hn table in
theorem lookup_at (Q : Ideal (O N)) [Q.IsPrime] (hQ : (ℓ:O N) ∈ Q) :
    ∃ a : ZMod N, a.val.Coprime N ∧
      ∀ i : ZMod N, i.val.Coprime N →
        (J coeff (gen N^i.val) ∈ Q ↔ support (a*i)) := by
  let φ := Ideal.Quotient.mk Q
  let : CharP (O N ⧸ Q) ℓ :=
    (CharP.charP_iff_prime_eq_zero (R := O N ⧸ Q) hl.out).mpr
      (by rw [←map_natCast φ]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hQ)
  let f : ZMod ℓ →+* O N ⧸ Q := ZMod.castHom (dvd_refl ℓ) _
  let : NeZero (N : O N ⧸ Q) := ⟨by
    rw [←map_natCast f]
    exact fun hh => hn (f.injective (hh.trans f.map_zero.symm))⟩
  have hgen : IsPrimitiveRoot (φ (gen N)) N := by
    have he := (isRoot_cyclotomic_iff_charZero (NeZero.pos N)).mpr (primitive N)
    rw [←isRoot_cyclotomic_iff,←map_cyclotomic N φ,IsRoot.def,eval_map_apply,he.eq_zero,map_zero]
  obtain ⟨n,hlt,hc,h⟩ := (prim.map_of_injective f.injective).isPrimitiveRoot_iff.mp hgen
  let a : ZMod N := n
  have ha : a.val = n := ZMod.val_natCast_of_lt hlt
  refine ⟨a,ha.symm ▸ hc,fun i hi => ?_⟩
  rw [←Ideal.Quotient.eq_zero_iff_mem]
  change φ (J coeff (gen N ^ i.val)) = 0 ↔ _
  rw [map_J,map_pow,←h,←pow_mul,←ha,pow_eq_pow_mod _ (prim.map_of_injective f.injective).pow_eq_one,
    ←ZMod.val_mul,←map_pow,←map_J,map_eq_zero_iff f f.injective]
  apply table
  rw [ZMod.val_mul,ZMod.coprime_mod_iff_coprime,ha]
  exact hc.mul_left hi

#print axioms lookup_at
end
end Proofs.Beal.VariableOrbitJacobiPrimes
