module

public import Proofs.Beal.VariableR203Jacobi
import Mathlib.Tactic

/-! # Residue support of the conductor 203 Jacobi sums

At any prime over 2437 the generator reduces to a primitive power
of 2^12. The two opposite Jacobi factors have disjoint support there.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203JacobiPrimes

open NumberField Polynomial VariableR203OrbitUnits VariableR203Jacobi
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000
set_option exponentiation.threshold 2000

private instance : Fact (Nat.Prime 2437) := ⟨by norm_num⟩

def root : P := 1659

theorem root_primitive : IsPrimitiveRoot root 203 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 203) (by decide +kernel) ?_
  intro k hk hlt
  have checked : ∀ i : Fin 203, 0 < i.val → root^i.val ≠ 1 := by decide +kernel
  exact checked ⟨k, hlt⟩ hk

private def test (a : Conductor) : Prop :=
  a.val.Coprime 203 → (J (root^a.val) = 0 ↔ a.val < 102)

private instance (a : Conductor) : Decidable (test a) := by unfold test; infer_instance

theorem by_rows (p : Conductor → Prop)
    (rows : ∀ i : Fin 7, ∀ j : Fin 29, p (↑(29*i.val + j.val : ℕ))) :
    ∀ a : Conductor, p a := by
  intro a
  have ha := a.val_lt
  specialize rows ⟨a.val / 29, by omega⟩ ⟨a.val % 29, by omega⟩
  simpa only [Nat.div_add_mod, ZMod.natCast_zmod_val] using rows

private theorem lookup : ∀ a : Conductor, test a := by
  apply by_rows
  intro i
  fin_cases i <;> decide +kernel

theorem lookup_at (Q : Ideal O) [Q.IsPrime] (hQ : (2437:O) ∈ Q) :
    ∃ a : Conductor, a.val.Coprime 203 ∧
      ∀ i : Conductor, i.val.Coprime 203 →
        (J (gen^i.val) ∈ Q ↔ (a*i).val < 102) := by
  let φ := Ideal.Quotient.mk Q
  let : CharP (O ⧸ Q) 2437 :=
    (CharP.charP_iff_prime_eq_zero (R := O ⧸ Q) (by norm_num : Nat.Prime 2437)).mpr
      (by rw [←map_natCast φ]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hQ)
  let f : P →+* O ⧸ Q := ZMod.castHom (dvd_refl 2437) _
  let : NeZero ((203 : ℕ) : O ⧸ Q) := ⟨by
    rw [←map_natCast f]
    exact fun hh => (by decide : ((203 : ℕ) : P) ≠ 0) (f.injective (hh.trans f.map_zero.symm))⟩
  have hgen : IsPrimitiveRoot (φ gen) 203 := by
    have he := (isRoot_cyclotomic_iff_charZero (by decide : 0 < 203)).mpr primitive
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic 203 φ, IsRoot.def, eval_map_apply,he.eq_zero,map_zero]
  obtain ⟨n, hn, hc, h⟩ := (root_primitive.map_of_injective f.injective).isPrimitiveRoot_iff.mp hgen
  let a : Conductor := n
  have ha : a.val = n := (ZMod.val_natCast_of_lt hn)
  refine ⟨a,ha.symm ▸ hc,fun i hi => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change φ (J (gen ^ i.val)) = 0 ↔ _
  rw [map_J,map_pow]
  rw [←h, ←pow_mul, ←ha,pow_eq_pow_mod _ (root_primitive.map_of_injective f.injective).pow_eq_one,
    ← ZMod.val_mul,← map_pow,← map_J]
  rw [map_eq_zero_iff f f.injective]
  apply lookup
  rw [ZMod.val_mul,ZMod.coprime_mod_iff_coprime,ha]
  exact hc.mul_left hi

#print axioms lookup_at

end
end Proofs.Beal.VariableR203JacobiPrimes
