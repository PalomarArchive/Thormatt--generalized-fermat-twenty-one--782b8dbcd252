module

public import Proofs.Beal.VariableOrbitWittValuation
import Mathlib.Tactic

/-! # All exponent places from a single residue-root family
Changing a primitive qth root acts on the target, so it suffices to
vary the residue image of the primitive pth root.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWittAction
open Polynomial VariableAmbient VariableWitt VariableAwayFields
open VariableAwayAssembly (f f_z f_xi)
open VariableOrbitUnits (E)
open VariableOrbitInvisible (LocallyTrivial)
open VariableCover VariableLocalization
open scoped VariableOrbitUnits
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8500

section Power
variable (q : ℕ) [hq : Fact q.Prime] (M : Type) [Field M] [Finite M] [CharP M q]

def power (n : ℕ) (hn : n.Coprime q) : T q M →+* T q M :=
  AdjoinRoot.lift (AdjoinRoot.of (phi q M)) ((ξ q M)^n) (by
    rw [eval₂_eq_eval_map]
    simp only [phi,map_cyclotomic]
    exact ((ξ_primitive q M).pow_of_coprime n hn).isRoot_cyclotomic hq.out.pos)

theorem power_base (n : ℕ) (hn : n.Coprime q) (x : U q M) :
    power q M n hn (AdjoinRoot.of (phi q M) x) = AdjoinRoot.of (phi q M) x :=
  AdjoinRoot.lift_of _

theorem power_Z (n : ℕ) (hn : n.Coprime q) (w : M) :
    power q M n hn (Z q w) = Z q w := power_base q M n hn _

theorem power_root (n : ℕ) (hn : n.Coprime q) :
    power q M n hn (ξ q M) = (ξ q M)^n := AdjoinRoot.lift_root _

theorem cancel (a b : ℕ) (ha : a.Coprime q) (hb : b.Coprime q) (ab : a*b%q=1)
    (x : T q M) : power q M a ha (power q M b hb x) = x := by
  have h : (power q M a ha).comp (power q M b hb) = RingHom.id (T q M) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro z
      simp only [RingHom.comp_apply,power_base,RingHom.id_apply]
    · change power q M a ha (power q M b hb (ξ q M)) = ξ q M
      rw [power_root,map_pow,power_root,←pow_mul,
        pow_eq_pow_mod _ (ξ_primitive q M).pow_eq_one,ab,pow_one]
  exact DFunLike.congr_fun h x

def lift (a b : ℕ) (ha : a.Coprime q) (hb : b.Coprime q) (ab : a*b%q=1) :
    T q M ≃+* T q M :=
  { power q M a ha with
    invFun := power q M b hb
    left_inv := cancel q M b a hb ha (by rwa [Nat.mul_comm])
    right_inv := cancel q M a b ha hb ab }

end Power
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (h : Range p q) {M : Type} [Field M] [Finite M] [CharP M q]
variable {w : M} (hw : IsPrimitiveRoot w p)
local notation "F" => E (p*q)

theorem hom_ext {g k : F →+* T q M}
    (hz : g (z F h) = k (z F h)) (ht : g (xi F h) = k (xi F h)) : g = k := by
  have ht' := product_primitive F h (z_primitive F h) (xi_primitive F h)
  have he : g.toRatAlgHom = k.toRatAlgHom := by
    apply (ht'.powerBasis ℚ).algHom_ext
    rw [ht'.powerBasis_gen ℚ]
    change g (z F h * xi F h) = k (z F h * xi F h)
    rw [map_mul,map_mul,hz,ht]
  exact RingHom.ext (fun x => DFunLike.congr_fun he x)

include hw in
theorem factor (g : F →+* T q M) :
    ∃ (v : M) (hv : IsPrimitiveRoot v p) (n : ℕ) (hn : n.Coprime q),
      g = (power q M n hn).comp (f F h hv) := by
  obtain ⟨a,_,ha,hz⟩ := (Z_primitive q hw).isPrimitiveRoot_iff.mp
    ((z_primitive F h).map_of_injective g.injective)
  obtain ⟨n,_,hn,ht⟩ := (ξ_primitive q M).isPrimitiveRoot_iff.mp
    ((xi_primitive F h).map_of_injective g.injective)
  refine ⟨w^a,hw.pow_of_coprime a ha,n,hn,hom_ext h ?_ ?_⟩
  · rw [RingHom.comp_apply,f_z,power_Z,←hz]
    unfold Z
    rw [liftRoot_pow,map_pow]
  · rw [RingHom.comp_apply,f_xi,power_root,ht]

include hw in
theorem local_trivial {c : PowerClasses q F}
    (kill : ∀ {v : M} (hv : IsPrimitiveRoot v p), powerMap q (f F h hv) c = 1) :
    LocallyTrivial q c := by
  intro v hv
  have hn : ¬ q ∣ p := hq.out.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes hq.out hp.out).mpr h.ne)
  obtain ⟨g,ν,eq⟩ := VariableOrbitWittValuation.realized rfl hn (f F h hw) v hv
  refine ⟨T q M,inferInstance,g,ν,eq,?_⟩
  obtain ⟨u,hu,n,hn,fac⟩ := factor h hw g
  have comp : powerMap q g c = powerMap q (power q M n hn) (powerMap q (f F h hu) c) := by
    rw [fac]
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ c
    rfl
  rw [comp,kill hu,map_one]

#print axioms lift
#print axioms factor
#print axioms local_trivial
end
end Proofs.Beal.VariableOrbitWittAction
