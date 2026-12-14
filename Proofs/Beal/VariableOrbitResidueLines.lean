module

public import Proofs.Beal.VariableOrbitLocalFamily
public import Proofs.Beal.VariableSplitMulti
import Mathlib.Tactic

/-! # Independence modulo units and local powers for arbitrarily many characters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitResidueLines
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableOrbitLocalFamily
open VariableExclusion (powerClass)
open VariableKernel (classes_exponent)
variable {K : Type} [Field K] [NumberField K] {q : ℕ} [hq : Fact q.Prime]

scoped instance normal : (subgroup q K).Normal := by
  constructor
  intro a ha b
  rwa [mul_comm b,mul_assoc,mul_inv_cancel,mul_one]

abbrev Space (q : ℕ) [Fact q.Prime] (K : Type) [Field K] [NumberField K] :=
  PowerClasses q K ⧸ subgroup q K

abbrev project (q : ℕ) [Fact q.Prime] (K : Type) [Field K] [NumberField K] :
    PowerClasses q K →* Space q K :=
  QuotientGroup.mk' (subgroup q K)

instance spaceCommGroup (q : ℕ) [Fact q.Prime] (K : Type) [Field K] [NumberField K] : CommGroup (Space q K) where
  __ := (inferInstance : Group (Space q K))
  mul_comm x y := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (subgroup q K) x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (subgroup q K) y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (powers q K) u
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (powers q K) v
    let r := (project q K).comp (powerClass q)
    change r a * r b = r b * r a
    rw [←map_mul,mul_comm,map_mul]

def action (q : ℕ) [Fact q.Prime] (σ : K ≃+* K) : Space q K →* Space q K :=
  QuotientGroup.map (subgroup q K) (subgroup q K) (powerMap q σ.toRingHom) (fun _ h => Hidden.map h σ)

theorem project_one {x : PowerClasses q K} : project q K x = 1 ↔ Hidden q x :=
  QuotientGroup.eq_one_iff _

theorem killed (x : PowerClasses q K) : (project q K x)^q=1 := by
  rw [←map_pow,classes_exponent,map_one]

theorem automorphism (σ : K ≃+* K) (x : PowerClasses q K) :
    action q σ (project q K x) = project q K (powerMap q σ.toRingHom x) := rfl

theorem independent {ι : Type*} (σ : K ≃+* K) (a : ι → ℕ) (t : ι → PowerClasses q K)
    (s : Finset ι) (inj : Set.InjOn (fun i => (a i:ZMod q)) ↑s)
    (eig : ∀ i ∈ s, powerMap q σ.toRingHom (t i) = t i ^ a i)
    (relation : Hidden q (∏ i ∈ s, t i)) :
    ∀ i ∈ s, Hidden q (t i) := by
  have eq := project_one.mpr relation
  rw [map_prod] at eq
  have sep := VariableSplitMulti.independent (action q σ) a (fun i => project q K (t i))
    s inj (fun i _ => killed (t i)) (fun i hi => by rw [automorphism,eig i hi,map_pow]) eq
  exact fun i hi => project_one.mp (sep i hi)

theorem separate (σ : K ≃+* K) {a b : PowerClasses q K} {d e : ℕ}
    (ea : powerMap q σ.toRingHom a = a^d) (eb : powerMap q σ.toRingHom b = b^e)
    (diff : ¬ d ≡ e [MOD q]) (h : Hidden q (a*b)) : Hidden q a ∧ Hidden q b := by
  have z := project_one.mpr h
  rw [map_mul,mul_eq_one_iff_eq_inv] at z
  have act := congrArg (action q σ) z
  rw [automorphism,map_inv,automorphism,ea,eb,map_pow,map_pow,z,inv_pow,inv_inj] at act
  have hb : project q K b = 1 := by
    by_contra n
    exact diff ((ZMod.natCast_eq_natCast_iff ..).mp
      (VariableSplitMulti.eigen_eq (killed b) n act))
  rw [hb,inv_one] at z
  exact ⟨project_one.mp z,project_one.mp hb⟩

theorem zero {a : PowerClasses q K} (non : ¬Hidden q a) {k : ℕ}
    (hk : k<q) (h : Hidden q (a^k)) : k=0 := by
  have ord : orderOf (project q K a)=q :=
    orderOf_eq_prime (killed a) (mt project_one.mp non)
  have e := project_one.mpr h
  rw [map_pow,←orderOf_dvd_iff_pow_eq_one,ord] at e
  exact Nat.eq_zero_of_dvd_of_lt e hk

#print axioms independent
#print axioms separate
#print axioms zero

end
end Proofs.Beal.VariableOrbitResidueLines
