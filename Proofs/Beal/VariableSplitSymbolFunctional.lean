module

public import Proofs.Beal.VariableSplitSymbolCochain
public import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-! # Realizing a functional on finitely many Kummer radicals

For any prime q, the image of the Galois action on a finite family of
radicals is an F_q-vector space. A linear functional annihilating this
space gives a fixed monomial in the radicals. Its q-th power therefore
comes from a q-th power in the ground field. This tests all linear
relations, so every additive functional on the ground field units is
realized by a single automorphism on the given family.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolFunctional
open VariableSplitSymbolCochain
noncomputable section
set_option maxHeartbeats 850000

variable {q : ℕ} [Fact q.Prime]

theorem coordinates {I G : Type*} [Fintype I] [Group G] (D : G → I → ZMod q)
    (law : ∀ g t, D (g*t) = D g + D t) (y : I → ZMod q)
    (test : ∀ a : I → ZMod q, (∀ g, ∑ i, a i * D g i = 0) → ∑ i, a i * y i = 0) :
    ∃ g, D g = y := by
  classical
  have h1 : D 1 = 0 := by simpa using (law 1 1).symm
  have pw (g : G) (n : ℕ) : D (g^n) = (n:ZMod q) • D g := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ,law,ih,Nat.cast_succ,add_smul,one_smul]
  let V : Submodule (ZMod q) (I → ZMod q) :=
    { carrier := Set.range D
      zero_mem' := ⟨1,h1⟩
      add_mem' := by
        rintro _ _ ⟨g,rfl⟩ ⟨t,rfl⟩
        exact ⟨g*t,law _ _⟩
      smul_mem' := by
        rintro c _ ⟨g,rfl⟩
        exact ⟨g^c.val,by rw [pw,ZMod.natCast_zmod_val]⟩ }
  change y ∈ V
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V y).mp
  intro φ hφ
  let a := fun i : I => φ (fun j => if i = j then 1 else 0)
  have eq (z : I → ZMod q) : φ z = ∑ i, a i * z i := by
    rw [LinearMap.pi_apply_eq_sum_univ φ z]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [eq]
  apply test a
  intro g
  rw [←eq]
  exact ((V.mem_dualAnnihilator φ).mp hφ) (D g) ⟨g,rfl⟩

variable {K M : Type*} [Field K] [Field M] [Algebra K M] {ξ : M}
    (hξ : IsPrimitiveRoot ξ q) (fix : ∀ g : Gal(M/K), g ξ = ξ)
    (ℓ : Kˣ → ZMod q) (add : ∀ x y, ℓ (x*y) = ℓ x + ℓ y)

include add in
theorem evaluate_pow (x : Kˣ) (n : ℕ) : ℓ (x^n) = n * ℓ x := by
  induction n with
  | zero =>
    have h1 : ℓ 1 = 0 := by simpa using (add 1 1).symm
    simp [h1]
  | succ n ih => rw [pow_succ,add,ih,Nat.cast_succ,add_mul,one_mul]

include add in
theorem evaluate_prod {I : Type*} (s : Finset I) (X : I → Kˣ) (a : I → ZMod q) :
    ℓ (∏ i ∈ s, X i ^ (a i).val) = ∑ i ∈ s, a i * ℓ (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : ℓ 1 = 0 := by simpa using (add 1 1).symm
    simp [h1]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,add,ih,evaluate_pow ℓ add,ZMod.natCast_zmod_val]

include hξ in
theorem monomial {I : Type*} (s : Finset I) (r : I → M) (a d : I → ZMod q)
    (g : Gal(M/K)) (act : ∀ i, g (r i) = ξ^(d i).val * r i) :
    g (∏ i ∈ s, r i ^ (a i).val) =
      ξ^(∑ i ∈ s, a i*d i).val * (∏ i ∈ s, r i ^ (a i).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,map_mul,map_pow,act,ih,mul_pow,
      pow_add_mod hξ,mul_comm (a i),pow_mul_mod hξ]
    ring

variable [IsGalois K M]

include add in
theorem kills {x : Kˣ} {r : M} (hr : algebraMap K M (x:K) = r^q)
    (h : ∀ g : Gal(M/K), g r = r) : ℓ x = 0 := by
  obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).mpr h
  have eq : (x:K) = b^q := (algebraMap K M).injective (by rw [map_pow,hb,hr])
  have nz : b ≠ 0 := fun e => x.ne_zero (by rw [eq,e,zero_pow (NeZero.ne q)])
  have e : x = (Units.mk0 b nz)^q := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact eq)
  rw [e,evaluate_pow ℓ add,ZMod.natCast_self,zero_mul]

include hξ fix add in
theorem finite {I : Type*} [Fintype I] (X : I → Kˣ) (r : I → M)
    (hr : ∀ i, algebraMap K M (X i:K) = r i ^ q) :
    ∃ g : Gal(M/K), ∀ i, g (r i) = ξ^(ℓ (X i)).val * r i := by
  have nz (i : I) : r i ≠ 0 := by
    intro e
    have h := hr i
    rw [e,zero_pow (NeZero.ne q)] at h
    exact (X i).ne_zero ((algebraMap K M).map_eq_zero_iff.mp h)
  have root (g : Gal(M/K)) (i : I) : (g (r i)/r i)^q = 1 := by
    rw [div_pow,←map_pow,←hr,g.commutes,div_self ((map_ne_zero_iff _ (algebraMap K M).injective).mpr (X i).ne_zero)]
  let D := fun g i => digit hξ (root g i)
  have act (g : Gal(M/K)) (i : I) : g (r i) = ξ^(D g i).val * r i :=
    (div_eq_iff (nz i)).mp (digit_spec hξ (root g i))
  have law (g t : Gal(M/K)) : D (g*t) = D g + D t := by
    funext i
    apply VariableSplitSymbolCochain.unique hξ
    apply mul_right_cancel₀ (nz i)
    rw [←act,AlgEquiv.mul_apply,act t,map_mul,map_pow,fix,act,Pi.add_apply,pow_add_mod hξ]
    ac_rfl
  suffices h : ∃ g, D g = fun i => ℓ (X i) by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,fun i => by rw [act,hg]⟩
  apply coordinates D law
  intro a ha
  rw [←evaluate_prod ℓ add]
  refine kills ℓ add (r:=∏ i, r i ^ (a i).val) ?_ ?_
  · rw [Units.coe_prod,map_prod,←Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_pow_eq_pow_val,map_pow,hr,pow_right_comm]
  · intro g
    rw [monomial hξ _ _ _ (D g) g (act g),ha,ZMod.val_zero,pow_zero,one_mul]

#print axioms coordinates
#print axioms finite

end
end Proofs.Beal.VariableSplitSymbolFunctional
