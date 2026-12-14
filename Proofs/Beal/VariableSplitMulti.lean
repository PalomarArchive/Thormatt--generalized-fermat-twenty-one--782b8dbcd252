module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Separating exceptional lines at a fixed division depth -/

@[expose] public section
namespace Proofs.Beal.VariableSplitMulti
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {q : ℕ} [Fact q.Prime] {C ι : Type*} [CommGroup C] (σ : C →* C)
    (a : ι → ℕ) (t : ι → C)

theorem eigen_eq {x : C} (e : x^q=1) (nz : x ≠ 1) {u v : ℕ} (h : x^u=x^v) :
    (u : ZMod q) = (v : ZMod q) := by
  have eq := pow_eq_pow_iff_modEq.mp h
  rw [orderOf_eq_prime e nz] at eq
  exact (ZMod.natCast_eq_natCast_iff ..).mpr eq

/-- A multiplicative version of independence of eigenspaces. The
endomorphism need only preserve the specified lines. -/
theorem independent (s : Finset ι)
    (inj : Set.InjOn (fun j => (a j : ZMod q)) ↑s)
    (tor : ∀ i ∈ s, t i ^ q = 1)
    (eig : ∀ i ∈ s, σ (t i) = t i ^ a i)
    (rel : ∏ i ∈ s, t i = 1) : ∀ i ∈ s, t i = 1 := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at rel
    let f : C →* C := σ / powMonoidHom (a i)
    have app (x : C) : f x = σ x / x^(a i) := rfl
    have fi : f (t i)=1 := by rw [app,eig i (by simp),div_eq_one]
    have e := congrArg f rel
    rw [map_mul,fi,one_mul,map_prod,map_one] at e
    have sub : ∀ j ∈ s, j ∈ insert i s := fun _ hj => Finset.mem_insert_of_mem hj
    have zero := ih (fun j => f (t j)) (inj.mono (show (s:Set ι) ⊆ ↑(insert i s) from
      fun j hj => sub j hj)) (fun j hj => by rw [←map_pow,tor _ (sub j hj),map_one])
      (fun j hj => by rw [app,map_div,map_pow,eig j (sub j hj),div_pow,pow_right_comm (t j) (a j),map_pow,eig j (sub j hj)]) e
    have rest (j : ι) (hj : j ∈ s) : t j=1 := by
      by_contra nz
      have z := zero j hj
      rw [app,eig j (sub j hj),div_eq_one] at z
      have eq : j=i := inj (sub j hj) (by simp) (eigen_eq (tor _ (sub j hj)) nz z)
      exact hi (eq ▸ hj)
    rw [Finset.prod_eq_one rest,mul_one] at rel
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact rel
    · exact rest j h

/-- A tame eigenvalue constraint on a product holds on each of the
factors. No bound on the number of exceptional lines is needed. -/
theorem separate (s : Finset ι)
    (inj : Set.InjOn (fun j => (a j : ZMod q)) ↑s)
    (tor : ∀ i ∈ s, t i ^ q = 1)
    (eig : ∀ i ∈ s, σ (t i) = t i ^ a i)
    (d : ℕ) (rel : σ (∏ i ∈ s, t i) ^ d = ∏ i ∈ s, t i) :
    ∀ i ∈ s, t i ≠ 1 → (a i : ZMod q) * d = 1 := by
  let f : C →* C := ((powMonoidHom d).comp σ) / MonoidHom.id _
  have app (x : C) : f x = σ x ^ d / x := rfl
  have h : ∏ i ∈ s, f (t i) = 1 := by rw [←map_prod,app,rel,div_eq_one]
  have zero := independent σ a (fun i => f (t i)) s inj
    (fun i hi => by rw [←map_pow,tor i hi,map_one]) (fun i hi => by
      rw [app,map_div,map_pow,eig i hi,map_pow,eig i hi,div_pow,pow_right_comm _ (a i) d]) h
  intro i hi nz
  have e := zero i hi
  rw [app,eig i hi,div_eq_one,←pow_mul] at e
  simpa only [Nat.cast_mul,Nat.cast_one] using eigen_eq (tor i hi) nz (e.trans (pow_one (t i)).symm)


/-- A nontrivial product satisfying a single weight condition equals one
factor. Each factor may itself be an arbitrary element of its eigenspace. -/
theorem select (s : Finset ι)
    (inj : Set.InjOn (fun j => (a j : ZMod q)) ↑s)
    (tor : ∀ i ∈ s, t i ^ q = 1)
    (eig : ∀ i ∈ s, σ (t i) = t i ^ a i)
    (d : ℕ) {c : C} (hc : c = ∏ i ∈ s, t i)
    (rel : σ c ^ d = c) (nz : c ≠ 1) :
    ∃ i ∈ s, c = t i ∧ (a i : ZMod q) * d = 1 := by
  classical
  rw [hc] at rel nz ⊢
  have sep := separate σ a t s inj tor eig d rel
  obtain ⟨i,hi,ne⟩ : ∃ i ∈ s, t i ≠ 1 := by
    by_contra! none
    exact nz (Finset.prod_eq_one none)
  have eq := sep i hi ne
  refine ⟨i,hi,Finset.prod_eq_single_of_mem i hi ?_,eq⟩
  intro j hj diff
  by_contra h
  have dn : (d:ZMod q) ≠ 0 := right_ne_zero_of_mul_eq_one eq
  exact diff (inj hj hi (mul_right_cancel₀ dn ((sep j hj h).trans eq.symm)))

#print axioms select
#print axioms independent
#print axioms separate

end
end Proofs.Beal.VariableSplitMulti
