module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # A valuation bound from a cyclic root of inversion

Let σ act on a finite abelian group G. Suppose σ raised to 2^a
inverts a nonidentity element of odd prime order q. The subgroup
of all such inverted q-torsion has cardinality q^m. Its nonidentity
elements split into cycles of length 2^(a+1). Consequently the order
of q modulo 2^(a+1) divides m, and q^m divides the order of G.
-/

@[expose] public section
namespace Proofs.Beal.VariableFreeAction
open Function Finset
noncomputable section

private theorem cycles {X : Type*} (f : X → X) (hf : Injective f)
    (n : ℕ) (pos : 0 < n) (S : Finset X)
    (stable : ∀ x ∈ S, f x ∈ S) (period : ∀ x ∈ S, minimalPeriod f x = n) :
    n ∣ S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    let T := ((List.range (minimalPeriod f x)).map (fun i => f^[i] x)).toFinset
    have hxper : x ∈ periodicPts f := by
      by_contra e
      have := minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr e
      rw [period x hx] at this
      omega
    have mem (y : X) : y ∈ T ↔ ∃ i, f^[i] x = y := by
      rw [← mem_periodicOrbit_iff hxper,periodicOrbit_def,Cycle.mem_coe_iff]
      exact List.mem_toFinset
    have card : T.card = n := by
      unfold T
      rw [List.toFinset_card_of_nodup, List.length_map, List.length_range, period x hx]
      exact nodup_periodicOrbit (f:=f) (x:=x)
    have sub : T ⊆ S := by
      intro y hy
      obtain ⟨i,rfl⟩ := (mem y).mp hy
      clear hy
      induction i with
      | zero => exact hx
      | succ i hi => rw [iterate_succ_apply']; exact stable _ hi
    have small : S \ T ⊂ S := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 ((mem x).mpr ⟨0,rfl⟩)
    have kept : ∀ y ∈ S \ T, f y ∈ S \ T := by
      intro y hy
      obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨stable _ ys, fun h => yn ?_⟩
      obtain ⟨i,hi⟩ := (mem _).mp h
      rcases i with _|i
      · have e : f^[n] x = x := by
          rw [← period x hx]
          exact isPeriodicPt_minimalPeriod f x
        refine (mem _).mpr ⟨n-1, hf ?_⟩
        rw [← iterate_succ_apply' f (n-1) x,show (n-1).succ=n by omega,e]
        exact hi
      · exact (mem _).mpr ⟨i,hf ((iterate_succ_apply' f i x).symm.trans hi)⟩
    have tail := ih _ small kept (fun y hy => period y (mem_sdiff.mp hy).1)
    have eq := card_sdiff_add_card_eq_card sub
    rw [←eq]
    exact dvd_add tail (by rw [card])

variable {G : Type*} [CommGroup G] [Finite G] {q a : ℕ}

def inverted (q a : ℕ) (σ : MulAut G) : Subgroup G where
  carrier := {x | x^q = 1 ∧ (σ^(2^a:ℕ)) x = x⁻¹}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by rw [mul_pow,hx,hy,one_mul], by rw [map_mul,hx',hy',mul_inv]⟩
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    exact ⟨by rw [inv_pow,hx,inv_one], by rw [map_inv,hx']⟩

omit [Finite G] in
private theorem iteration (σ : MulAut G) (x : G) (n : ℕ) : σ^[n] x = (σ^n) x := by
  induction n with
  | zero => rfl
  | succ n h => rw [iterate_succ_apply',h,pow_succ']; rfl

variable [hq : Fact q.Prime]

theorem cycles_dvd (σ : MulAut G) (a : ℕ) (odd : Odd q) :
    2^(a+1) ∣ Nat.card (inverted q a σ) - 1 := by
  classical
  let H := inverted q a σ
  let _ := Fintype.ofFinite G
  let S := (univ.filter fun x => x ∈ H).erase 1
  have card : S.card = Nat.card H - 1 := by
    rw [Nat.card_eq_fintype_card]
    unfold S
    rw [card_erase_of_mem (by simp)]
    simp [Fintype.card_subtype]
  rw [←card]
  apply cycles σ σ.injective _ (by positivity)
  · intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have h : x ∈ H := (mem_filter.mp hx).2
    apply mem_erase.mpr
    refine ⟨fun he => hne (σ.injective (he.trans (map_one σ).symm)),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    refine ⟨by rw [←map_pow,h.1,map_one],?_⟩
    change ((σ^(2^a:ℕ))*σ) x = _
    rw [←pow_succ,pow_succ']
    change σ ((σ^(2^a:ℕ)) x) = _
    rw [h.2,map_inv]
  intro x hx
  have h : x ∈ H := (mem_filter.mp (mem_erase.mp hx).2).2
  have ox : orderOf x = q := orderOf_eq_prime h.1 (mem_erase.mp hx).1
  apply minimalPeriod_eq_prime_pow
  · change ¬ σ^[2^a] x = x
    rw [iteration,h.2]
    intro eq
    have dvd : q ∣ 2 := by
      rw [←ox]
      exact orderOf_dvd_of_pow_eq_one (by rw [sq]; exact (congrArg (· * x) eq.symm).trans (inv_mul_cancel x))
    exact (show q ≠ 2 by obtain ⟨k,hk⟩ := odd; omega) ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp dvd)
  · change σ^[2^(a+1)] x = x
    rw [iteration,pow_succ,mul_two,pow_add]
    change (σ^(2^a:ℕ)) ((σ^(2^a:ℕ)) x) = x
    rw [h.2,map_inv,h.2,inv_inv]

/-- A nontrivial inverted class forces this much q-divisibility. -/
theorem threshold (σ : MulAut G) (odd : Odd q) {x : G} (ne : x ≠ 1)
    (killed : x^q = 1) (inv : (σ^(2^a:ℕ)) x = x⁻¹) :
    q ^ orderOf (q : ZMod (2^(a+1))) ∣ Nat.card G := by
  let H := inverted q a σ
  have hqG : IsPGroup q H := by
    intro y
    refine ⟨1, Subtype.ext ?_⟩
    rw [pow_one,Subgroup.coe_pow,Subgroup.coe_one]
    exact y.property.1
  obtain ⟨m,hm⟩ := hqG.exists_card_eq
  let y : H := ⟨x,killed,inv⟩
  have hy : y ≠ 1 := fun e => ne (congrArg Subtype.val e)
  let _ : Nontrivial H := ⟨y,1,hy⟩
  have pos : 0 < m := by
    have ht : 1 < Nat.card H := Finite.one_lt_card
    by_contra! e
    rw [show m=0 by omega, pow_zero] at hm
    omega
  have eq : (q : ZMod (2^(a+1))) ^ m = 1 := by
    have h : 2^(a+1) ∣ Nat.card H - 1 := cycles_dvd σ a odd
    rw [hm, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hq.out.pos),
      Nat.cast_pow, Nat.cast_one] at h
    exact sub_eq_zero.mp h
  have hd := orderOf_dvd_of_pow_eq_one eq
  exact (pow_dvd_pow q (Nat.le_of_dvd pos hd)).trans
    (hm ▸ H.card_subgroup_dvd_card)

#print axioms cycles_dvd
#print axioms threshold

end
end Proofs.Beal.VariableFreeAction
