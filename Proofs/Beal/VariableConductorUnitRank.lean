module

public import Proofs.Beal.VariableConductorNormData
public import Proofs.Beal.VariableOrbit
import Mathlib.Tactic

/-! # The unit rank in the quadratic layer over the q-th cyclotomic field

If j fixes the q-th roots then each torsion unit divided by its j-image
is a q-th power. For a torsion unit of order qd this follows by fixing
its d-th power. Thus the Dirichlet-coordinate argument applies without
computing the torsion order of the quadratic layer.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorUnitRank
open NumberField VariableDetection VariableOrbit VariableCover VariableLocalization
open VariableConductorNormData (J)
noncomputable section
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K] {q : ℕ} [hq : Fact q.Prime]

/-- The q-primary torsion can have any order. Fixing the q-th roots suffices. -/
theorem torsion (j : K ≃+* K) {ξ : K} (hξ : IsPrimitiveRoot ξ q) (fix : j ξ = ξ)
    (t : Units.torsion K) : relativeClass q j t.val = 1 := by
  apply (trivial_iff q _).mpr
  rw [relative_val]
  let x : K := (t.val:K)
  let n := orderOf x
  have pos : 0 < n := by
    apply orderOf_pos_iff.mpr
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨Units.torsionOrder K,Units.torsionOrder_pos K,?_⟩
    have h := congrArg (fun u : (𝓞 K)ˣ => (u:K))
      (Units.pow_torsionOrder_eq_one K t.property)
    simpa only [Units.val_pow_eq_pow_val,map_pow,Units.val_one,map_one] using h
  have hn : IsPrimitiveRoot x n := IsPrimitiveRoot.orderOf x
  have aux (d : ℕ) (hd : 0 < d) (hp : IsPrimitiveRoot (x^q) d) (hf : j (x^d) = x^d) :
      ∃ y : K, x / j x = y^q := by
    let : NeZero d := ⟨hd.ne'⟩
    have one : (x/j x)^d = 1 := by
      rw [div_pow,←map_pow j,hf,div_self (pow_ne_zero _ (Units.coe_ne_zero t.val))]
    obtain ⟨a,_,ha⟩ := hp.eq_pow_of_pow_eq_one one
    exact ⟨x^a,ha.symm.trans (pow_right_comm _ _ _)⟩
  by_cases dv : q ∣ n
  · obtain ⟨d,hd⟩ := dv
    apply aux d (by rw [hd] at pos; exact Nat.pos_of_mul_pos_left pos) (hn.pow pos hd)
    have eq : (x^d)^q = 1 := by rw [pow_right_comm,←pow_mul,←hd,hn.pow_eq_one]
    obtain ⟨a,_,ha⟩ := hξ.eq_pow_of_pow_eq_one eq
    rw [←ha,map_pow,fix]
  · apply aux n pos (hn.pow_of_prime hq.out dv)
    rw [hn.pow_eq_one,map_one]

private theorem power (odd : Odd q) (j : K ≃+* K) (u : (𝓞 K)ˣ)
    (hu : j (u:K) = (u:K)⁻¹) (hc : relativeClass q j u = 1) :
    ∃ w : (𝓞 K)ˣ, u = w^q := by
  have sqr : relative j u = asUnit K u ^ 2 := by
    apply Units.ext
    rw [relative_val,hu,div_inv_eq_mul,Units.val_pow_eq_pow_val,sq]
    rfl
  have eq : VariableExclusion.powerClass q (asUnit K u) = 1 := by
    rw [← orderOf_eq_one_iff, ← Nat.dvd_one, ← odd.coprime_two_right]
    apply Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (VariableKernel.classes_exponent _))
    apply orderOf_dvd_of_pow_eq_one
    rw [←map_pow,←sqr]
    exact hc
  obtain ⟨y,hy⟩ := (trivial_iff q _).mp eq
  change (u:K) = y^q at hy
  have hi : IsIntegral ℤ y := IsIntegral.of_pow hq.out.pos (hy ▸ (u:𝓞 K).property)
  let v : 𝓞 K := ⟨y,hi⟩
  have hv : v^q = (u : 𝓞 K) := Subtype.ext hy.symm
  have unit : IsUnit v := (isUnit_pow_iff hq.out.ne_zero).mp (hv ▸ u.isUnit)
  exact ⟨unit.unit,Units.ext (by rw [Units.val_pow_eq_pow_val,IsUnit.unit_spec,hv])⟩

omit hq [NumberField K] in
private theorem word_inv (j : K ≃+* K) (v : J q → (𝓞 K)ˣ)
    (inv : ∀ i, j (v i:K) = (v i:K)⁻¹) (a : J q → ZMod q) :
    j (word v a : K) = (word v a : K)⁻¹ := by
  simp only [word,Units.coe_prod,Units.val_pow_eq_pow_val,map_prod,map_pow,inv,
    Finset.prod_inv_distrib,inv_pow]

variable {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {q} ℚ L]
  [Algebra L K] [FiniteDimensional L K]

theorem rank (odd : Odd q) (deg : Module.finrank L K = 2) :
    Units.rank L + Fintype.card (J q) = Units.rank K := by
  have hq2 : 2 < q := by
    have := hq.out.two_le
    obtain ⟨n,hn⟩ := odd
    omega
  have hr := IsCyclotomicExtension.zeta_spec q ℚ L
  have nrL := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hq2 hr
  have nrK := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hq2
    (hr.map_of_injective (algebraMap L K).injective)
  have sigL := InfinitePlace.card_add_two_mul_card_eq_rank L
  have sigK := InfinitePlace.card_add_two_mul_card_eq_rank K
  have tower := Module.finrank_mul_finrank ℚ L K
  have fin : Module.finrank ℚ L = q-1 := by
    rw [IsCyclotomicExtension.Rat.finrank q L,Nat.totient_prime hq.out]
  rw [deg] at tower
  rw [Units.rank,Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,nrL,nrK,Fintype.card_fin]
  omega

/-- Any independent system of q/2 inverted units spans the inverted units
modulo q-th powers, where q/2 denotes the integer quotient. -/
theorem span (odd : Odd q) (deg : Module.finrank L K = 2) (j : K ≃+* K)
    (fix : ∀ x : L, j (algebraMap L K x) = algebraMap L K x)
    (v : J q → (𝓞 K)ˣ) (inv : ∀ i, j (v i:K) = (v i:K)⁻¹)
    (ind : ∀ a : J q → ZMod q, (∃ y : (𝓞 K)ˣ, word v a = y^q) → a = 0)
    (u : (𝓞 K)ˣ) (hu : j (u:K) = (u:K)⁻¹) :
    ∃ (a : J q → ZMod q) (w : (𝓞 K)ˣ), u = word v a * w^q := by
  have inj : Function.Injective (fun a : J q → ZMod q => relativeClass q j (word v a)) :=
    word_injective (q := q) (D := PowerClasses q K) v j (MonoidHom.id _)
      (fun a h => ind a (power odd j _ (word_inv j v inv a) h))
  have hr := IsCyclotomicExtension.zeta_spec q ℚ L
  have tor := torsion j (hr.map_of_injective (algebraMap L K).injective) (fix _)
  obtain ⟨a,ha⟩ := VariableOrbit.span j fix (by rw [deg]; exact odd.coprime_two_left)
    tor v (rank odd deg) inj u
  have hd : j (↑(u / word v a):K) = (↑(u / word v a):K)⁻¹ := by
    change j (asUnit K (u / word v a):K) = (asUnit K (u / word v a):K)⁻¹
    rw [map_div,Units.val_div_eq_div_val,map_div₀,inv_div]
    change j (u:K) / j (word v a:K) = _
    rw [hu,word_inv j v inv,inv_div_inv]
    rfl
  obtain ⟨w,hw⟩ := power odd j (u / word v a) hd (by rw [map_div]; exact div_eq_one.mpr ha)
  exact ⟨a,w,(div_eq_iff_eq_mul.mp hw).trans (mul_comm ..)⟩

#print axioms torsion
#print axioms rank
#print axioms span

end
end Proofs.Beal.VariableConductorUnitRank
