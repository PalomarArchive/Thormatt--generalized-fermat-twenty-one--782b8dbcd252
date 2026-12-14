module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.GaussSum
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Tactic

/-! # A quadratic generator of the tame fixed field

Suppose p = 2q+1 with q odd, and 4 has order q modulo p. The two
signed orbits of 4 enumerate the nonzero residues and have opposite
quadratic characters. Their period difference is the quadratic Gauss
sum. Its square is −p, and inversion of the p-th root negates it.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorGauss
open AddChar IntermediateField
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime]
  {E : Type*} [Field E] {z : E}

def period (q : ℕ) (z : E) : E :=
  (∑ i : Fin q, z^(4^i.val:ℕ)) - ∑ i : Fin q, z⁻¹^(4^i.val:ℕ)

private def enumerate (p q : ℕ) : Option (Fin q ⊕ Fin q) → ZMod p
  | none => 0
  | some (.inl i) => 4^i.val
  | some (.inr i) => -(4^i.val)

variable (safe : p=2*q+1) (odd : Odd q) (four : IsPrimitiveRoot (4 : ZMod p) q)

include safe odd in
private theorem sign : quadraticChar (ZMod p) (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare,ZMod.exists_sq_eq_neg_one_iff]
  obtain ⟨m,hm⟩ := odd
  omega

include odd four in
private theorem pos (i : Fin q) : quadraticChar (ZMod p) (4^i.val) = 1 := by
  have h : quadraticChar (ZMod p) 4 = 1 := by
    apply (quadraticChar_one_iff_isSquare (four.ne_zero odd.pos.ne')).mpr
    exact ⟨2, by ring⟩
  rw [map_pow,h,one_pow]

include safe odd four in
private theorem neg (i : Fin q) : quadraticChar (ZMod p) (-(4^i.val)) = -1 := by
  rw [neg_eq_neg_one_mul,map_mul,sign safe odd,pos odd four,mul_one]

include safe odd four in
private theorem bijective : Function.Bijective (enumerate p q) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  have ne (i : Fin q) := pow_ne_zero i.val (four.ne_zero odd.pos.ne')
  have diff (i k : Fin q) : (4:ZMod p)^i.val ≠ -(4^k.val) := by
    intro h
    have eq := congrArg (quadraticChar (ZMod p)) h
    rw [pos odd four,neg safe odd four] at eq
    norm_num at eq
  constructor
  · rintro (_|⟨i|i⟩) (_|⟨k|k⟩) h
    all_goals simp only [enumerate] at h
    · rfl
    · exact ((ne k) h.symm).elim
    · exact ((neg_ne_zero.mpr (ne k)) h.symm).elim
    · exact ((ne i) h).elim
    · rw [show i=k from Fin.ext (four.pow_inj i.isLt k.isLt h)]
    · exact (diff i k h).elim
    · exact ((neg_ne_zero.mpr (ne i)) h).elim
    · exact (diff k i h.symm).elim
    · rw [show i=k from Fin.ext (four.pow_inj i.isLt k.isLt (neg_inj.mp h))]
  · rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,ZMod.card]
    omega

include safe odd four in
/-- The explicit period is the quadratic Gauss sum, with the sign fixed
by the chosen primitive p-th root. -/
theorem period_eq (hz : IsPrimitiveRoot z p) :
    period q z = gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom E))
      (zmodChar p hz.pow_eq_one) := by
  have add (i : Fin q) : zmodChar p hz.pow_eq_one (4^i.val) = z^(4^i.val:ℕ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      zmodChar_apply' hz.pow_eq_one (4^i.val)
  let f := fun a : ZMod p => (quadraticChar (ZMod p) a : E) * zmodChar p hz.pow_eq_one a
  have eq : ∑ k, f (enumerate p q k) = ∑ a, f a :=
    Fintype.sum_equiv (Equiv.ofBijective _ (bijective safe odd four)) _ _ (fun _ => rfl)
  change period q z = ∑ a, f a
  rw [←eq,Fintype.sum_option,Fintype.sum_sum_type]
  simp only [f,enumerate,quadraticChar_zero,Int.cast_zero,zero_mul,zero_add,pos odd four,
    neg safe odd four,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,map_neg_eq_inv,add,
    Finset.sum_neg_distrib,period,sub_eq_add_neg,inv_pow]

include safe odd four in
theorem period_sq [CharZero E] (hz : IsPrimitiveRoot z p) : period q z ^ 2 = -(p:E) := by
  have ne : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    have := odd.pos
    omega
  have c := (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom E)
  have hc := (MulChar.ringHomComp_ne_one_iff
    (show Function.Injective (Int.castRingHom E) from Int.cast_injective)).mpr
    (quadraticChar_ne_one ne)
  rw [period_eq safe odd four hz,gaussSum_sq hc c (zmodChar_primitive_of_primitive_root p hz),
    MulChar.ringHomComp_apply,sign safe odd,ZMod.card]
  simp

include odd four in
theorem period_shift (hz : IsPrimitiveRoot z p) : period q (z^4) = period q z := by
  let : NeZero q := ⟨odd.pos.ne'⟩
  have step (i : Fin q) : 4 * 4^i.val ≡ 4^(i+1 : Fin q).val [MOD p] := by
    have hn : (i+1 : Fin q).val = (i.val+1)%q := by
      rw [Fin.val_add,show (1:Fin q).val = 1%q from rfl,Nat.add_mod_mod]
    rw [←ZMod.natCast_eq_natCast_iff,hn,←pow_succ']
    simp only [Nat.cast_pow,Nat.cast_ofNat,←pow_eq_pow_mod _ four.pow_eq_one]
  have shift (a : E) (ha : a^p = 1) :
      (∑ i : Fin q, (a^4)^(4^i.val:ℕ)) = ∑ i : Fin q, a^(4^i.val:ℕ) := by
    apply Fintype.sum_equiv (Equiv.addRight (1:Fin q))
    intro i
    rw [←pow_mul]
    exact pow_eq_pow_of_modEq (step i) ha
  rw [period,period,←inv_pow,shift z hz.pow_eq_one,shift z⁻¹ hz.inv.pow_eq_one]

theorem period_neg (q : ℕ) (z : E) : period q z⁻¹ = -period q z := by
  rw [period,period,inv_inv,neg_sub]

theorem map_period (q : ℕ) (z : E) (f : E →+* E) : f (period q z) = period q (f z) := by
  simp only [period,map_sub,map_sum,map_pow,map_inv₀]

variable {K : Type*} [Field K]

/-- The explicit generator descends to the field fixed by the cyclic action. -/
theorem exists_root [CharZero E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (hz : IsPrimitiveRoot z p) (safe : p=2*q+1) (odd : Odd q)
    (four : IsPrimitiveRoot (4 : ZMod p) q)
    (τ : E ≃ₐ[K] E) (gen : ∀ σ, σ ∈ Subgroup.zpowers τ) (τz : τ z = z^4)
    (j : E ≃+* E) (jz : j z = z⁻¹) (j₀ : K ≃+* K)
    (compat : ∀ x : K, j (algebraMap K E x) = algebraMap K E (j₀ x)) :
    ∃ a : K, a^2 = -(p:K) ∧ j₀ a = -a ∧ algebraMap K E a = period q z := by
  have fixed : τ (period q z) = period q z := by
    change τ.toRingEquiv.toRingHom _ = _
    rw [map_period]
    exact (congrArg (period q) τz).trans (period_shift odd four hz)
  have all (σ : E ≃ₐ[K] E) : σ (period q z) = period q z := by
    obtain ⟨n,rfl⟩ := gen σ
    exact (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy
      (g := τ) (a := period q z)).mpr fixed n
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=K) _).mpr all
  refine ⟨a,?_,?_,ha⟩
  · apply (algebraMap K E).injective
    rw [map_pow,ha,map_neg,map_natCast,period_sq safe odd four hz]
  · apply (algebraMap K E).injective
    rw [←compat,map_neg,ha]
    exact (map_period q z j.toRingHom).trans
      ((congrArg (period q) jz).trans (period_neg q z))

/-- A negated root generates the quadratic layer over any fixed subfield
of index two. -/
theorem generates [CharZero K] {L : Type*} [Field L] [Algebra L K] [FiniteDimensional L K]
    (deg₂ : Module.finrank L K = 2) (j₀ : K ≃+* K)
    (fix : ∀ x : L, j₀ (algebraMap L K x) = algebraMap L K x)
    {a : K} (sq : a^2 = -(p:K)) (neg : j₀ a = -a) :
    IntermediateField.adjoin L {a} = ⊤ := by
  have nonzero : a ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0),eq_comm,neg_eq_zero] at sq
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) sq
  have hs := isSimpleOrder_of_finrank_prime L K (by rw [deg₂]; decide)
  apply (hs.eq_bot_or_eq_top L⟮a⟯).resolve_left
  intro h
  obtain ⟨b,hb⟩ := mem_bot.mp (adjoin_simple_eq_bot_iff.mp h)
  have eq : j₀ a = a := hb ▸ fix b
  exact nonzero (neg_eq_self.mp (neg.symm.trans eq))

/-- An absolute presentation. The primitive q-th root and the negated
quadratic generator together generate all of K over the rationals. -/
theorem compositum [CharZero K] [FiniteDimensional ℚ K] [hq : Fact q.Prime]
    (deg : Module.finrank ℚ K = 2*(q-1)) (j₀ : K ≃+* K)
    {ξ : K} (hξ : IsPrimitiveRoot ξ q) (fix : j₀ ξ = ξ)
    {a : K} (sq : a^2 = -(p:K)) (neg : j₀ a = -a) : ℚ⟮ξ,a⟯ = ⊤ := by
  let T := ℚ⟮ξ⟯
  let _ : IsCyclotomicExtension {q} ℚ T := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have d : Module.finrank T K = 2 := by
    have h := Module.finrank_mul_finrank ℚ T K
    rw [IsCyclotomicExtension.finrank T (Polynomial.cyclotomic.irreducible_rat hq.out.pos),
      Nat.totient_prime hq.out,deg,mul_comm 2] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hq.out.one_lt) h
  have h : j₀.toRingHom.toRatAlgHom.comp T.val = T.val := by
    apply adjoin_algHom_ext ℚ
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact fix
  have ht (x : T) : j₀ (algebraMap T K x) = algebraMap T K x := DFunLike.congr_fun h x
  have gen := generates d j₀ ht sq neg
  rw [←adjoin_simple_adjoin_simple,gen,restrictScalars_top]

#print axioms period_eq
#print axioms period_sq
#print axioms period_shift
#print axioms exists_root
#print axioms generates
#print axioms compositum

end
end Proofs.Beal.VariableConductorGauss
