module

public import Proofs.Beal.VariableAwayFields
import Mathlib.Tactic

/-! # The conductor automorphism of exponent four

Choose the unit of exponent four at p and one at q. Its order is q
whenever four has that order modulo p. The corresponding fixed field
contains the q-th roots, so a p-th root separates all relative conjugates.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorGenerator
open NumberField VariableAwayFields IsCyclotomicExtension.Rat
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def crt (h : Range p q) : ZMod (p*q) ≃+* ZMod p × ZMod q :=
  ZMod.chineseRemainder ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm)

omit hq in
theorem four_ne (h : Range p q) : (4 : ZMod p) ≠ 0 := by
  have nt : (2:ZMod p) ≠ 0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h.odd
  rw [show (4:ZMod p)=2*2 by norm_num]
  exact mul_ne_zero nt nt

def exponent4 (h : Range p q) : (ZMod (p*q))ˣ where
  val := (crt h).symm (4,1)
  inv := (crt h).symm ((4:ZMod p)⁻¹,1)
  val_inv := by rw [←map_mul]; simp [four_ne h]
  inv_val := by rw [←map_mul]; simp [four_ne h]

theorem exponent4_spec (h : Range p q) :
    ((exponent4 h).val.val : ZMod p) = 4 ∧ ((exponent4 h).val.val : ZMod q) = 1 := by
  have he : crt h (((exponent4 h).val.val : ℕ) : ZMod (p*q)) = (4,1) := by
    rw [ZMod.natCast_zmod_val]
    exact (crt h).apply_symm_apply _
  rw [map_natCast] at he
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q) (g : IsPrimitiveRoot (4:ZMod p) q)

def sigma4 : Gal(E/ℚ) := (galEquivZMod (p*q) E).symm (exponent4 h)

theorem sigma4_pow {x : E} (hx : x^(p*q)=1) :
    sigma4 E h x = x^(exponent4 h).val.val := by
  rw [galEquivZMod_apply_of_pow_eq (p*q) E (sigma4 E h) hx,sigma4,MulEquiv.apply_symm_apply]

theorem sigma4_p {x : E} (hx : x^p=1) : sigma4 E h x = x^4 := by
  have hd : (exponent4 h).val.val ≡ 4 [MOD p] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_ofNat,(exponent4_spec h).1]
  rw [sigma4_pow E h (by rw [pow_mul,hx,one_pow] : x^(p*q)=1),pow_eq_pow_of_modEq hd hx]

theorem sigma4_q {x : E} (hx : x^q=1) : sigma4 E h x = x := by
  have hd : (exponent4 h).val.val ≡ 1 [MOD q] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_one,(exponent4_spec h).2]
  rw [sigma4_pow E h (by rw [Nat.mul_comm,pow_mul,hx,one_pow] : x^(p*q)=1),
    pow_eq_pow_of_modEq hd hx,pow_one]

theorem sigma4_z : sigma4 E h (z E h) = z E h ^ 4 :=
  sigma4_p E h (z_primitive E h).pow_eq_one

theorem sigma4_xi : sigma4 E h (xi E h) = xi E h :=
  sigma4_q E h (xi_primitive E h).pow_eq_one

include g in
theorem order_sigma4 : orderOf (sigma4 E h) = q := by
  apply orderOf_eq_prime_iff.mpr
  constructor
  · apply (galEquivZMod (p*q) E).injective
    rw [map_pow,map_one,sigma4,MulEquiv.apply_symm_apply]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    change ((crt h).symm (4,1))^q = 1
    rw [←map_pow]
    simp [g.pow_eq_one]
  · intro eq
    have he : exponent4 h = 1 := by
      rw [sigma4] at eq
      exact (galEquivZMod (p*q) E).symm.injective (eq.trans (map_one _).symm)
    have : Fact (1 < p*q) := ⟨hp.out.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
    have e := (exponent4_spec h).1
    rw [he,Units.val_one,ZMod.val_one,Nat.cast_one] at e
    exact g.ne_one hq.out.one_lt e.symm

theorem sigma4_comm : (sigma4 E h).toRingEquiv * j E h = j E h * (sigma4 E h).toRingEquiv := by
  have eq : sigma4 E h * sigma E h = sigma E h * sigma4 E h := by
    apply (galEquivZMod (p*q) E).injective
    rw [map_mul,map_mul]
    exact mul_comm _ _
  exact congrArg AlgEquiv.toRingEquiv eq

theorem j_sq : j E h ^ 2 = 1 := by
  have per := pow_orderOf_eq_one (sigma E h)
  rw [order_sigma,sq] at per
  rw [sq]
  exact congrArg AlgEquiv.toRingEquiv per

abbrev base := IntermediateField.fixedField (Subgroup.zpowers (sigma4 E h))
abbrev K := ↥(base E h)

theorem mem_base (x : E) : x ∈ base E h ↔ sigma4 E h x = x := by
  rw [base,IntermediateField.mem_fixedField_iff,Subgroup.forall_mem_zpowers]
  exact MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g:=sigma4 E h)

theorem xi_mem : xi E h ∈ base E h := (mem_base E h _).mpr (sigma4_xi E h)

def τ : E ≃ₐ[K E h] E :=
  IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers (sigma4 E h))
    ⟨sigma4 E h,Subgroup.mem_zpowers _⟩

theorem tau_apply (x : E) : τ E h x = sigma4 E h x := rfl

theorem tau_z : τ E h (z E h) = z E h ^ 4 := sigma4_z E h

theorem tau_xi : τ E h (xi E h) = xi E h := sigma4_xi E h

theorem tau_comm : (τ E h).toRingEquiv * j E h = j E h * (τ E h).toRingEquiv :=
  sigma4_comm E h

include g in
theorem degq : Module.finrank (K E h) E = q :=
  (IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers (sigma4 E h))).trans
    ((Nat.card_zpowers _).trans (order_sigma4 E h g))

theorem gen (σ : E ≃ₐ[K E h] E) : σ ∈ Subgroup.zpowers (τ E h) := by
  let H := Subgroup.zpowers (sigma4 E h)
  let φ := IntermediateField.subgroupEquivAlgEquiv H
  let t : H := ⟨sigma4 E h,Subgroup.mem_zpowers _⟩
  obtain ⟨u,rfl⟩ := φ.surjective σ
  obtain ⟨n,hn⟩ := u.property
  have eq : t^n = u := Subtype.ext hn
  exact ⟨n,(map_zpow φ t n).symm.trans (congrArg φ eq)⟩

include g in
theorem period : τ E h ^ q = 1 := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  let _ := IsGalois.tower_top_of_isGalois ℚ (K E h) E
  have card : Nat.card (E ≃ₐ[K E h] E) = q := by
    rw [IsGalois.card_aut_eq_finrank,degq E h g]
  have eq : τ E h ^ Nat.card (E ≃ₐ[K E h] E) = 1 := pow_card_eq_one'
  rwa [card] at eq

/-- A primitive p-th root separates embeddings over the base because
the complementary q-th root already lies there. -/
theorem sep (σ : E ≃ₐ[K E h] E) (fixed : σ (z E h) = z E h) : σ = 1 := by
  let t := IsCyclotomicExtension.zeta (p*q) ℚ E
  have ht := IsCyclotomicExtension.zeta_spec (p*q) ℚ E
  have ne : t ≠ 0 := ht.ne_zero (Nat.mul_ne_zero hp.out.ne_zero hq.out.ne_zero)
  have fx : σ (xi E h) = xi E h := σ.commutes ⟨xi E h,xi_mem E h⟩
  have he : σ t / t = 1 := by
    rw [←orderOf_eq_one_iff,←Nat.dvd_one,←(Nat.coprime_primes hp.out hq.out).mpr h.ne.symm]
    apply Nat.dvd_gcd
    · apply orderOf_dvd_of_pow_eq_one
      rw [div_pow,←map_pow,show σ (t^p) = t^p from fx,div_self (pow_ne_zero _ ne)]
    · apply orderOf_dvd_of_pow_eq_one
      rw [div_pow,←map_pow,show σ (t^q) = t^q from fixed,div_self (pow_ne_zero _ ne)]
  have eq : (σ.restrictScalars ℚ).toAlgHom = (1 : Gal(E/ℚ)).toAlgHom := by
    apply (ht.powerBasis ℚ).algHom_ext
    rw [ht.powerBasis_gen ℚ]
    exact (div_eq_one_iff_eq ne).mp he
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun eq x)

#print axioms sigma4_z
#print axioms sigma4_xi
#print axioms order_sigma4
#print axioms j_sq
#print axioms tau_comm
#print axioms gen
#print axioms period
#print axioms degq
#print axioms sep

end
end Proofs.Beal.VariableConductorGenerator
