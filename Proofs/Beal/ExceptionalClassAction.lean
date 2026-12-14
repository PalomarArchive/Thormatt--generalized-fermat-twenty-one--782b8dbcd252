module

public import Proofs.Beal.ExceptionalStickelberger
public import Proofs.Beal.VariableClassAction
public import Proofs.Beal.VariableFields
import all Proofs.Beal.VariableTransfer
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.Tactic

/-! # The exceptional smoothing operator on cyclotomic ideal classes -/

@[expose] public section
namespace Proofs.Beal.ExceptionalClassAction
open NumberField ExceptionalStickelberger IsCyclotomicExtension.Rat
open scoped Pointwise nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable (p : ℕ) [NeZero p]
abbrev G := (ZMod (p*5))ˣ

def residues : G p ≃ UnitResidue p where
  toFun v := ⟨⟨(v : ZMod (p*5)).val,by simpa only [Nat.mul_comm 5 p] using ZMod.val_lt (v : ZMod (p*5))⟩,
    by simpa only [Nat.mul_comm 5 p] using ZMod.val_coe_unit_coprime v⟩
  invFun b := ZMod.unitOfCoprime b.1.val (by simpa only [Nat.mul_comm p 5] using b.2)
  left_inv v := Units.ext (ZMod.natCast_zmod_val _)
  right_inv b := Subtype.ext (Fin.ext (ZMod.val_natCast_of_lt (by simpa only [Nat.mul_comm 5 p] using b.1.isLt)))

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*5} ℚ E]

abbrev Classes := Additive (ClassGroup (𝓞 E))

def forget : (E ≃ₐ[ℚ] E) →* (E ≃+* E) where
  toFun σ := σ.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

def classEnd : MulAut (ClassGroup (𝓞 E)) →* Module.End ℤ (Classes E) where
  toFun v := (MonoidHom.toAdditive v.toMonoidHom).toIntLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A unit residue acts through the inverse Galois automorphism. -/
def operator : G p →* Module.End ℤ (Classes E) :=
  (classEnd E).comp <| (VariableClassAction.action E).comp <| (forget E).comp <|
    (galEquivZMod (p*5) E).symm.toMonoidHom.comp (invMonoidHom : G p →* G p)

/-- The residue -1 in the reflection pieces acts by the actual CM conjugation. -/
theorem conjugation [IsCMField E] :
    (galEquivZMod (p*5) E).symm (-1) = (IsCMField.complexConj E).restrictScalars ℚ := by
  let z := IsCyclotomicExtension.zeta (p*5) ℚ E
  have hz := IsCyclotomicExtension.zeta_spec (p*5) ℚ E
  let σ := (galEquivZMod (p*5) E).symm (-1)
  have hc : IsCMField.complexConj E z = z⁻¹ := by
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀,IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hz.pow_eq_one,map_one])
      (NeZero.ne (p*5))
  have hs : σ z = z⁻¹ := by
    rw [galEquivZMod_apply_of_pow_eq (p*5) E σ hz.pow_eq_one]
    change z^(((galEquivZMod (p*5) E) ((galEquivZMod (p*5) E).symm (-1)) : G p) : ZMod (p*5)).val = _
    rw [MulEquiv.apply_symm_apply]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,hz.pow_eq_one_iff_dvd]
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    change (-1 : ZMod (p*5))+1=0
    exact neg_add_cancel _
  have eq := (hz.powerBasis ℚ).algHom_ext (f := σ.toAlgHom)
    (g := ((IsCMField.complexConj E).restrictScalars ℚ).toAlgHom)
    (by rw [IsPrimitiveRoot.powerBasis_gen]; exact hs.trans hc.symm)
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun eq x)

def Smoothing : Prop :=
  ∀ I : Ideal (𝓞 E), (∏ σ : (E ≃ₐ[ℚ] E), (σ⁻¹ • I) ^
    ((p+1)*(galEquivZMod (p*5) E σ : ZMod (p*5)).val/(p*5))).IsPrincipal

private def integralTranslate (σ : E ≃ₐ[ℚ] E) (I : (Ideal (𝓞 E))⁰) : (Ideal (𝓞 E))⁰ :=
  ⟨σ • I.val, mem_nonZeroDivisors_of_ne_zero (fun h => by
    have eq := congrArg (σ⁻¹ • ·) h
    exact nonZeroDivisors.ne_zero I.2 (by simpa using eq))⟩

private theorem translate_class (σ : E ≃ₐ[ℚ] E) (I : (Ideal (𝓞 E))⁰) :
    VariableClassAction.action E σ.toRingEquiv (ClassGroup.mk0 I) = ClassGroup.mk0 (integralTranslate E σ I) := by
  rw [← ClassGroup.mk_mk0 E,VariableClassAction.action_mk,← ClassGroup.mk_mk0 E]
  apply congrArg (ClassGroup.mk E)
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv E E (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
    (FractionalIdeal.mk0 E I).val = _
  rw [FractionalIdeal.coe_mk0,VariableTransfer.transport,FractionalIdeal.coe_mk0]
  rfl

/-- Positive smoothing on integral ideals implies annihilation on every class. -/
theorem galois_sum (h : Smoothing p E) (x : Classes E) :
    ∑ v : G p, ((p+1)*(v : ZMod (p*5)).val/(p*5)) • operator p E v x = 0 := by
  obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective x.toMul
  let g := galEquivZMod (p*5) E
  let w (σ : E ≃ₐ[ℚ] E) := (p+1)*(g σ : ZMod (p*5)).val/(p*5)
  let J := ∏ σ : (E ≃ₐ[ℚ] E), (integralTranslate E σ⁻¹ I)^(w σ)
  have hj : ClassGroup.mk0 J = 1 := (ClassGroup.mk0_eq_one_iff J.2).mpr (by
    simpa only [J,integralTranslate,Submonoid.coe_finsetProd,SubmonoidClass.coe_pow,w,g] using h I.val)
  apply Additive.toMul.injective
  rw [toMul_sum,← Equiv.prod_comp g.toEquiv]
  change ∏ σ : (E ≃ₐ[ℚ] E), (VariableClassAction.action E
    ((g.symm ((g σ)⁻¹)).toRingEquiv) x.toMul) ^ (w σ) = 1
  simp only [← map_inv,MulEquiv.symm_apply_apply,← hI,translate_class]
  simpa only [J,map_prod,map_pow] using hj

variable {p E}

/-- The coordinates use the ordinary residue generators. The inversion is
    already in `operator`. -/
def Generates (p table : ℕ) (t u : G p) : Prop := ∀ b : Fin (5*p), b.val.Coprime (5*p) →
  ((t : ZMod (p*5))^logP p table b.val * (u : ZMod (p*5))^logFive b.val).val = b.val

instance (p table : ℕ) (t u : G p) : Decidable (Generates p table t u) :=
  inferInstanceAs (Decidable (∀ _b : Fin (5*p), _))

theorem unit_sum (table : ℕ) (t u : G p) (coords : Generates p table t u)
    (h : Smoothing p E) (x : Classes E) :
    unitAction p table (operator p E t) (operator p E u) x = 0 := by
  have hs := galois_sum p E h x
  rw [unitAction,← Equiv.sum_comp (residues p)]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro v _
  let b := residues p v
  have eq : t^logP p table b.1.val * u^logFive b.1.val = v := by
    apply Units.ext
    apply ZMod.val_injective
    exact coords b.1 b.2
  have act := congrArg (fun y => operator p E y x) eq
  simp only [map_mul,map_pow,mul_apply_eq_comp] at act
  simp only [← Nat.mul_comm p 5] at *
  exact congrArg (_ • ·) act

def Piece (p : ℕ) [NeZero p] (E : Type*) [Field E] [NumberField E]
    [IsCyclotomicExtension {p*5} ℚ E] (j : G p) (odd : Bool) :=
  {x : Classes E // 5 • x = 0 ∧ operator p E j x = -x ∧
    operator p E (-1) x = if odd then -x else x}

instance (j : G p) (odd : Bool) : Finite (Piece p E j odd) := Subtype.finite

def Reflection (p : ℕ) [NeZero p] (E : Type*) [Field E] [NumberField E]
    [IsCyclotomicExtension {p*5} ℚ E] (j : G p) : Prop :=
  Nat.card (Piece p E j false) ≤ Nat.card (Piece p E j true)

private theorem invol (v : G p) (h : v*v=1) (x : Classes E) :
    operator p E v (operator p E v x) = x := by
  change (operator p E v * operator p E v) x = _
  rw [← map_mul,h,map_one,one_apply_eq_self]

/-- If the odd part vanishes, reflection eliminates every fifth-torsion
    class inverted by the partial conjugation. -/
theorem vanish_of_reflection (j : G p) (reflects : Reflection p E j)
    (odd : ∀ y : Piece p E j true, y.val = 0) (x : Classes E)
    (five : 5 • x = 0) (neg : operator p E j x = -x) : x = 0 := by
  let C := operator p E (-1)
  have cc : C (C x) = x := invol (-1) (by simp) x
  have jc : operator p E j (C x) = -C x := by
    have eq := congrArg (fun v => operator p E v x) (mul_comm j (-1))
    simpa only [map_mul,mul_apply_eq_comp,neg,map_neg,C] using eq
  have cfive : 5 • C x = 0 := by rw [← map_nsmul,five,map_zero]
  have d : C x-x = 0 :=
    odd ⟨C x-x,by rw [smul_sub,cfive,five,sub_self],by rw [map_sub,jc,neg]; abel,
      by change C (C x-x) = -(C x-x); rw [map_sub,cc]; abel⟩
  have o : Subsingleton (Piece p E j true) :=
    ⟨fun a b => Subtype.ext ((odd a).trans (odd b).symm)⟩
  have e := Finite.card_le_one_iff_subsingleton.mp
    (reflects.trans (Finite.card_le_one_iff_subsingleton.mpr o))
  let a : Piece p E j false := ⟨x,five,neg,sub_eq_zero.mp d⟩
  let z : Piece p E j false := ⟨0,by simp,by simp,by simp⟩
  exact congrArg Subtype.val (e.elim a z)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The original descent input follows from the positive smoothing identity
    on integral ideals and the lower reflection inequality on the two pieces. -/
theorem inverted [Fact p.Prime] (hp : 5 < p)
    (table : ℕ) (t u : G p) (coords : Generates p table t u)
    (enum : Enumeration p table) (length : 2*((p-1)/2)=p-1)
    (plus minus : Certificate) (vp : Valid p 1 plus) (vm : Valid p 4 minus)
    (tn : t^((p-1)/2) = VariableFields.exponent hp)
    (u2 : u^2 = (-1)*VariableFields.exponent hp)
    (smooth : Smoothing p E) (reflects : Reflection p E (VariableFields.exponent hp)) :
    VariableDetection.NoInvertedClasses 5 (VariableFields.j E hp) := by
  let j := VariableFields.exponent hp
  let ρ := operator p E
  have commute : Commute (ρ t) (ρ u) := by
    change ρ t * ρ u = ρ u * ρ t
    rw [← map_mul,← map_mul,mul_comm t u]
  have ann := fun x => (unitAction_eq p table enum length (ρ t) (ρ u) x).symm.trans
    (unit_sum table t u coords smooth x)
  have odd (y : Piece p E j true) : y.val = 0 := by
    obtain ⟨x,five,hj,hc⟩ := y
    change ρ j x = -x at hj
    change ρ (-1) x = -x at hc
    apply simultaneous_trivial p plus minus vp vm (ρ t) (ρ u) commute ann x five
    · rw [← map_pow,tn]; exact hj
    · rw [← map_pow,u2,map_mul,mul_apply_eq_comp,hj,map_neg,hc,neg_neg]
  intro I five invertedIdeal
  let x := ClassGroup.mk E I
  have invj : j⁻¹ = j := Units.ext rfl
  have jx : ρ j (Additive.ofMul x) = -(Additive.ofMul x) := by
    change VariableClassAction.action E ((galEquivZMod (p*5) E).symm j⁻¹).toRingEquiv x = x⁻¹
    rw [invj]
    exact VariableClassAction.action_inverted _ _ I invertedIdeal
  exact congrArg Additive.toMul (vanish_of_reflection j reflects odd (Additive.ofMul x) five jx)


end
end Proofs.Beal.ExceptionalClassAction
