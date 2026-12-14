module

public import Proofs.Beal.VariableConductorSubfields
public import Proofs.Beal.VariableConductorFields
import all Proofs.Beal.VariableAwayFields
import Mathlib.Tactic

/-! # The three involutions on the conductor base

Complex conjugation C inverts the q-th roots. The restriction J of j
fixes them and remains nontrivial since the relative degree above the
base is odd. For p = 2q+1, each of J, C, JC fixes a degree q−1 field.
Only C and JC are needed to bound the J-inverted classes.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorKlein
open NumberField VariableClassAction VariableAwayFields VariableConductorGenerator
open VariableConductorFields VariableConductorSubfields
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q) (odd : Odd q)

def J : K E h ≃ₐ[ℚ] K E h := (j₀ E h).toRatAlgEquiv

theorem J_sq : J E h ^ 2 = 1 := by
  rw [sq]
  apply AlgEquiv.ext
  intro x
  exact square E h x

include odd in
theorem cm_K : IsCMField (K E h) := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  have hq' : 2 < q := by
    have := hq.out.two_le
    obtain ⟨n,hn⟩ := odd
    omega
  let _ : IsTotallyComplex (K E h) := by
    let t := IntermediateField.adjoin ℚ ({smallRoot E h} : Set (K E h))
    let _ : IsCyclotomicExtension {q} ℚ t :=
      (smallPrimitive E h).intermediateField_adjoin_isCyclotomicExtension ℚ
    let _ : IsTotallyComplex t := IsCyclotomicExtension.Rat.isTotallyComplex t hq'
    exact isTotallyComplex_of_algebra t (K E h)
  exact IsCMField.of_isAbelianGalois (K E h)

def C : K E h ≃ₐ[ℚ] K E h :=
  let _ := cm_K E h odd
  (IsCMField.complexConj (K E h)).restrictScalars ℚ

theorem C_sq : C E h odd ^ 2 = 1 := by
  let _ := cm_K E h odd
  rw [sq]
  apply AlgEquiv.ext
  intro x
  exact IsCMField.complexConj_apply_apply (K E h) x

theorem commute : Commute (J E h) (C E h odd) := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  exact mul_comm' _ _

theorem C_root : C E h odd (smallRoot E h) = (smallRoot E h)⁻¹ := by
  let _ := cm_K E h odd
  exact complex_root (K E h) hq.out.pos (smallPrimitive E h).pow_eq_one

theorem JC_root : (J E h * C E h odd) (smallRoot E h) = (smallRoot E h)⁻¹ := by
  rw [AlgEquiv.mul_apply,C_root,map_inv₀]
  exact congrArg Inv.inv (fixed_root E h)

include odd in
private theorem inverse_ne (δ : K E h ≃ₐ[ℚ] K E h)
    (inv : δ (smallRoot E h) = (smallRoot E h)⁻¹) : δ ≠ 1 := by
  intro eq
  rw [eq,AlgEquiv.one_apply] at inv
  have hd : q ∣ 2 := by
    apply ((smallPrimitive E h).pow_eq_one_iff_dvd 2).mp
    rw [sq]
    exact (congrArg (· * smallRoot E h) inv).trans
      (inv_mul_cancel₀ ((smallPrimitive E h).ne_zero hq.out.ne_zero))
  exact hq.out.ne_one (Nat.eq_one_of_dvd_coprimes odd.coprime_two_right (dvd_refl q) hd)

theorem C_ne : C E h odd ≠ 1 := inverse_ne E h odd _ (C_root E h odd)
theorem JC_ne : J E h * C E h odd ≠ 1 := inverse_ne E h odd _ (JC_root E h odd)

theorem fixed_C : (Fixed (C E h odd)).toSubfield = maximalRealSubfield (K E h) := by
  let _ := cm_K E h odd
  apply SetLike.ext
  intro x
  change x ∈ Fixed (C E h odd) ↔ _
  rw [Fixed,IntermediateField.mem_fixedField_iff,Subgroup.forall_mem_zpowers]
  exact (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g := C E h odd) (a := x)).trans
    (IsCMField.complexConj_eq_self_iff (K E h) x)

theorem tame_power (x : ClassGroup (𝓞 (K E h))) (inv : action (K E h) (j₀ E h) x = x⁻¹) :
    x ^ bound (J E h) (C E h odd) = 1 :=
  inverted_power _ _ (J_sq E h) (C_sq E h odd) (commute E h odd) x inv

theorem tame_class_number (hJ : q.Coprime (classNumber (Fixed (J E h))))
    (hC : q.Coprime (classNumber (Fixed (C E h odd))))
    (hJC : q.Coprime (classNumber (Fixed (J E h * C E h odd)))) :
    q.Coprime (classNumber (K E h)) :=
  class_number _ _ odd (J_sq E h) (C_sq E h odd) (commute E h odd) hJ hC hJC

variable (g : IsPrimitiveRoot (4:ZMod p) q) (safe : p=2*q+1)

include odd g in
theorem J_ne : J E h ≠ 1 := by
  intro eq
  let H := Subgroup.zpowers (sigma4 E h)
  have mem : sigma E h ∈ H := by
    rw [←IntermediateField.fixingSubgroup_fixedField H,IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact congrArg (fun y : K E h => (y:E)) (DFunLike.congr_fun eq (⟨x,hx⟩ : K E h))
  have dvd := H.orderOf_dvd_natCard mem
  dsimp only [H] at dvd
  rw [order_sigma,Nat.card_zpowers,order_sigma4 E h g] at dvd
  exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dvd)

include g safe in
theorem degrees :
    Module.finrank ℚ (Fixed (J E h)) = q-1 ∧
    Module.finrank ℚ (Fixed (C E h odd)) = q-1 ∧
    Module.finrank ℚ (Fixed (J E h * C E h odd)) = q-1 := by
  have deg (δ : K E h ≃ₐ[ℚ] K E h) (hs : δ^2=1) (hne : δ ≠ 1) :
      Module.finrank ℚ (Fixed δ) = q-1 := by
    have d := Module.finrank_mul_finrank ℚ (Fixed δ) (K E h)
    rw [fixed_degree δ hs hne,base_degree E h g safe] at d
    omega
  refine ⟨deg _ (J_sq E h) (J_ne E h odd g),deg _ (C_sq E h odd) (C_ne E h odd),
    deg _ ?_ (JC_ne E h odd)⟩
  rw [(commute E h odd).mul_pow,J_sq,C_sq,one_mul]

#print axioms tame_power
#print axioms fixed_C
#print axioms tame_class_number
#print axioms degrees

end
end Proofs.Beal.VariableConductorKlein
