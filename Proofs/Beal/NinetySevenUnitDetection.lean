module

public import Proofs.Beal.NinetySevenGlobalKernel
public import Proofs.Beal.NinetySevenUnitWord
import Mathlib.Tactic

/-! # Detection of the full global unit subgroup at the conductor-485 place -/

@[expose] public section
namespace Proofs.Beal.NinetySevenUnitDetection
open _root_.Beal.NinetySevenUnits SeventeenCurveDescent NinetySevenRotation NinetySevenSaturation
open NinetySevenUnitWord
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
local instance : CommGroup (FifthClasses upper) := QuotientGroup.Quotient.commGroup _
local instance : CommGroup (FifthClasses Ambient) := QuotientGroup.Quotient.commGroup _

private theorem good (d : Bool) (i : J) : ¬97∣exponent d i*5 := by revert d i; decide +kernel
private theorem covers (m : ℕ) (lo : 1≤m) (hi : m≤48) :
    ∃ i : J, m=exponent false i ∨ m=exponent true i := by
  have finite : ∀ k : Fin 49, k.val≠0 → ∃ i : J, k.val=exponent false i ∨ k.val=exponent true i := by
    decide +kernel
  exact finite ⟨m,by omega⟩ (show m≠0 by omega)

private theorem reverse_power (i : J) : z^(exponent true i)=(z^(exponent false i))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_add]
  change z^(97-(orbit i).val+(orbit i).val)=1
  rw [Nat.sub_add_cancel (Nat.le_of_lt (orbit i).isLt),z_primitive.pow_eq_one]

private def fifth : upper := algebraMap basisField upper NinetySevenSaturation.globalRoot
private def unitFactor (d : Bool) (j : Index) : upperˣ := Units.mk0
  (1-globalZ^(exponent d (index j))*fifth^(frequency j)) (by
    have nz := (NinetySevenIntegralReduction.unit_factor (exponent d (index j)) (frequency j)
      (good d (index j))).ne_zero
    apply (map_ne_zero upper.val).mp
    change 1-z^(exponent d (index j))*xi^(frequency j)≠0
    intro eq
    apply nz
    apply Subtype.ext
    simpa only [Subalgebra.coe_sub,Subalgebra.coe_one,Subalgebra.coe_mul,Subalgebra.coe_pow,
      NinetySevenIntegralReduction.z_val,NinetySevenIntegralReduction.xi_val,Subalgebra.coe_zero] using eq)

private def ratio (j : Index) : upperˣ := unitFactor false j/unitFactor true j
private def cls (u : upperˣ) : GlobalValues := Additive.ofMul (QuotientGroup.mk' (fifthPowers upper) u)
private def word : (Index → ℤ) →+ GlobalValues where
  toFun a := ∑ j, a j • cls (ratio j)
  map_zero' := by simp
  map_add' a b := by
    apply Additive.toMul.injective
    simp only [Pi.add_apply,toMul_sum,toMul_zsmul,toMul_add,zpow_add,Finset.prod_mul_distrib]

private theorem each_mem (j : Index) : cls (ratio j)∈word.range := by
  refine ⟨fun k => if k=j then 1 else 0,?_⟩
  change ∑ k, (if k=j then (1:ℤ) else 0) • cls (ratio k) = _
  simp [ite_smul]

private theorem generator_matches (u : upperˣ) (m n : ℕ) (j : Index)
    (hu : ((u:upper):Ambient)=(1-z^m*xi^n)/(1-(z^m)⁻¹*xi^n))
    (hn : n=frequency j) (hm : m=exponent false (index j) ∨ m=exponent true (index j)) :
    cls u∈word.range := by
  subst n
  rcases hm with rfl | rfl
  · have id : u=ratio j := by
      apply Units.ext
      apply upper.val.injective
      change ((u:upper):Ambient)=(1-z^(exponent false (index j))*xi^(frequency j))/
        (1-z^(exponent true (index j))*xi^(frequency j))
      rw [hu,reverse_power]
    exact id ▸ each_mem j
  · have id : u=(ratio j)⁻¹ := by
      apply Units.ext
      apply upper.val.injective
      rw [Units.val_inv_eq_inv_val,map_inv₀]
      change ((u:upper):Ambient)=((1-z^(exponent false (index j))*xi^(frequency j))/
        (1-z^(exponent true (index j))*xi^(frequency j)))⁻¹
      rw [hu,reverse_power,inv_inv,inv_div]
    have value : cls u= -cls (ratio j) := by
      rw [id]
      exact map_inv (QuotientGroup.mk' (fifthPowers upper)) _
    rw [value]
    exact word.range.neg_mem (each_mem j)

private theorem contains : unitSpace ≤ word.range := by
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨u,m,n,rfl,hu,ml,mh,nl,nh⟩
  obtain ⟨i,hi⟩ := covers m ml mh
  rcases (show n=1 ∨ n=2 by omega) with hn|hn
  · exact generator_matches u m n (.inl i) hu hn hi
  · exact generator_matches u m n (.inr i) hu hn hi

private theorem five_one (v : GlobalValues) : v.toMul^5=1 := by
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (fifthPowers upper) v.toMul
  rw [←hu,←map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

private theorem reduce_weight (n : ℤ) (v : GlobalValues) : n • v=(n:F).val • v := by
  apply Additive.toMul.injective
  change v.toMul^n=v.toMul^(n:F).val
  rw [←zpow_natCast, ZMod.val_intCast]
  exact zpow_eq_zpow_emod' n (five_one v)

private def unitWord (e f : J → F) : upperˣ :=
  ∏ j : Index, (ratio j)^weight e f j
private def leftDigits (a : Index → ℤ) (i : J) : F := a (.inl i)
private def rightDigits (a : Index → ℤ) (i : J) : F := a (.inr i)

private theorem word_class (a : Index → ℤ) : word a=cls (unitWord (leftDigits a) (rightDigits a)) := by
  change ∑ j, a j • cls (ratio j)=_
  apply Additive.toMul.injective
  change (∑ j, a j • cls (ratio j)).toMul= (QuotientGroup.mk' (fifthPowers upper)) _
  rw [toMul_sum,unitWord,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [reduce_weight,map_pow,toMul_nsmul]
  cases j <;> rfl

private theorem unitWord_value (e f : J → F) :
    ((unitWord e f:upper):Ambient)=localWord false e f/localWord true e f := by
  let inc : upperˣ →* Ambient := upper.val.toMonoidHom.comp (Units.coeHom upper)
  change inc (∏ j : Index, (ratio j)^weight e f j)=_
  rw [map_prod]
  simp only [ratio,map_pow,map_div,localWord,←Finset.prod_div_distrib,←div_pow]
  rfl

private theorem denominator_ne (e f : J → F) : localWord true e f≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply pow_ne_zero
  exact (map_ne_zero upper.val).mpr (unitFactor true j).ne_zero

private theorem zero_digits (a : Index → ℤ) (zero : restrictValues (word a)=0) :
    ∀ i, (a i : F)=0 := by
  let e := leftDigits a
  let f := rightDigits a
  rw [word_class] at zero
  change (QuotientGroup.mk' (fifthPowers Ambient)) (Units.map upper.val.toMonoidHom (unitWord e f))=1 at zero
  obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff _).mp zero
  have eq : (y:Ambient)^5=localWord false e f/localWord true e f :=
    (congrArg Units.val hy).trans (unitWord_value e f)
  have ex := exponents_zero e f ((div_eq_iff (denominator_ne e f)).mp eq.symm)
  intro i
  cases i with
  | inl j => exact (ex j).1
  | inr j => exact (ex j).2

/-- The global unit span localizes injectively. In particular detection only
uses the concrete cyclotomic ratios occurring in the global obstruction. -/
theorem detect (v : GlobalValues) (mem : v∈unitSpace) (zero : restrictValues v=0) : v=0 := by
  obtain ⟨a,rfl⟩ := contains mem
  let e := leftDigits a
  let f := rightDigits a
  have digits := zero_digits a zero
  rw [word_class]
  have weights (i : Index) : weight e f i=0 := by
    cases i with
    | inl j => change (e j).val=0; rw [show e j=0 from digits (.inl j)]; rfl
    | inr j => change (f j).val=0; rw [show f j=0 from digits (.inr j)]; rfl
  change cls (unitWord e f)=0
  have one : unitWord e f=1 := by simp [unitWord,weights]
  rw [one]
  exact (QuotientGroup.mk' (fifthPowers upper)).map_one

theorem restriction_injective : Set.InjOn restrictValues unitSpace := by
  intro x hx y hy eq
  apply sub_eq_zero.mp
  apply detect _ (unitSpace.sub_mem hx hy)
  rw [map_sub,eq]
  exact sub_self (restrictValues y)

private theorem ratio_mem (j : Index) : cls (ratio j)∈unitSpace := by
  have freq : 1≤frequency j ∧ frequency j≤2 := by cases j <;> simp [frequency]
  have bounds : ∀ d i, 0<exponent d i ∧ exponent d i<97 := by decide +kernel
  let i := index j
  by_cases half : exponent false i≤48
  · apply AddSubgroup.subset_closure
    refine ⟨ratio j,exponent false i,frequency j,rfl,?_,(bounds false i).1,half,freq⟩
    change (1-z^(exponent false i)*xi^(frequency j))/(1-z^(exponent true i)*xi^(frequency j))=_
    rw [reverse_power]
  · have short : exponent true i≤48 := by
      change 97-(orbit i).val≤48
      change ¬(orbit i).val≤48 at half
      omega
    have invMem : cls (ratio j)⁻¹∈unitSpace := by
      apply AddSubgroup.subset_closure
      refine ⟨(ratio j)⁻¹,exponent true i,frequency j,rfl,?_,(bounds true i).1,short,freq⟩
      change upper.val ((ratio j)⁻¹:upperˣ)=_
      rw [Units.val_inv_eq_inv_val,map_inv₀]
      change ((1-z^(exponent false i)*xi^(frequency j))/(1-z^(exponent true i)*xi^(frequency j)))⁻¹=_
      rw [reverse_power,inv_inv,inv_div]
    have eq : cls (ratio j)⁻¹ = -cls (ratio j) := map_inv (QuotientGroup.mk' (fifthPowers upper)) _
    exact unitSpace.neg_mem_iff.mp (eq ▸ invMem)

private theorem word_mem (a : Index → ℤ) : word a∈unitSpace := by
  change (∑ j, a j • cls (ratio j))∈unitSpace
  exact unitSpace.sum_mem (fun j _ => unitSpace.zsmul_mem (ratio_mem j) (a j))

private def encode (x : Index → F) : unitSpace :=
  ⟨word (fun j => ((x j).val:ℤ)), word_mem _⟩

private theorem encode_injective : Function.Injective encode := by
  intro x y eq
  let a (j : Index) : ℤ := ((x j).val:ℤ)
  let b (j : Index) : ℤ := ((y j).val:ℤ)
  have same : word a=word b := congrArg Subtype.val eq
  have zero : restrictValues (word (a-b))=0 := by rw [map_sub,same,sub_self,map_zero]
  have digits := zero_digits (a-b) zero
  funext j
  have d := digits j
  simpa only [Pi.sub_apply,Int.cast_sub,a,b,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero] using d

private theorem encode_surjective : Function.Surjective encode := by
  rintro ⟨v,hv⟩
  obtain ⟨a,rfl⟩ := contains hv
  refine ⟨fun j => (a j:F),Subtype.ext ?_⟩
  change word _=word a
  rw [word_class,word_class]
  let red (j : Index) : ℤ := ((a j:F).val:ℤ)
  have same (j : Index) : (red j:F)=(a j:F) := by simp [red]
  have left : leftDigits red=leftDigits a := funext (fun j => same (.inl j))
  have right : rightDigits red=rightDigits a := funext (fun j => same (.inr j))
  exact congrArg cls (congrArg₂ unitWord left right)

/-- The entire global subgroup is parametrized uniquely by 96 exponents modulo five. -/
theorem coordinates : Nonempty ((Index → F) ≃ unitSpace) :=
  ⟨Equiv.ofBijective encode ⟨encode_injective,encode_surjective⟩⟩

theorem unitSpace_card : Nat.card unitSpace=5^96 := by
  obtain ⟨e⟩ := coordinates
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fun]
  simp [Index,J,F]

/-- The remaining global arithmetic input is membership of every divisor
character in the explicit negative unit span. -/
theorem obstruction (b : Branch) (unitImage : ∀ p, globalCharacter b p∈unitSpace)
    (m : ℕ) (q : CurveGroup b) (hq : (5^m:ℕ) • q∈Set.range (loc b))
    (fixed : conjugateValue (character b q)=character b q) : character b q=0 :=
  NinetySevenGlobalKernel.obstruction b unitImage detect m q hq fixed

end
end Proofs.Beal.NinetySevenUnitDetection
