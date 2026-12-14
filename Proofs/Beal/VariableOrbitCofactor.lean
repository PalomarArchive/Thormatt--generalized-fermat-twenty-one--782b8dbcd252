module

public import Proofs.Beal.SeventeenRegulatorCofactor
public import Mathlib.NumberTheory.NumberField.Units.Regulator
import all Proofs.Beal.SeventeenRegulatorCofactor
import Mathlib.Tactic

/-! # The regulator of a finite abelian family of translated units -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCofactor
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Finset Matrix
open SeventeenRegulatorCofactor (convolution characterSum character_product equal_cofactors)
open scoped Classical
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

theorem conductor_minor {n : ℕ} (f : H → ℂ) (zero : ∑ a, f a = 0)
    (e : Fin (n+1) ≃ H) :
    (Fintype.card H : ℂ) * ((convolution f).submatrix (fun i : Fin n => e i.succ) (fun i : Fin n => e i.succ)).det =
      ∏ χ ∈ univ.erase (0 : AddChar H ℂ), characterSum f χ := by
  let M := (convolution f).submatrix e e
  have h : M.adjugate 0 0 = (convolution f).adjugate 0 0 := by
    rw [show M.adjugate = (convolution f).adjugate.submatrix e e from
      Matrix.adjugate_submatrix_equiv_self e _]
    exact equal_cofactors f (e 0)
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at h
  simpa only [Fin.val_zero,Nat.zero_add,pow_zero,one_mul,Fin.succAbove_zero,M,Matrix.submatrix_submatrix,Function.comp_def] using
    ((congrArg (fun v : ℂ => (Fintype.card H : ℂ)*v) h).trans (character_product f zero))



variable {E : Type*} [Field E] [NumberField E]
local notation "U" => (𝓞 E)ˣ
local notation "n" => NumberField.Units.rank E
variable (placeEquiv : H ≃ InfinitePlace E) (unitAt : H → (𝓞 E)ˣ) (logAt : H → ℝ)
  (weighted_log : ∀ a b, (placeEquiv a).mult * Real.log (placeEquiv a (unitAt b : E)) = logAt (b-a))

include weighted_log in
omit [DecidableEq H] in
theorem sum_logAt : ∑ b : H, logAt b = 0 := by
  have sum := NumberField.Units.sum_mult_mul_log (unitAt 0)
  rw [←placeEquiv.sum_comp] at sum
  simp only [weighted_log,zero_sub] at sum
  exact (Equiv.sum_comp (Equiv.neg H) logAt).symm.trans sum


private def size (v : InfinitePlace E) : U →* ℝ where
  toFun u := v (u:E)
  map_one' := by rw [NumberField.Units.coe_one,map_one]
  map_mul' u w := by rw [NumberField.Units.coe_mul,map_mul]

omit [NumberField E] in
private theorem size_pos (v : InfinitePlace E) (u : U) : 0 < size v u :=
  InfinitePlace.pos_iff.mpr (NumberField.Units.coe_ne_zero _)

include weighted_log in
omit [DecidableEq H] in
/-- The product over all chosen representatives is a torsion unit. -/
theorem orbit_product_torsion : (∏ b : H, unitAt b) ∈ NumberField.Units.torsion E := by
  apply (NumberField.Units.mem_torsion E).mpr
  intro v
  obtain ⟨a,rfl⟩ := placeEquiv.surjective v
  let v := placeEquiv a
  have shifted : (∑ b, logAt (b-a)) = 0 := ((Equiv.subRight a).sum_comp logAt).trans
    (sum_logAt placeEquiv unitAt logAt weighted_log)
  have sums : (v.mult:ℝ)*(∑ b : H, Real.log (size v (unitAt b))) = 0 := by
    rw [Finset.mul_sum]
    convert shifted using 1
    apply Finset.sum_congr rfl
    intro b _
    change ((placeEquiv a).mult:ℝ) * Real.log ((placeEquiv a) (unitAt b : E)) = _
    exact weighted_log a b
  change size v (∏ b : H, unitAt b) = 1
  apply Real.eq_one_of_pos_of_log_eq_zero (size_pos ..)
  rw [map_prod,Real.log_prod (fun b _ => (size_pos v (unitAt b)).ne')]
  exact (mul_eq_zero.mp sums).resolve_left (Nat.cast_ne_zero.mpr InfinitePlace.mult_ne_zero)


def family (e : Fin (n+1) ≃ H) (i : Fin n) : U := unitAt (e i.succ)

def generated : Subgroup U :=
  Subgroup.closure (Set.range unitAt) ⊔ NumberField.Units.torsion E

include weighted_log in
omit [DecidableEq H] in
theorem family_generates (e : Fin (n+1) ≃ H) :
    Subgroup.closure (Set.range (family unitAt e)) ⊔ NumberField.Units.torsion E =
      generated unitAt := by
  let S := Subgroup.closure (Set.range (family unitAt e)) ⊔ NumberField.Units.torsion E
  have sel (i : Fin n) : unitAt (e i.succ) ∈ S :=
    (le_sup_left : _ ≤ S) (Subgroup.subset_closure ⟨i,rfl⟩)
  have first : unitAt (e 0) ∈ S := by
    have all := (le_sup_right : NumberField.Units.torsion E ≤ S)
      (orbit_product_torsion placeEquiv unitAt logAt weighted_log)
    rw [←Equiv.prod_comp e unitAt,Fin.prod_univ_succ] at all
    exact (S.mul_mem_cancel_right (S.prod_mem fun i _ => sel i)).mp all
  apply le_antisymm
  · apply sup_le _ le_sup_right
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact (le_sup_left : _ ≤ generated unitAt) (Subgroup.subset_closure ⟨e i.succ,rfl⟩)
  · apply sup_le _ le_sup_right
    rw [Subgroup.closure_le]
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective x
    exact Fin.cases first sel i

private def remainingPlaces (e : Fin (n+1) ≃ H) : Fin n ≃ {v : InfinitePlace E // v ≠ placeEquiv (e 0)} :=
  (finSuccAboveEquiv 0).trans ((e.trans placeEquiv).subtypeEquiv (fun _ => not_congr
    (e.trans placeEquiv).injective.eq_iff.symm))

private def logMatrix (e : Fin (n+1) ≃ H) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => logAt (e j.succ-e i.succ)

include weighted_log in
omit [Fintype H] [DecidableEq H] in
private theorem family_reg (e : Fin (n+1) ≃ H) :
    NumberField.Units.regOfFamily (family unitAt e) = |(logMatrix logAt e).det| := by
  let d := remainingPlaces placeEquiv e
  let label := d.symm
  rw [NumberField.Units.regOfFamily_eq_det (family unitAt e) (placeEquiv (e 0)) label]
  congr 1
  let M := Matrix.of fun i w : {v : InfinitePlace E // v ≠ placeEquiv (e 0)} =>
    (w.val.mult : ℝ) * Real.log (w.val (family unitAt e (label i) : E))
  have m : M.submatrix d d = (logMatrix logAt e).transpose := by
    ext i j
    change (d j).val.mult * Real.log ((d j).val (family unitAt e (label (d i)) : E)) = logAt (e i.succ-e j.succ)
    have index : label (d i) = i := d.symm_apply_apply i
    simp only [family,index]
    exact weighted_log _ _
  exact (Matrix.det_submatrix_equiv_self d M).symm.trans ((congrArg Matrix.det m).trans (Matrix.det_transpose _))

include weighted_log in
/-- The norm of the product of nontrivial character sums of the actual
logarithms equals the group order times the regulator and the actual orbit-unit index. -/
theorem orbit_regulator :
    ‖∏ χ ∈ univ.erase (0 : AddChar H ℂ), characterSum (fun b => (logAt b : ℂ)) χ‖ =
      (Fintype.card H : ℝ) * NumberField.Units.regulator E * (generated unitAt).index := by
  let e : Fin (n+1) ≃ H := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_congr placeEquiv]
    exact Nat.sub_add_cancel Fintype.card_pos)
  have zero : (∑ b : H, (logAt b:ℂ)) = 0 := by exact_mod_cast sum_logAt placeEquiv unitAt logAt weighted_log
  have eq := conductor_minor (fun b => (logAt b:ℂ)) zero e
  let B := logMatrix logAt e
  have mat : ((convolution (fun b => (logAt b:ℂ))).submatrix (fun i : Fin n => e i.succ)
      (fun j : Fin n => e j.succ)) = B.map Complex.ofRealHom := rfl
  have detmap : (B.map Complex.ofRealHom).det = Complex.ofRealHom B.det := (Complex.ofRealHom.map_det B).symm
  rw [mat,detmap] at eq
  rw [←eq,norm_mul]
  have hd : ‖Complex.ofRealHom B.det‖ = NumberField.Units.regOfFamily (family unitAt e) := by
    rw [family_reg placeEquiv unitAt logAt weighted_log]
    exact Complex.norm_real _
  rw [hd]
  have idx := NumberField.Units.regOfFamily_div_regulator (family unitAt e)
  rw [family_generates placeEquiv unitAt logAt weighted_log] at idx
  rw [(div_eq_iff (NumberField.Units.regulator_pos E).ne').mp idx]
  simp [mul_assoc,mul_comm]



#print axioms family_generates
#print axioms orbit_regulator

end
end Proofs.Beal.VariableOrbitCofactor
