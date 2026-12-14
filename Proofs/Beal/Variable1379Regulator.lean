module

public import Proofs.Beal.Variable1379Places
public import Proofs.Beal.Variable1379Correction
public import Proofs.Beal.SeventeenRegulatorCofactor
public import Mathlib.NumberTheory.NumberField.Units.Regulator
import all Proofs.Beal.SeventeenRegulatorCofactor
import Mathlib.Tactic

/-! # The regulator product over the twelve archimedean exponent classes

The product of the eleven corrected even logarithms gives the regulator
times 12 and the orbit index. The factor at conductor 7 contributes once
per forty-nine elements of the original character sum.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Regulator

open NumberField Finset Matrix
open SeventeenRegulatorCofactor (convolution characterSum character_product equal_cofactors)
open Variable1379Field Variable1379Orbit Variable1379Norm Variable1379Units Variable1379Places
open Variable1379Correction (correctedLog)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem real_exponents_card : Fintype.card H = 12 := ZMod.card 12

theorem conductor_cofactor (f : H → ℂ) (zero : ∑ a, f a = 0) :
    12 * (convolution f).adjugate 0 0 =
      ∏ χ ∈ univ.erase (0 : AddChar H ℂ), characterSum f χ := by
  simpa only [real_exponents_card,Nat.cast_ofNat] using character_product f zero

/-- Delete the first row and column in any ordering of the 12 real exponent
classes. The determinant of the resulting 11 by 11 matrix is the cofactor. -/
theorem conductor_minor (f : H → ℂ) (zero : ∑ a, f a = 0)
    (e : Fin 12 ≃ H) :
    12 * ((convolution f).submatrix (fun i : Fin 11 => e i.succ) (fun i : Fin 11 => e i.succ)).det =
      ∏ χ ∈ univ.erase (0 : AddChar H ℂ), characterSum f χ := by
  let M := (convolution f).submatrix e e
  have h : M.adjugate 0 0 = (convolution f).adjugate 0 0 := by
    rw [show M.adjugate = (convolution f).adjugate.submatrix e e from
      Matrix.adjugate_submatrix_equiv_self e _]
    exact equal_cofactors f (e 0)
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at h
  simpa only [Fin.val_zero,Nat.zero_add,pow_zero,one_mul,Fin.succAbove_zero,M,Matrix.submatrix_submatrix,Function.comp_def] using
    ((congrArg (fun v : ℂ => 12*v) h).trans (conductor_cofactor f zero))


theorem sum_logAt : ∑ b : H, logAt b = 0 := by
  have sum := NumberField.Units.sum_mult_mul_log (unitAt 0)
  rw [←placeEquiv.sum_comp] at sum
  simp only [weighted_log,zero_sub] at sum
  exact (Equiv.sum_comp (Equiv.neg H) logAt).symm.trans sum


private def size (v : InfinitePlace K) : U →* ℝ where
  toFun u := v (u:K)
  map_one' := by rw [NumberField.Units.coe_one,map_one]
  map_mul' u w := by rw [NumberField.Units.coe_mul,map_mul]

private theorem size_pos (v : InfinitePlace K) (u : U) : 0 < size v u :=
  InfinitePlace.pos_iff.mpr (NumberField.Units.coe_ne_zero _)

private theorem same_class {g h : G} (c : exponent_class g = exponent_class h) :
    factor g / factor h ∈ NumberField.Units.torsion K := by
  apply (NumberField.Units.mem_torsion K).mpr
  intro v
  obtain ⟨a,rfl⟩ := placeEquiv.surjective v
  let v := placeEquiv a
  have eq : size v (factor g) = size v (factor h) := by
    change ‖embedding (place (-a)) (factor g : K)‖ =
      ‖embedding (place (-a)) (factor h : K)‖
    rw [emb_unit,emb_unit]
    apply norm_invariant
    rw [class_mul,class_mul,c]
  change size v (factor g / factor h) = 1
  apply mul_right_cancel₀ (size_pos v (factor h)).ne'
  rw [←map_mul,div_mul_cancel,one_mul,eq]

/-- The product over all 12 chosen representatives is a torsion unit. -/
theorem orbit_product_torsion : (∏ b : H, unitAt b) ∈ NumberField.Units.torsion K := by
  apply (NumberField.Units.mem_torsion K).mpr
  intro v
  obtain ⟨a,rfl⟩ := placeEquiv.surjective v
  let v := placeEquiv a
  have shifted : (∑ b, logAt (b-a)) = 0 := ((Equiv.subRight a).sum_comp logAt).trans sum_logAt
  have sums : 2*(∑ b : H, Real.log (size v (unitAt b))) = 0 := by
    rw [Finset.mul_sum]
    convert shifted using 1
    apply Finset.sum_congr rfl
    intro b _
    change 2 * Real.log ((placeEquiv a) (unitAt b : K)) = _
    simpa only [place_mult,Nat.cast_ofNat] using weighted_log a b
  change size v (∏ b : H, unitAt b) = 1
  apply Real.eq_one_of_pos_of_log_eq_zero (size_pos ..)
  rw [map_prod,Real.log_prod (fun b _ => (size_pos v (unitAt b)).ne')]
  linarith

def family (e : Fin 12 ≃ H) (i : Fin (NumberField.Units.rank K)) : U :=
  unitAt (e (Fin.cast unit_rank i).succ)

private def generated (e : Fin 12 ≃ H) :=
  Subgroup.closure (Set.range (family e)) ⊔ NumberField.Units.torsion K

/-- Any one representative may be omitted without changing the group modulo torsion. -/
theorem family_generates (e : Fin 12 ≃ H) :
    Subgroup.closure (Set.range (family e)) ⊔ NumberField.Units.torsion K = orbitUnits := by
  have sel (i : Fin 11) : unitAt (e i.succ) ∈ generated e := by
    apply (le_sup_left : _ ≤ generated e)
    apply Subgroup.subset_closure
    exact ⟨Fin.cast unit_rank.symm i,by simp [family]⟩
  have first : unitAt (e 0) ∈ generated e := by
    have all := (le_sup_right : NumberField.Units.torsion K ≤ generated e) orbit_product_torsion
    rw [←Equiv.prod_comp e unitAt,Fin.prod_univ_succ] at all
    exact ((generated e).mul_mem_cancel_right ((generated e).prod_mem fun i _ => sel i)).mp all
  have every (x : H) : unitAt x ∈ generated e := by
    obtain ⟨i,rfl⟩ := e.surjective x
    exact Fin.cases first sel i
  apply le_antisymm
  · refine sup_le ?_ (le_sup_right : NumberField.Units.torsion K ≤ orbitUnits)
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact factor_mem _
  · refine sup_le ?_ (le_sup_right : NumberField.Units.torsion K ≤ generated e)
    rw [Subgroup.closure_le]
    rintro _ ⟨g,rfl⟩
    let x := exponent_class g
    have rat : factor g / unitAt x ∈ NumberField.Units.torsion K :=
      same_class (rep_class x).symm
    have joined := (generated e).mul_mem ((le_sup_right : NumberField.Units.torsion K ≤ generated e) rat) (every x)
    rwa [div_mul_cancel] at joined

private def remainingPlaces (e : Fin 12 ≃ H) : Fin 11 ≃ {v : InfinitePlace K // v ≠ placeEquiv (e 0)} :=
  (finSuccAboveEquiv 0).trans ((e.trans placeEquiv).subtypeEquiv (fun _ => not_congr
    (e.trans placeEquiv).injective.eq_iff.symm))

private theorem remaining_apply (e : Fin 12 ≃ H) (i : Fin 11) :
    ((remainingPlaces e i).val) = placeEquiv (e i.succ) := rfl

private def logMatrix (e : Fin 12 ≃ H) : Matrix (Fin 11) (Fin 11) ℝ :=
  Matrix.of fun i j => logAt (e j.succ-e i.succ)

private theorem family_reg (e : Fin 12 ≃ H) :
    NumberField.Units.regOfFamily (family e) = |(logMatrix e).det| := by
  let d := remainingPlaces e
  let label := d.symm.trans (finCongr unit_rank.symm)
  rw [NumberField.Units.regOfFamily_eq_det (family e) (placeEquiv (e 0)) label]
  congr 1
  let M := Matrix.of fun i w : {v : InfinitePlace K // v ≠ placeEquiv (e 0)} =>
    (w.val.mult : ℝ) * Real.log (w.val (family e (label i) : K))
  have m : M.submatrix d d = (logMatrix e).transpose := by
    ext i j
    change (d j).val.mult * Real.log ((d j).val (family e (label (d i)) : K)) = logAt (e i.succ-e j.succ)
    have index : Fin.cast unit_rank (label (d i)) = i := by simp [label,finCongr]
    rw [family,index,remaining_apply]
    exact weighted_log _ _
  exact (Matrix.det_submatrix_equiv_self d M).symm.trans ((congrArg Matrix.det m).trans (Matrix.det_transpose _))

/-- The norm of the product of nontrivial character sums of the actual
logarithms equals 12 times the regulator and the actual orbit-unit index. -/
theorem orbit_regulator :
    ‖∏ χ ∈ univ.erase (0 : AddChar H ℂ), characterSum (fun b => (logAt b : ℂ)) χ‖ =
      12 * NumberField.Units.regulator K * orbitUnits.index := by
  let e : Fin 12 ≃ H := Fintype.equivOfCardEq (by rw [Fintype.card_fin,real_exponents_card])
  have zero : (∑ b : H, (logAt b:ℂ)) = 0 := by exact_mod_cast sum_logAt
  have eq := conductor_minor (fun b => (logAt b:ℂ)) zero e
  let B := logMatrix e
  have mat : ((convolution (fun b => (logAt b:ℂ))).submatrix (fun i : Fin 11 => e i.succ)
      (fun j : Fin 11 => e j.succ)) = B.map Complex.ofRealHom := rfl
  have detmap : (B.map Complex.ofRealHom).det = Complex.ofRealHom B.det := (Complex.ofRealHom.map_det B).symm
  rw [mat,detmap] at eq
  rw [←eq,norm_mul]
  have hd : ‖Complex.ofRealHom B.det‖ = NumberField.Units.regOfFamily (family e) := by
    rw [family_reg]
    exact Complex.norm_real _
  rw [hd]
  have idx := NumberField.Units.regOfFamily_div_regulator (family e)
  rw [family_generates] at idx
  rw [(div_eq_iff (NumberField.Units.regulator_pos K).ne').mp idx]
  norm_num
  ring


open DirichletCharacter ZMod Complex

def char (φ : AddChar H ℂ) : DirichletCharacter ℂ 1379 :=
  MulChar.ofUnitHom (MonoidHom.toHomUnits
    { toFun := fun g : G => φ (exponent_class g)
      map_one' := by rw [class_one,φ.map_zero_eq_one]
      map_mul' := fun g h => by rw [class_mul,φ.map_add_eq_mul] })

theorem char_unit (φ : AddChar H ℂ) (g : G) :
    char φ (g : ZMod 1379) = φ (exponent_class g) := MulChar.ofUnitHom_coe _ _

def fullCharacter (φ : AddChar H ℂ) : Character :=
  ⟨char φ, by
    change char φ (step:ZMod 1379) = 1
    rw [char_unit,class_step,φ.map_zero_eq_one]⟩

theorem full_on_unit (φ : AddChar H ℂ) (g : G) :
    (fullCharacter φ).1 (g : ZMod 1379) = φ (exponent_class g) := char_unit _ _

theorem full_even (φ : AddChar H ℂ) : (fullCharacter φ).1.Even := by
  change (fullCharacter φ).1 ((-1:G) : ZMod 1379) = 1
  rw [full_on_unit,class_sign,φ.map_zero_eq_one]

private theorem full_zero : (fullCharacter 0).1 = 1 := by
  apply MulChar.ext
  intro g
  rw [full_on_unit]
  simp

theorem full_injective : Function.Injective fullCharacter := by
  intro φ ψ eq
  ext x
  have h := congrArg (fun χ : Character => χ.1 (place x : ZMod 1379)) eq
  simpa only [full_on_unit,rep_class] using h

theorem full_surjective_even {χ : Character} (he : χ.1.Even) :
    ∃ φ, fullCharacter φ = χ := by
  let φ : AddChar H ℂ :=
    { toFun := fun x => χ.1 (place x : ZMod 1379)
      map_zero_eq_one' := by
        rw [show place 0 = 1 by decide,Units.val_one,map_one]
      map_add_eq_mul' := fun x y => by rw [place_add,Units.val_mul,map_mul] }
  refine ⟨φ, Subtype.ext (MulChar.ext (fun g => ?_))⟩
  rw [full_on_unit]
  change χ.1 (place (exponent_class g) : ZMod 1379) = _
  obtain ⟨i,b,hg⟩ := represent g
  conv_rhs => rw [hg]
  have hs : χ.1 step.val = 1 := χ.2
  have hn : χ.1 ((-1:G):ZMod 1379) = 1 := he
  rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
    map_mul,map_mul,map_pow,map_pow,hs,hn,one_pow,one_pow,mul_one,mul_one]

private theorem phase_std (a : ZMod 1379) : stdAddChar a = phase a := by
  calc
    stdAddChar a = stdAddChar ((a.val:ℕ) : ZMod 1379) := congrArg _ (natCast_zmod_val a).symm
    _ = exp (2 * Real.pi * I * (a.val:ℂ) / 1379) := by
      simpa only [Int.cast_natCast,Nat.cast_ofNat] using (stdAddChar_coe (N:=1379) (a.val:ℤ))
    _ = phase a := by rw [phase,root,← exp_nat_mul]; congr 1; ring

private def A (g : G) := 1 - phase g
private def B (g : G) := 1 + (phase g)^7
private def C (g : G) := 1 + (phase g)^197

private def term (g : G) : ℂ :=
  (Real.log ‖A g‖ : ℂ) + Real.log ‖B g‖ + (Real.log ‖C g‖ : ℂ)/49

private theorem units_sum (χ : Character) :
    correctedLog χ = ∑ g : G, χ.1 g * term g := by
  rw [correctedLog]
  simp_rw [phase_std]
  symm
  apply Fintype.sum_of_injective (fun g : G => (g : ZMod 1379)) Units.val_injective
  · intro a outside
    have non : ¬ IsUnit a := fun h => outside ⟨h.unit,h.unit_spec⟩
    rw [χ.1.map_nonunit non,zero_mul]
  · intro g
    rfl

private theorem term_neg (g : G) : term (g*(-1)) = term g := by
  have hh : phase ((g*(-1):G):ZMod 1379) = (starRingEnd ℂ) (phase g) := by
    change phase ((g:ZMod 1379)*(-1)) = _
    rw [mul_neg_one,phase_conjugate]
  have a : A (g*(-1)) = (starRingEnd ℂ) (A g) := by rw [A,A,hh,map_sub,map_one]
  have b : B (g*(-1)) = (starRingEnd ℂ) (B g) := by rw [B,B,hh,map_add,map_one,map_pow]
  have c : C (g*(-1)) = (starRingEnd ℂ) (C g) := by rw [C,C,hh,map_add,map_one,map_pow]
  rw [term,term,a,b,c,Complex.norm_conj,Complex.norm_conj,Complex.norm_conj]

private theorem phase_prim (g : G) : IsPrimitiveRoot (phase g) 1379 :=
  root_primitive.pow_of_coprime _ (ZMod.val_coe_unit_coprime g)

private theorem a_ne (g : G) : A g ≠ 0 :=
  sub_ne_zero.mpr ((phase_prim g).ne_one (by decide)).symm

private theorem plus_ne (g : G) (m : ℕ) : 1+(phase g)^m ≠ 0 := by
  intro h
  have eq : (phase g)^m = -1 := by linear_combination h
  have hp : ((phase g)^m)^1379 = 1 := by
    rw [←pow_mul, Nat.mul_comm, pow_mul, (phase_prim g).pow_eq_one, one_pow]
  rw [eq, (by decide : Odd 1379).neg_pow, one_pow] at hp
  norm_num at hp

private theorem c_step (g : G) (i : Fin 49) : C (g * step^i.val) = C g := by
  have he : (((step^i.val).val.val)*197) % 1379 = 197 :=
    (by decide +kernel : ∀ i : Fin 49, ((step^i.val).val.val*197) % 1379 = 197) i
  have mul : phase (g * step^i.val : G) = (phase g)^(step^i.val).val.val := by
    rw [phase, Units.val_mul, ZMod.val_mul, ←pow_eq_pow_mod _ root_primitive.pow_eq_one,
      pow_mul]; rfl
  rw [C,C,mul,←pow_mul,pow_eq_pow_mod _ (phase_prim g).pow_eq_one,he]

private theorem partial_sum (g : G) :
    ∑ i : Fin 49, term (g * step^i.val) = (Real.log ‖value root g‖ : ℂ) := by
  let row (i : Fin 49) := A (g*step^i.val)*B (g*step^i.val)
  have nz (i : Fin 49) : row i ≠ 0 := mul_ne_zero (a_ne _) (plus_ne _ 7)
  have prod : value root g = (∏ i : Fin 49, row i) * C g := rfl
  have expn (i : Fin 49) : term (g*step^i.val) =
      (Real.log ‖row i‖ : ℂ) + (Real.log ‖C g‖ : ℂ) / 49 := by
    rw [term, c_step, show row i = _ from rfl, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (a_ne _)) (norm_ne_zero_iff.mpr (show B (g*step^i.val) ≠ 0 from plus_ne _ 7)),
      ofReal_add]
  simp_rw [expn]
  rw [sum_add_distrib, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,
    prod,norm_mul,norm_prod,
    Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun i _ => norm_ne_zero_iff.mpr (nz i)))
      (norm_ne_zero_iff.mpr (show C g ≠ 0 from plus_ne _ 197)),
    Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (nz i)), ofReal_add, ofReal_sum]
  norm_num
  ring

private theorem trace_term (i : H) :
    ∑ y : ZMod 49 × ZMod 2, term (labelEquiv (i,y)) = (logAt i : ℂ) := by
  rw [Fintype.sum_prod_type]
  have pair (j : ZMod 49) :
      ∑ b : ZMod 2, term (labelEquiv (i,j,b)) = 2 * term (place i * step^j.val) := by
    change ∑ b : Fin 2, term (place i * step^j.val * (-1:G)^b.val) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,term_neg,two_mul]
  simp_rw [pair]
  rw [←Finset.mul_sum,logAt,ofReal_mul,ofReal_ofNat]
  exact congrArg (fun z : ℂ => 2*z) (partial_sum (place i))

theorem full_log (φ : AddChar H ℂ) :
    correctedLog (fullCharacter φ) = characterSum (fun x => (logAt x : ℂ)) φ := by
  rw [units_sum, ←labelEquiv.sum_comp]
  simp_rw [full_on_unit, exponent_class, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [←Finset.mul_sum, trace_term]
  exact mul_comm _ _

theorem even_product :
    (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      12 * NumberField.Units.regulator K * orbitUnits.index := by
  rw [evenChars, ← orbit_regulator,norm_prod]
  symm
  apply prod_bij (fun φ _ => fullCharacter φ)
  · intro φ h
    exact mem_filter.mpr ⟨mem_univ _,fun eq => (mem_erase.mp h).1
      (full_injective (Subtype.ext (eq.trans full_zero.symm))), full_even φ⟩
  · intro _ _ _ _ eq
    exact full_injective eq
  · intro χ h
    obtain ⟨_,hn,he⟩ := mem_filter.mp h
    obtain ⟨φ,rfl⟩ := full_surjective_even he
    exact ⟨φ,mem_erase.mpr ⟨fun eq => hn (eq ▸ full_zero),mem_univ _⟩,rfl⟩
  · intro φ _
    rw [full_log]

#print axioms family_generates
#print axioms orbit_regulator
#print axioms even_product

end
end Proofs.Beal.Variable1379Regulator
