module

public import Proofs.Beal.VariableR1379OrbitUnits
public import Proofs.Beal.VariableR1379Correction
public import Proofs.Beal.SeventeenRegulatorCofactor
public import Mathlib.NumberTheory.NumberField.Units.Regulator
import all Proofs.Beal.SeventeenRegulatorCofactor
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! # The full logarithmic regulator product at conductor 1379 -/

@[expose] public section
namespace Proofs.Beal.VariableR1379Regulator

open NumberField Finset Matrix
open SeventeenRegulatorCofactor (convolution characterSum character_product equal_cofactors)
open VariableR1379Zeta (E Character)
open VariableR1379OrbitUnits (O U factor factor_val gen unit_rank generator generator_primitive orbitUnits)
open VariableR1379Parity (evenChars)
open VariableR1379Correction (correctedLog)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option exponentiation.threshold 2000

abbrev RealExponents := Additive ((ZMod 1379)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 1379)ˣ))

local instance realAddCommGroup : AddCommGroup RealExponents := Additive.addCommGroup
local instance realFintype : Fintype RealExponents := Fintype.ofFinite _

theorem real_exponents_card : Fintype.card RealExponents = 588 := by
  let S := Subgroup.zpowers (-1 : (ZMod 1379)ˣ)
  have sc : Nat.card S = 2 := (Nat.card_zpowers _).trans
    (orderOf_eq_prime (by decide) (by decide))
  have gc : Nat.card (ZMod 1379)ˣ = 1176 := by rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]; decide
  have mul := S.card_mul_index
  rw [sc,gc,Subgroup.index_eq_card] at mul
  have size : Nat.card ((ZMod 1379)ˣ ⧸ S) = 588 := by omega
  rw [←Nat.card_eq_fintype_card]
  exact size

/-- The group indexing the complex places at conductor 1379 gives the factor 588. -/
theorem conductor_cofactor (f : RealExponents → ℂ) (zero : ∑ a, f a = 0) :
    588 * (convolution f).adjugate 0 0 =
      ∏ χ ∈ univ.erase (0 : AddChar RealExponents ℂ), characterSum f χ := by
  simpa only [real_exponents_card,Nat.cast_ofNat] using character_product f zero

/-- Delete the first row and column in any ordering of the 588 real exponent
classes. The determinant of the resulting 587 by 587 matrix is the cofactor. -/
theorem conductor_minor (f : RealExponents → ℂ) (zero : ∑ a, f a = 0)
    (e : Fin 588 ≃ RealExponents) :
    588 * ((convolution f).submatrix (fun i : Fin 587 => e i.succ) (fun i : Fin 587 => e i.succ)).det =
      ∏ χ ∈ univ.erase (0 : AddChar RealExponents ℂ), characterSum f χ := by
  let M := (convolution f).submatrix e e
  have h : M.adjugate 0 0 = (convolution f).adjugate 0 0 := by
    rw [show M.adjugate = (convolution f).adjugate.submatrix e e from
      Matrix.adjugate_submatrix_equiv_self e _]
    exact equal_cofactors f (e 0)
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at h
  simpa only [Fin.val_zero,Nat.zero_add,pow_zero,one_mul,Fin.succAbove_zero,M,Matrix.submatrix_submatrix,Function.comp_def] using
    ((congrArg (fun v : ℂ => 588*v) h).trans (conductor_cofactor f zero))


abbrev G := (ZMod 1379)ˣ
abbrev H := RealExponents
abbrev S := Subgroup.zpowers (-1 : G)
local instance : AddCommGroup H := Additive.addCommGroup
local instance : Fintype H := Fintype.ofFinite _

def root : ℂ := Complex.exp (2 * Real.pi * Complex.I / 1379)
theorem root_primitive : IsPrimitiveRoot root 1379 := Complex.isPrimitiveRoot_exp 1379 (by decide)

def phase (a : ZMod 1379) : ℂ := root^a.val

private theorem root_mod (n : ℕ) : root^(n%1379) = root^n := by
  simpa only [← root_primitive.eq_orderOf] using pow_mod_orderOf root n

private theorem phase_add (a b : ZMod 1379) : phase (a+b) = phase a * phase b := by
  rw [phase,ZMod.val_add,root_mod,pow_add]
  rfl

theorem phase_mul (a b : ZMod 1379) : phase (a*b) = phase a ^ b.val := by
  rw [phase,ZMod.val_mul,root_mod,pow_mul]
  rfl

theorem phase_conjugate (a : ZMod 1379) : phase (-a) = (starRingEnd ℂ) (phase a) := by
  have inv : phase (-a) = (phase a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←phase_add,neg_add_cancel]
    simp [phase]
  rw [inv,Complex.inv_eq_conj]
  simp [phase,norm_pow,Complex.norm_eq_one_of_pow_eq_one root_primitive.pow_eq_one (by decide)]

def exponent_class (g : G) : H := Additive.ofMul (QuotientGroup.mk' S g)

def representative (x : H) : G := (QuotientGroup.mk'_surjective S x.toMul).choose

theorem rep_class (x : H) : exponent_class (representative x) = x :=
  congrArg Additive.ofMul (QuotientGroup.mk'_surjective S x.toMul).choose_spec

theorem class_mul (g h : G) : exponent_class (g*h) = exponent_class g + exponent_class h :=
  congrArg Additive.ofMul (map_mul (QuotientGroup.mk' S) g h)

theorem class_eq (g h : G) :
    exponent_class g = exponent_class h ↔ g=h ∨ g=(-1)*h := by
  change (g : G ⧸ S) = h ↔ _
  rw [QuotientGroup.eq_iff_div_mem,mem_zpowers_iff_mem_range_orderOf]
  have two : orderOf (-1:G) = 2 := orderOf_eq_prime (by decide) (by decide)
  rw [two]
  simp only [Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨n,hn,he⟩
    interval_cases n <;> simp_all [eq_comm,div_eq_iff_eq_mul]
  · rintro (rfl | rfl)
    · exact ⟨0,by decide,by simp⟩
    · exact ⟨1,by decide,by rw [pow_one,eq_comm,div_eq_iff_eq_mul]⟩

def embedding (g : G) : E →ₐ[ℚ] ℂ :=
  (generator_primitive.embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat (by decide))).symm
    ⟨phase g,(mem_primitiveRoots (by decide : 0<1379)).mpr
      (root_primitive.pow_of_coprime _ (ZMod.val_coe_unit_coprime _))⟩

theorem emb_root (g : G) : embedding g generator = phase g := by
  let e := generator_primitive.embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat (by decide))
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- The exponent class is taken with a minus sign to put the logarithmic
matrix in the difference convention f(b−a). -/
def place (x : H) : InfinitePlace E := InfinitePlace.mk (embedding (representative (-x))).toRingHom

private theorem phase_inj : Function.Injective phase := by
  intro a b h
  apply ZMod.val_injective
  exact root_primitive.pow_inj a.val_lt b.val_lt h

theorem place_injective : Function.Injective place := by
  intro a b h
  have rel := InfinitePlace.mk_eq_iff.mp h
  have eq : exponent_class (representative (-a)) = exponent_class (representative (-b)) := by
    apply (class_eq _ _).mpr
    rcases rel with same | conj
    · left
      apply Units.ext
      apply phase_inj
      simpa only [RingHom.congr_fun,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,emb_root] using
        RingHom.congr_fun same generator
    · right
      have hh := RingHom.congr_fun conj generator
      change (starRingEnd ℂ) (embedding (representative (-a)) generator) = embedding (representative (-b)) generator at hh
      rw [emb_root,emb_root,←phase_conjugate] at hh
      have ee := phase_inj hh
      apply Units.ext
      change _ = (-1:ZMod 1379) * _
      rw [neg_one_mul,←ee,neg_neg]
  rw [rep_class,rep_class] at eq
  exact neg_injective eq

/-- All 588 archimedean places, labelled by exponents modulo sign. -/
def placeEquiv : H ≃ InfinitePlace E := Equiv.ofBijective place
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨place_injective,by
    rw [real_exponents_card,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2<1379),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 1379 E]
    decide⟩)

def orbitUnit (g : G) : U := factor (g:ZMod 1379) (ZMod.val_coe_unit_coprime g)
def unitAt (b : H) : U := orbitUnit (representative b)

/-- Under an embedding the correction uses the same exponent in both factors. -/
def correctedPhase (a : ZMod 1379) : ℂ :=
  (1-phase a) * (1+(phase a)^7) * (1+(phase a)^197+(phase a)^394)

private theorem emb_unit (a b : G) :
    embedding a ((orbitUnit b : U) : E) = correctedPhase ((a*b:G) : ZMod 1379) := by
  change embedding a (algebraMap O E (orbitUnit b : O)) = _
  simp only [orbitUnit, factor_val, map_mul, map_sub, map_one, map_add, map_pow]
  change (1 - (embedding a generator)^(b:ZMod 1379).val) *
    (1 + ((embedding a generator)^(b:ZMod 1379).val)^7) *
    (1 + ((embedding a generator)^(b:ZMod 1379).val)^197 +
      ((embedding a generator)^(b:ZMod 1379).val)^394) = _
  rw [emb_root, correctedPhase, Units.val_mul, phase_mul]

def logAt (x : H) : ℝ := 2 * Real.log ‖correctedPhase (representative x)‖

theorem norm_invariant {a b : G} (eq : exponent_class a = exponent_class b) :
    ‖correctedPhase (a : ZMod 1379)‖ = ‖correctedPhase (b : ZMod 1379)‖ := by
  rcases (class_eq a b).mp eq with rfl | rfl
  · rfl
  · have h (x : ZMod 1379) : correctedPhase (-x) = (starRingEnd ℂ) (correctedPhase x) := by
      simp only [correctedPhase, phase_conjugate, map_mul, map_sub, map_add, map_pow, map_one]
    change ‖correctedPhase ((-1:ZMod 1379)*(b:ZMod 1379))‖ = _
    rw [neg_one_mul, h]
    exact Complex.norm_conj _

theorem place_mult (v : InfinitePlace E) : v.mult = 2 :=
  (IsCyclotomicExtension.Rat.isTotallyComplex E (by decide : 2<1379)).isComplex v |>.mult_eq_two

/-- The genuine weighted logarithm of the unit at the indicated infinite place. -/
theorem weighted_log (a b : H) :
    (placeEquiv a).mult * Real.log (placeEquiv a (unitAt b : E)) = logAt (b-a) := by
  rw [place_mult]
  change (2:ℝ) * Real.log ‖embedding (representative (-a)) (orbitUnit (representative b) : E)‖ = _
  rw [emb_unit,logAt]
  congr 2
  apply norm_invariant
  rw [class_mul,rep_class,rep_class,rep_class]
  abel

theorem sum_logAt : ∑ b : H, logAt b = 0 := by
  have sum := NumberField.Units.sum_mult_mul_log (unitAt 0)
  rw [←placeEquiv.sum_comp] at sum
  simp only [weighted_log,zero_sub] at sum
  exact (Equiv.sum_comp (Equiv.neg H) logAt).symm.trans sum


private def size (v : InfinitePlace E) : U →* ℝ where
  toFun u := v (u:E)
  map_one' := by rw [NumberField.Units.coe_one,map_one]
  map_mul' u w := by rw [NumberField.Units.coe_mul,map_mul]

private theorem size_pos (v : InfinitePlace E) (u : U) : 0 < size v u :=
  InfinitePlace.pos_iff.mpr (NumberField.Units.coe_ne_zero _)

private theorem same_class {g h : G} (c : exponent_class g = exponent_class h) :
    orbitUnit g / orbitUnit h ∈ NumberField.Units.torsion E := by
  apply (NumberField.Units.mem_torsion E).mpr
  intro v
  obtain ⟨a,rfl⟩ := placeEquiv.surjective v
  let v := placeEquiv a
  have eq : size v (orbitUnit g) = size v (orbitUnit h) := by
    change ‖embedding (representative (-a)) (orbitUnit g : E)‖ =
      ‖embedding (representative (-a)) (orbitUnit h : E)‖
    rw [emb_unit,emb_unit]
    apply norm_invariant
    rw [class_mul,class_mul,c]
  change size v (orbitUnit g / orbitUnit h) = 1
  apply mul_right_cancel₀ (size_pos v (orbitUnit h)).ne'
  rw [←map_mul,div_mul_cancel,one_mul,eq]

/-- The product over all 588 chosen representatives is a torsion unit. -/
theorem orbit_product_torsion : (∏ b : H, unitAt b) ∈ NumberField.Units.torsion E := by
  apply (NumberField.Units.mem_torsion E).mpr
  intro v
  obtain ⟨a,rfl⟩ := placeEquiv.surjective v
  let v := placeEquiv a
  have shifted : (∑ b, logAt (b-a)) = 0 := ((Equiv.subRight a).sum_comp logAt).trans sum_logAt
  have sums : 2*(∑ b : H, Real.log (size v (unitAt b))) = 0 := by
    rw [Finset.mul_sum]
    convert shifted using 1
    apply Finset.sum_congr rfl
    intro b _
    change 2 * Real.log ((placeEquiv a) (unitAt b : E)) = _
    simpa only [place_mult,Nat.cast_ofNat] using weighted_log a b
  change size v (∏ b : H, unitAt b) = 1
  apply Real.eq_one_of_pos_of_log_eq_zero (size_pos ..)
  rw [map_prod,Real.log_prod (fun b _ => (size_pos v (unitAt b)).ne')]
  linarith

def family (e : Fin 588 ≃ H) (i : Fin (NumberField.Units.rank E)) : U :=
  unitAt (e (Fin.cast unit_rank i).succ)

private def generated (e : Fin 588 ≃ H) :=
  Subgroup.closure (Set.range (family e)) ⊔ NumberField.Units.torsion E

/-- Any one representative may be omitted without changing the group modulo torsion. -/
theorem family_generates (e : Fin 588 ≃ H) :
    Subgroup.closure (Set.range (family e)) ⊔ NumberField.Units.torsion E = orbitUnits := by
  have sel (i : Fin 587) : unitAt (e i.succ) ∈ generated e := by
    apply (le_sup_left : _ ≤ generated e)
    apply Subgroup.subset_closure
    exact ⟨Fin.cast unit_rank.symm i,by simp [family]⟩
  have first : unitAt (e 0) ∈ generated e := by
    have all := (le_sup_right : NumberField.Units.torsion E ≤ generated e) orbit_product_torsion
    rw [←Equiv.prod_comp e unitAt,Fin.prod_univ_succ] at all
    exact ((generated e).mul_mem_cancel_right ((generated e).prod_mem fun i _ => sel i)).mp all
  have every (x : H) : unitAt x ∈ generated e := by
    obtain ⟨i,rfl⟩ := e.surjective x
    exact Fin.cases first sel i
  apply le_antisymm
  · refine sup_le ?_ (le_sup_right : NumberField.Units.torsion E ≤ orbitUnits)
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    let g := representative (e (Fin.cast unit_rank i).succ)
    exact (le_sup_left : _ ≤ orbitUnits) (Subgroup.subset_closure
      ⟨⟨(g:ZMod 1379),ZMod.val_coe_unit_coprime g⟩,rfl⟩)
  · refine sup_le ?_ (le_sup_right : NumberField.Units.torsion E ≤ generated e)
    rw [Subgroup.closure_le]
    rintro _ ⟨⟨k,hk⟩,rfl⟩
    let g := ZMod.unitOfCoprime k.val hk
    have actual : factor k hk = orbitUnit g := by
      unfold orbitUnit
      congr 1
      exact (ZMod.natCast_zmod_val k).symm
    change factor k hk ∈ generated e
    rw [actual]
    let x := exponent_class g
    have rat : orbitUnit g / unitAt x ∈ NumberField.Units.torsion E :=
      same_class (rep_class x).symm
    have joined := (generated e).mul_mem ((le_sup_right : NumberField.Units.torsion E ≤ generated e) rat) (every x)
    rwa [div_mul_cancel] at joined

private def remainingPlaces (e : Fin 588 ≃ H) : Fin 587 ≃ {v : InfinitePlace E // v ≠ placeEquiv (e 0)} :=
  (finSuccAboveEquiv 0).trans ((e.trans placeEquiv).subtypeEquiv (fun _ => not_congr
    (e.trans placeEquiv).injective.eq_iff.symm))

private theorem remaining_apply (e : Fin 588 ≃ H) (i : Fin 587) :
    ((remainingPlaces e i).val) = placeEquiv (e i.succ) := rfl

private def logMatrix (e : Fin 588 ≃ H) : Matrix (Fin 587) (Fin 587) ℝ :=
  Matrix.of fun i j => logAt (e j.succ-e i.succ)

private theorem family_reg (e : Fin 588 ≃ H) :
    NumberField.Units.regOfFamily (family e) = |(logMatrix e).det| := by
  let d := remainingPlaces e
  let label := d.symm.trans (finCongr unit_rank.symm)
  rw [NumberField.Units.regOfFamily_eq_det (family e) (placeEquiv (e 0)) label]
  congr 1
  let M := Matrix.of fun i w : {v : InfinitePlace E // v ≠ placeEquiv (e 0)} =>
    (w.val.mult : ℝ) * Real.log (w.val (family e (label i) : E))
  have m : M.submatrix d d = (logMatrix e).transpose := by
    ext i j
    change (d j).val.mult * Real.log ((d j).val (family e (label (d i)) : E)) = logAt (e i.succ-e j.succ)
    have index : Fin.cast unit_rank (label (d i)) = i := by simp [label,finCongr]
    rw [family,index,remaining_apply]
    exact weighted_log _ _
  exact (Matrix.det_submatrix_equiv_self d M).symm.trans ((congrArg Matrix.det m).trans (Matrix.det_transpose _))

/-- The norm of the product of nontrivial character sums of the actual
logarithms equals 588 times the regulator and the actual orbit-unit index. -/
theorem orbit_regulator :
    ‖∏ χ ∈ univ.erase (0 : AddChar H ℂ), characterSum (fun b => (logAt b : ℂ)) χ‖ =
      588 * NumberField.Units.regulator E * orbitUnits.index := by
  let e : Fin 588 ≃ H := Fintype.equivOfCardEq (by rw [Fintype.card_fin,real_exponents_card])
  have zero : (∑ b : H, (logAt b:ℂ)) = 0 := by exact_mod_cast sum_logAt
  have eq := conductor_minor (fun b => (logAt b:ℂ)) zero e
  let B := logMatrix e
  have mat : ((convolution (fun b => (logAt b:ℂ))).submatrix (fun i : Fin 587 => e i.succ)
      (fun j : Fin 587 => e j.succ)) = B.map Complex.ofRealHom := rfl
  have detmap : (B.map Complex.ofRealHom).det = Complex.ofRealHom B.det := (Complex.ofRealHom.map_det B).symm
  rw [mat,detmap] at eq
  rw [←eq,norm_mul]
  have hd : ‖Complex.ofRealHom B.det‖ = NumberField.Units.regOfFamily (family e) := by
    rw [family_reg]
    exact Complex.norm_real _
  rw [hd]
  have idx := NumberField.Units.regOfFamily_div_regulator (family e)
  rw [family_generates] at idx
  rw [(div_eq_iff (NumberField.Units.regulator_pos E).ne').mp idx]
  norm_num
  ring


open DirichletCharacter ZMod Complex

private theorem class_one : exponent_class 1 = 0 := map_one (QuotientGroup.mk' S)
private theorem class_neg (g : G) : exponent_class ((-1)*g) = exponent_class g :=
  (class_eq ..).mpr (.inr rfl)

/-- A quotient character pulled back to all units and extended by zero. -/
def fullCharacter (φ : AddChar H ℂ) : Character :=
  MulChar.ofUnitHom (MonoidHom.toHomUnits
    { toFun := fun g : G => φ (exponent_class g)
      map_one' := by rw [class_one,φ.map_zero_eq_one]
      map_mul' := fun g h => by rw [class_mul,φ.map_add_eq_mul] })

theorem full_on_unit (φ : AddChar H ℂ) (g : G) :
    fullCharacter φ (g : ZMod 1379) = φ (exponent_class g) := MulChar.ofUnitHom_coe _ _

theorem full_even (φ : AddChar H ℂ) : (fullCharacter φ).Even := by
  change fullCharacter φ ((-1:G) : ZMod 1379) = 1
  rw [full_on_unit,show exponent_class (-1) = 0 by
    simpa only [mul_one,class_one] using class_neg (1:G),φ.map_zero_eq_one]

private theorem full_zero : fullCharacter 0 = 1 := by
  apply MulChar.ext
  intro g
  rw [full_on_unit]
  simp

theorem full_injective : Function.Injective fullCharacter := by
  intro φ ψ eq
  ext x
  have h := congrArg (fun χ : Character => χ (representative x : ZMod 1379)) eq
  simpa only [full_on_unit,rep_class] using h

private theorem same_value {χ : Character} (he : χ.Even) {g h : G}
    (eq : exponent_class g = exponent_class h) : χ (g : ZMod 1379) = χ (h : ZMod 1379) := by
  rcases (class_eq ..).mp eq with rfl | rfl
  · rfl
  · change χ ((-1 : ZMod 1379) * (h : ZMod 1379)) = _
    rw [map_mul,show χ (-1)=1 from he,one_mul]

theorem full_surjective_even {χ : Character} (he : χ.Even) :
    ∃ φ, fullCharacter φ = χ := by
  let φ : AddChar H ℂ :=
    { toFun := fun x => χ (representative x : ZMod 1379)
      map_zero_eq_one' := (same_value he ((rep_class 0).trans class_one.symm)).trans (map_one χ)
      map_add_eq_mul' := fun x y => by
        have eq : exponent_class (representative (x+y)) =
            exponent_class (representative x * representative y) := by simp [rep_class,class_mul]
        exact (same_value he eq).trans (map_mul χ _ _) }
  refine ⟨φ, MulChar.ext (fun g => ?_)⟩
  rw [full_on_unit]
  exact same_value he (rep_class (exponent_class g))

private theorem phase_std (a : ZMod 1379) : stdAddChar a = phase a := by
  calc
    stdAddChar a = stdAddChar ((a.val:ℕ) : ZMod 1379) := congrArg _ (natCast_zmod_val a).symm
    _ = exp (2 * Real.pi * I * (a.val:ℂ) / 1379) := by
      simpa only [Int.cast_natCast,Nat.cast_ofNat] using (stdAddChar_coe (N:=1379) (a.val:ℤ))
    _ = phase a := by rw [phase,root,← exp_nat_mul]; congr 1; ring

private theorem units_sum (χ : Character) :
    correctedLog χ = ∑ g : G, χ g * (Real.log ‖correctedPhase (g : ZMod 1379)‖ : ℂ) := by
  rw [correctedLog]
  simp_rw [phase_std]
  symm
  apply Fintype.sum_of_injective (fun g : G => (g : ZMod 1379)) Units.val_injective
  · intro a outside
    have non : ¬ IsUnit a := fun h => outside ⟨h.unit,h.unit_spec⟩
    rw [χ.map_nonunit non,zero_mul]
  · intro g
    rfl

private theorem fibre (x : H) :
    univ.filter (fun g : G => exponent_class g = x) =
      {representative x,(-1)*representative x} := by
  ext g
  simpa only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,rep_class] using
    (class_eq g (representative x))

/-- The factor two in the place logarithm exactly accounts for the two signs. -/
theorem full_log (φ : AddChar H ℂ) :
    correctedLog (fullCharacter φ) = characterSum (fun x => (logAt x : ℂ)) φ := by
  rw [units_sum]
  simp_rw [full_on_unit]
  rw [←sum_fiberwise univ exponent_class]
  apply sum_congr rfl
  intro x _
  rw [fibre]
  have diff : representative x ≠ (-1)*representative x := by
    intro eq
    have h : (1:G) * representative x = (-1) * representative x := (one_mul _).trans eq
    exact (by decide : (1:G) ≠ -1) (mul_right_cancel h)
  rw [sum_insert (by simpa using diff),sum_singleton,class_neg,rep_class,
    norm_invariant (class_neg (representative x))]
  simp only [logAt, ofReal_mul,ofReal_ofNat]
  ring

/-- The actual product of all nontrivial even character logarithms has exactly
the magnitude used in the analytic residue calculation. -/
theorem even_product :
    (∏ χ ∈ evenChars, ‖correctedLog χ‖) =
      588 * NumberField.Units.regulator E * orbitUnits.index := by
  rw [evenChars, ← orbit_regulator,norm_prod]
  symm
  apply prod_bij (fun φ _ => fullCharacter φ)
  · intro φ h
    exact mem_filter.mpr ⟨mem_univ _,fun eq => (mem_erase.mp h).1 (full_injective (eq.trans full_zero.symm)),
      full_even φ⟩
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
end Proofs.Beal.VariableR1379Regulator
