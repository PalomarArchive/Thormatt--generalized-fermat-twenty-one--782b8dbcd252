module

public import Proofs.Beal.VariableConductorQuadratic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic

/-! # Exact norms for the quadratic models of conductor 253

The relative norm of A(w)+v B(w) belongs to the quintic trace field.
Coordinates use ascending powers of w. Multiplication by w reduces the
fifth power, and the automorphism w ↦ w²−2 cycles the five conjugates.
Two doublings and one final factor compute their product.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorNormForm
open NumberField VariableConductorQuadratic
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

structure Five where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

abbrev Coeffs := Five × Five

namespace Five

def eval {R : Type*} [CommRing R] (x : Five) (w : R) : R :=
  x.a + x.b*w + x.c*w^2 + x.d*w^3 + x.e*w^4

def add (x y : Five) : Five :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e⟩

def shift (x : Five) : Five :=
  ⟨-x.e,x.a-3*x.e,x.b+3*x.e,x.c+4*x.e,x.d-x.e⟩

def scale (n : ℤ) (x : Five) : Five :=
  ⟨n*x.a,n*x.b,n*x.c,n*x.d,n*x.e⟩

def mul (x y : Five) : Five :=
  (y.scale x.a).add (((y.scale x.b).add (((y.scale x.c).add
    (((y.scale x.d).add (y.scale x.e).shift).shift)).shift)).shift)

def sigma (x : Five) : Five :=
  ⟨x.a-2*x.b+4*x.c-7*x.d+14*x.e,2*x.d-3*x.e,
   x.b-4*x.c+6*x.d-16*x.e,x.e-x.d,x.c-x.d+4*x.e⟩

def total (x : Five) : ℤ := 5*x.a - x.b + 9*x.c - 4*x.d + 25*x.e

def product (x : Five) : Five :=
  let y := x.mul x.sigma
  (y.mul y.sigma.sigma).mul x.sigma.sigma.sigma.sigma

variable {R : Type*} [CommRing R] {w : R}

theorem map_eval {S : Type*} [CommRing S] (f : R →+* S) (x : Five) (w : R) :
    f (x.eval w) = x.eval (f w) := by simp only [eval,map_add,map_mul,map_intCast,map_pow]

theorem eval_add (w : R) (x y : Five) : (x.add y).eval w = x.eval w + y.eval w := by
  simp only [eval,add,Int.cast_add]
  ring

theorem eval_scale (w : R) (n : ℤ) (x : Five) : (x.scale n).eval w = n * x.eval w := by
  simp only [eval,scale,Int.cast_mul]
  ring

theorem eval_shift (hw : elevenTracePolynomial w = 0) (x : Five) :
    x.shift.eval w = w * x.eval w := by
  unfold elevenTracePolynomial at hw
  simp only [eval,shift]
  push_cast
  linear_combination -(x.e:R) * hw

theorem eval_mul (hw : elevenTracePolynomial w = 0) (x y : Five) :
    (x.mul y).eval w = x.eval w * y.eval w := by
  simp only [mul,eval_add,eval_shift hw,eval_scale]
  unfold eval
  ring

theorem eval_sigma (hw : elevenTracePolynomial w = 0) (x : Five) :
    x.sigma.eval w = x.eval (w^2-2) := by
  unfold elevenTracePolynomial at hw
  simp only [eval,sigma]
  push_cast
  grobner

theorem eval_total (x : Five) (w : R) :
    x.eval w + x.sigma.eval w + x.sigma.sigma.eval w + x.sigma.sigma.sigma.eval w +
      x.sigma.sigma.sigma.sigma.eval w = (x.total:R) := by
  simp only [eval,sigma,total]
  push_cast
  ring

end Five

def relative (e : Bool) (c : Coeffs) : Five :=
  let a := c.1
  let b := c.2
  let h := if e then a.shift.add ((b.shift.shift.scale 6).add (b.scale (-23)))
           else a.add (b.scale 6)
  (a.mul a).add (b.mul h)

/-- Absolute value of the degree-ten norm, computed entirely over the integers. -/
def norm (e : Bool) (c : Coeffs) : ℕ := ((relative e c).product.total / 5).natAbs

example : norm false ⟨⟨0,-2,0,0,0⟩,⟨0,0,0,2,1⟩⟩ = 131*32*23^2 := by decide +kernel
example : norm true ⟨⟨-1,1,2,3,-2⟩,⟨0,-1,1,2,-1⟩⟩ = 7^5 := by decide +kernel

theorem relative_eval {R : Type*} [CommRing R] {w : R} (hw : elevenTracePolynomial w = 0)
    (e : Bool) (c : Coeffs) :
    (relative e c).eval w = c.1.eval w ^ 2 + (if e then w else 1)*c.1.eval w*c.2.eval w +
      (if e then 6*w^2-23 else 6)*(c.2.eval w)^2 := by
  cases e <;> simp only [relative,Bool.false_eq_true,↓reduceIte,Five.eval_add,
    Five.eval_mul hw,Five.eval_shift hw,Five.eval_scale] <;> push_cast <;> ring

noncomputable section
local notation "K₅" => ElevenRealField
local notation "w₅" => realTraceElement

private theorem trace_zero : elevenTracePolynomial w₅ = 0 :=
  congrArg (fun x : 𝓞 K₅ => (x:K₅)) elevenRealTrace_eq_zero

open IsCyclotomicExtension.Rat in
private theorem rotate : ∃ σ : Gal(K₅/ℚ), σ w₅ = w₅^2-2 ∧ orderOf σ = 5 := by
  let _ := IsCyclotomicExtension.isAbelianGalois {11} ℚ ElevenCyclotomic
  let _ := IsAbelianGalois.tower_bot ℚ K₅ ElevenCyclotomic
  let r : (ZMod 11)ˣ := Units.mk0 2 (by decide)
  let τ := (galEquivZMod 11 ElevenCyclotomic).symm r
  let σ := τ.restrictNormal K₅
  have hz : τ zetaEleven = zetaEleven^2 := by
    rw [galEquivZMod_apply_of_pow_eq 11 ElevenCyclotomic τ zetaEleven_primitive.pow_eq_one,
      show galEquivZMod 11 ElevenCyclotomic τ = r from MulEquiv.apply_symm_apply _ _]
    rfl
  have act : σ w₅ = w₅^2-2 := by
    apply (algebraMap K₅ ElevenCyclotomic).injective
    rw [AlgEquiv.restrictNormal_commutes τ K₅,map_sub,map_pow,map_ofNat]
    change τ (zetaEleven + zetaEleven⁻¹) = (zetaEleven + zetaEleven⁻¹)^2-2
    rw [map_add,map_inv₀,hz]
    have hn := zetaEleven_primitive.ne_zero (by decide)
    field_simp
    ring
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨σ,act,orderOf_eq_prime ?_ ?_⟩
  · have card : Nat.card Gal(K₅/ℚ) = 5 :=
      (IsGalois.card_aut_eq_finrank ℚ K₅).trans elevenRealField_finrank
    rw [←card]
    exact pow_card_eq_one'
  · intro h
    rw [h] at act
    change w₅ = w₅^2 - 2 at act
    have eq : (w₅-2)*(w₅+1)=0 := by linear_combination -act
    have bad := trace_zero
    rcases mul_eq_zero.mp eq with e|e
    · rw [sub_eq_zero.mp e] at bad
      norm_num [elevenTracePolynomial] at bad
    · rw [eq_neg_of_add_eq_zero_left e] at bad
      norm_num [elevenTracePolynomial] at bad

private theorem rotate_eval {σ : Gal(K₅/ℚ)} (h : σ w₅ = w₅^2-2) (x : Five) :
    x.sigma.eval w₅ = σ (x.eval w₅) := by
  rw [Five.eval_sigma trace_zero,←h]
  exact (Five.map_eval σ.toRingEquiv.toRingHom x w₅).symm

private theorem eval_product (x : Five) :
    x.product.eval w₅ = algebraMap ℚ K₅ (Algebra.norm ℚ (x.eval w₅)) := by
  classical
  let _ := IsCyclotomicExtension.isAbelianGalois {11} ℚ ElevenCyclotomic
  let _ := IsAbelianGalois.tower_bot ℚ K₅ ElevenCyclotomic
  obtain ⟨σ,h,ord⟩ := rotate
  let f := fun i : Fin 5 => σ^i.val
  have inj : Function.Injective f := fun i j eq => Fin.ext (pow_injOn_Iio_orderOf
    (by rw [ord]; exact i.isLt) (by rw [ord]; exact j.isLt) eq)
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨inj,by rw [Fintype.card_fin,←Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank,elevenRealField_finrank]⟩
  rw [Algebra.norm_eq_prod_automorphisms]
  trans ∏ i, f i (x.eval w₅)
  · simp only [Five.product,Five.eval_mul trace_zero,rotate_eval h,map_mul]
    rw [Fin.prod_univ_eq_prod_range (fun i => (σ^i) (x.eval w₅)) 5]
    simp only [Finset.prod_range_succ,Finset.prod_range_zero,one_mul]
    let a := x.eval w₅
    change _ = a * σ a * σ (σ a) * σ (σ (σ a)) * σ (σ (σ (σ a)))
    simp only [a,mul_assoc]
  · exact Fintype.prod_equiv (Equiv.ofBijective _ bij) _ _ (fun _ => rfl)

/-- The integer total computes five times the quintic norm. -/
theorem total_eq (x : Five) :
    (x.product.total : ℚ) = 5 * Algebra.norm ℚ (x.eval w₅) := by
  apply (algebraMap ℚ K₅).injective
  obtain ⟨σ,h,_⟩ := rotate
  rw [map_intCast,map_mul,map_ofNat,←Five.eval_total x.product w₅]
  simp only [rotate_eval h,eval_product,AlgEquiv.commutes]
  ring

variable {F : Type*} [Field F] [NumberField F] {e : Bool} (m : Model F e)

private theorem quadratic_norm (a b : K₅) :
    let _ := m.ι.toAlgebra
    Algebra.norm K₅ (m.ι a + m.ι b * (m.v:F)) =
      a^2 + (if e then w₅ else 1)*a*b + (if e then 6*w₅^2-23 else 6)*b^2 := by
  classical
  let _ := m.ι.toAlgebra
  let _ : FiniteDimensional K₅ F := Module.Finite.of_restrictScalars_finite ℚ _ _
  let _ := m.galois
  let _ := IsGalois.tower_top_of_isGalois ℚ K₅ F
  let t : K₅ := if e then w₅ else 1
  let d : K₅ := if e then 6*w₅^2-23 else 6
  let v := (m.v:F)
  have eq : v^2 - m.ι t * v + m.ι d = 0 := by
    have h := congrArg (algebraMap (𝓞 F) F) m.quadratic
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero,apply_ite] at h
    simp only [t,d,map_sub,map_pow,map_mul,map_ofNat,map_one,apply_ite]
    exact h
  have out : v ∉ Set.range (algebraMap K₅ F) := m.outside
  obtain ⟨σ,ne⟩ := not_forall.mp (mt (IsGalois.mem_range_algebraMap_iff_fixed (F:=K₅) v).mpr out)
  have neq : (1:Gal(F/K₅)) ≠ σ := by rintro rfl; exact ne rfl
  have all : Finset.univ = ({1,σ}:Finset Gal(F/K₅)) := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair neq,Finset.card_univ,←Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank,m.relative_degree]
  have fix (x : K₅) : σ (m.ι x) = m.ι x := σ.commutes x
  have eq' := congrArg σ eq
  rw [map_add,map_sub,map_mul,map_pow,fix,fix,map_zero] at eq'
  have hσ : σ v = m.ι t - v := by
    have aux : (σ v - v)*(σ v - (m.ι t - v)) = 0 := by linear_combination eq' - eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp aux).resolve_left (sub_ne_zero.mpr ne))
  apply (algebraMap K₅ F).injective
  rw [Algebra.norm_eq_prod_automorphisms,all,Finset.prod_pair neq]
  change (m.ι a + m.ι b * v) * σ (m.ι a + m.ι b * v) = m.ι (a^2 + t*a*b + d*b^2)
  rw [map_add,map_mul,fix,fix,hσ]
  simp only [map_add,map_mul,map_pow]
  linear_combination -(m.ι b)^2 * eq

def element (c : Coeffs) : 𝓞 F := c.1.eval m.w + c.2.eval m.w * m.v

theorem element_norm (c : Coeffs) :
    Algebra.norm ℤ (element m c) = (relative e c).product.total / 5 := by
  let _ := m.ι.toAlgebra
  let _ : FiniteDimensional K₅ F := Module.Finite.of_restrictScalars_finite ℚ _ _
  have ev (x : Five) : algebraMap (𝓞 F) F (x.eval m.w) = m.ι (x.eval w₅) := by
    rw [Five.map_eval (algebraMap (𝓞 F) F),Five.map_eval m.ι]
    rfl
  have h : (Algebra.norm ℤ (element m c) : ℚ) = Algebra.norm ℚ ((relative e c).eval w₅) := by
    rw [Algebra.coe_norm_int,←Algebra.norm_norm (S:=K₅)]
    change Algebra.norm ℚ (Algebra.norm K₅ (algebraMap (𝓞 F) F (element m c))) = _
    rw [element,map_add,map_mul,ev,ev,quadratic_norm,relative_eval trace_zero]
  have eq : (relative e c).product.total = 5 * Algebra.norm ℤ (element m c) := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul,Int.cast_ofNat,total_eq,h]
  rw [eq,Int.mul_ediv_cancel_left _ (by decide : (5:ℤ) ≠ 0)]

#print axioms total_eq
#print axioms element_norm

end
end Proofs.Beal.VariableConductorNormForm

namespace Proofs.Beal.VariableConductorQuadratic.Model
open NumberField VariableConductorNormForm

theorem exists_norm {F : Type*} [Field F] [NumberField F] {e : Bool} (m : Model F e) (c : Coeffs) :
    ∃ x : 𝓞 F, (Algebra.norm ℤ x).natAbs = VariableConductorNormForm.norm e c :=
  ⟨element m c,congrArg Int.natAbs (element_norm m c)⟩

#print axioms exists_norm
end Proofs.Beal.VariableConductorQuadratic.Model
