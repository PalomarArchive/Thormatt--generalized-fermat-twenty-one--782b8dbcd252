module

public import Proofs.Beal.FortyOneCurves
public import Proofs.Beal.FortyOneWittPoints
public import Proofs.Beal.FortyOneLocalPower
public import Proofs.Beal.FortyOnePrincipal
import Mathlib.Tactic

/-! # Signed classes of points on the translated disk

The parameter zero represents infinity. Nonzero parameters fixed by
Frobenius give points over the local fixed field. Their signed values
come from Witt units and are fixed under inversion of the seventh
roots of unity.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneDiskClass

open FortyOneWitt (W K R reduce residue)
open FortyOneIntegral (Ambient Unramified phi)
open FortyOneCharacter (Branch)
open FortyOneSamples (Index)
open FortyOneFields (integerFrob H J)
open FortyOneBases (localBase mem_localBase frob_ambient)
open FortyOneWittPoints (parameter parameter_fixed gamma beta origin S S_spec S_fixed S_unit)
open FortyOneLocalPower (incl inclUnits inclUnits_val)
open FortyOneCover (pointIdealClass seventhPowers signed_point)
open FortyOneLocalization (seventhMap)
open FortyOneCurves (Local loc character localD localBeta localBeta_square)
noncomputable section
set_option maxRecDepth 6000

theorem incl_injective : Function.Injective incl :=
  (AdjoinRoot.of phi).injective.comp (IsFractionRing.injective W Unramified)

theorem incl_beta (b : Branch) : incl (beta b) = localBeta b := by
  rw [FortyOneCurves.localBeta_formula, RingHom.comp_apply,
    FortyOneWittPoints.beta_value, FortyOneCurves.map_beta, map_pow]
  rfl

theorem incl_gamma (b : Branch) :
    incl (gamma b) = FortyOneTangents.beta b FortyOneIntegral.z := by
  rw [RingHom.comp_apply, FortyOneWittPoints.gamma_value, FortyOneCurves.map_beta]
  rfl

theorem incl_beta_sq (b : Branch) : incl (beta b)^2 = (localD b : Ambient) := by
  rw [incl_beta, localBeta_square]; rfl

theorem incl_fixed (t : W) (ht : integerFrob t = t) : J (incl t) = incl t :=
  (frob_ambient t).trans (congrArg incl ht)

theorem S_neg (b : Branch) (t : W) : S b (-t) = S b t := by
  apply FortyOneWittPoints.S_unique _ _ _ (S_spec b _).2
  rw [(S_spec b _).1]
  simp [FortyOneWittPoints.radicand, show (-t)^14 = t^14 by ring]

def X (b : Branch) (t : W) (ht : integerFrob t = t) : localBase :=
  ⟨incl (origin b) + 1/(incl t)^2, mem_localBase.mpr (by
    rw [map_add, map_div₀, map_one, map_pow, incl_fixed t ht,
      incl_fixed _ (FortyOneWittPoints.origin_fixed b)])⟩

def Y (b : Branch) (t : W) (ht : integerFrob t = t) : localBase :=
  ⟨incl (S b t) / (incl t)^7, mem_localBase.mpr (by
    rw [map_div₀, map_pow, incl_fixed t ht, incl_fixed _ (S_fixed b ht)])⟩

theorem X_val (b : Branch) (t : W) (ht : integerFrob t = t) :
    (X b t ht : Ambient) = incl (origin b) + 1/(incl t)^2 := rfl

theorem Y_val (b : Branch) (t : W) (ht : integerFrob t = t) :
    (Y b t ht : Ambient) = incl (S b t) / (incl t)^7 := rfl

theorem Y_ne_zero (b : Branch) (t : W) (ht : integerFrob t = t) (h0 : t ≠ 0) :
    Y b t ht ≠ 0 := by
  apply (map_ne_zero localBase.subtype).mp
  exact div_ne_zero ((S_unit b t).map incl).ne_zero
    (pow_ne_zero _ ((map_ne_zero_iff incl incl_injective).mpr h0))

theorem curve (b : Branch) (t : W) (ht : integerFrob t = t) (h0 : t ≠ 0) :
    X b t ht ^ 7 = Y b t ht ^ 2 - localD b := by
  apply localBase.subtype.injective
  rw [map_pow, map_sub, map_pow]
  change (X b t ht : Ambient)^7 = (Y b t ht : Ambient)^2 - (localD b : Ambient)
  have ht' : incl t ≠ 0 := (map_ne_zero_iff incl incl_injective).mpr h0
  have eq := congrArg incl (S_spec b t).1
  simp only [FortyOneWittPoints.radicand, map_pow, map_add, map_mul, map_one] at eq
  rw [X_val, Y_val, ← incl_beta_sq, div_pow, eq]
  field_simp
  ring

open Classical in
def disk (b : Branch) (t : W) (ht : integerFrob t = t) : Local b :=
  if h0 : t = 0 then 1 else pointIdealClass (X b t ht) (Y b t ht) (curve b t ht h0)

theorem disk_zero (b : Branch) : disk b 0 (map_zero _) = 1 := by simp [disk]

theorem disk_of_ne (b : Branch) (t : W) (ht : integerFrob t = t) (h0 : t ≠ 0) :
    disk b t ht = pointIdealClass (X b t ht) (Y b t ht) (curve b t ht h0) := by
  simp [disk,h0]

/-- Identify a disk class directly from coordinates in the ambient field. -/
theorem disk_eq_point (b : Branch) (t : W) (ht : integerFrob t = t) (h0 : t ≠ 0)
    (x y : localBase) (hc : x^7 = y^2-localD b)
    (hx : (x:Ambient) = incl (origin b) + 1/(incl t)^2)
    (hy : (y:Ambient) = incl (S b t)/(incl t)^7) :
    disk b t ht = pointIdealClass x y hc := by
  have xe : x = X b t ht := Subtype.ext hx
  have ye : y = Y b t ht := Subtype.ext hy
  subst x y
  exact disk_of_ne b t ht h0

theorem neg_fixed {t : W} (ht : integerFrob t = t) : integerFrob (-t) = -t := by
  rw [map_neg, ht]

theorem disk_neg (b : Branch) (t : W) (ht : integerFrob t = t) :
    disk b (-t) (neg_fixed ht) = (disk b t ht)⁻¹ := by
  by_cases h0 : t = 0
  · subst t
    simp [disk]
  have hx : X b (-t) (neg_fixed ht) = X b t ht := Subtype.ext (by
    rw [X_val, X_val, map_neg, neg_sq])
  have hy : Y b (-t) (neg_fixed ht) = -Y b t ht := Subtype.ext (by
    change (Y b (-t) (neg_fixed ht) : Ambient) = -(Y b t ht : Ambient)
    rw [Y_val,Y_val,S_neg,map_neg,show (-incl t)^7 = -(incl t)^7 by ring]
    exact div_neg (b := (incl t)^7) (incl (S b t)))
  rw [disk_of_ne _ _ _ (neg_ne_zero.mpr h0), disk_of_ne _ _ _ h0,
    ← FortyOnePrincipal.point_inverse _ _ _ (Y_ne_zero b t ht h0)]
  congr 1

private theorem two_ne : (2:K) ≠ 0 := fun h =>
  (by decide : ¬7 ∣ 2) ((CharP.cast_eq_zero_iff _ 7 2).mp h)

private theorem nonzero {x : K} (hx : FortyOneSamples.j x = -x) : 1-x ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, map_one] at hx
  exact two_ne (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp hx)

theorem ratio_units (b : Branch) (t : W) (ht : integerFrob t = t) :
    IsUnit (S b t - beta b * t^7) ∧ IsUnit (S b t + beta b * t^7) := by
  have h : FortyOneSamples.j (residue (beta b * t^7)) = -residue (beta b * t^7) := by
    change residue (integerFrob (beta b * t^7)) = _
    rw [map_mul integerFrob, map_pow, ht, FortyOneWittPoints.beta_negative,neg_mul,map_neg]
  constructor
  · apply WittVector.isUnit_of_coeff_zero_ne_zero
    change residue (S b t - beta b * t^7) ≠ 0
    rw [map_sub,(S_spec b t).2]
    exact nonzero h
  · apply WittVector.isUnit_of_coeff_zero_ne_zero
    change residue (S b t + beta b * t^7) ≠ 0
    rw [map_add,(S_spec b t).2, ← sub_neg_eq_add]
    exact nonzero (by rw [map_neg,h])

def ratioUnit (b : Branch) (t : W) (ht : integerFrob t = t) : Wˣ :=
  (ratio_units b t ht).1.unit / (ratio_units b t ht).2.unit

theorem ratioUnit_val (b : Branch) (t : W) (ht : integerFrob t = t) :
    (inclUnits (ratioUnit b t ht) : Ambient) =
      (incl (S b t) - localBeta b * incl t ^ 7) /
      (incl (S b t) + localBeta b * incl t ^ 7) := by
  rw [ratioUnit, map_div, Units.val_div_eq_div_val, inclUnits_val, inclUnits_val,
    IsUnit.unit_spec, IsUnit.unit_spec, map_sub, map_add, map_mul, map_pow, incl_beta]

theorem character_disk (b : Branch) (t : W) (ht : integerFrob t = t) :
    character b (disk b t ht) =
      QuotientGroup.mk' (seventhPowers Ambient) (inclUnits (ratioUnit b t ht)) := by
  by_cases h0 : t = 0
  · subst t
    have one : inclUnits (ratioUnit b 0 ht) = 1 := by
      apply Units.ext
      have nz := ((S_unit b 0).map incl).ne_zero
      rw [ratioUnit_val,map_zero,zero_pow (by decide : 7 ≠ 0),mul_zero,sub_zero,add_zero,
        div_self nz,Units.val_one]
    rw [disk_zero,map_one,one,map_one]
  have nz := pow_ne_zero 7 ((map_ne_zero_iff incl incl_injective).mpr h0)
  obtain ⟨u,hu,h⟩ := signed_point (localBeta b) (localBeta_square b) _ _ (curve b t ht h0)
  rw [disk_of_ne _ _ _ h0, character, h]
  apply congrArg (QuotientGroup.mk' (seventhPowers Ambient))
  apply Units.ext
  rw [hu, ratioUnit_val]
  change ((Y b t ht : Ambient) - localBeta b) / ((Y b t ht : Ambient) + localBeta b) = _
  rw [Y_val,div_sub' nz,div_add' _ _ _ nz,div_div_div_cancel_right₀ nz,
    mul_comm (incl t ^ 7)]

theorem character_fixed (b : Branch) (t : W) (ht : integerFrob t = t) :
    seventhMap H (character b (disk b t ht)) = character b (disk b t ht) := by
  rw [character_disk]
  apply congrArg (QuotientGroup.mk' (seventhPowers Ambient))
  apply Units.ext
  exact FortyOneFields.H_of _

def samples (b : Branch) (n : Index → ℤ) : Local b :=
  ∏ i, disk b (parameter b i) (parameter_fixed b i) ^ n i

theorem samples_fixed (b : Branch) (n : Index → ℤ) :
    seventhMap H (character b (samples b n)) = character b (samples b n) := by
  simp only [samples, map_prod, map_zpow, character_fixed]

theorem samples_nontrivial (b : Branch) (n : Index → ℤ)
    (h : ¬ ∃ y : R, ((∏ i, FortyOneSamples.signed b i ^ n i : Rˣ) : R) = y^7) :
    character b (samples b n) ≠ 1 := by
  have neq := FortyOneLocalPower.nontrivial b (FortyOneWittPoints.signed b)
    (FortyOneWittPoints.reduce_signed b) n h
  simp only [samples,map_prod,map_zpow,character_disk]
  simp only [map_prod,map_zpow] at neq
  exact neq

private theorem reduce_seventh {t u : W} (h : residue t = residue u) :
    reduce t ^ 7 = reduce u ^ 7 := by
  have div : (7:W) ∣ t-u := (FortyOneWitt.residue_zero _).mp (by rw [map_sub,h,sub_self])
  have hs : (49:W) = 7^2 := by ring
  have hd := (show Nat.Prime 7 by decide).dvd_add_pow_sub_pow_of_dvd (t-u) u
    (r := (49:W)) (by
      rw [hs]
      exact (pow_dvd_pow_of_dvd div 2).trans (pow_dvd_pow _ (by decide : 2 ≤ 7)))
    (by rw [hs,pow_two]; exact mul_dvd_mul (by simp) div)
  rw [sub_add_cancel] at hd
  rw [← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)

theorem S_congr (b : Branch) {t u : W} (h : residue t = residue u) :
    reduce (S b t) = reduce (S b u) := by
  have unit : IsUnit (reduce (S b t) + reduce (S b u)) := by
    rw [FortyOneWitt.isUnit_iff,map_add,FortyOneWitt.π_reduce,FortyOneWitt.π_reduce,
      (S_spec b t).2,(S_spec b u).2,one_add_one_eq_two]
    exact two_ne
  have sq : reduce (S b t)^2 = reduce (S b u)^2 := by
    rw [← map_pow, ← map_pow, (S_spec b _).1, (S_spec b _).1]
    have eq : residue (1 + origin b * t^2) = residue (1 + origin b * u^2) := by
      simp only [map_add,map_mul,map_pow,h]
    simp only [FortyOneWittPoints.radicand,show 14 = 7*2 by decide, pow_mul,
      map_add, map_mul, map_pow]
    rw [reduce_seventh h]
    simpa only [map_add, map_mul, map_pow] using
      congrArg (· + reduce (beta b)^2 * (reduce u ^ 7)^2) (reduce_seventh eq)
  apply unit.mul_right_cancel
  linear_combination sq

theorem ratio_congr (b : Branch) (t u : W) (ht : integerFrob t = t) (hu : integerFrob u = u)
    (h : residue t = residue u) :
    Units.map reduce.toMonoidHom (ratioUnit b t ht) =
      Units.map reduce.toMonoidHom (ratioUnit b u hu) := by
  rw [ratioUnit, ratioUnit, map_div, map_div]
  congr 1 <;> apply Units.ext
  · change reduce (S b t - beta b*t^7) = reduce (S b u - beta b*u^7)
    simp only [map_sub,map_mul,map_pow, S_congr b h, reduce_seventh h]
  · change reduce (S b t + beta b*t^7) = reduce (S b u + beta b*u^7)
    simp only [map_add,map_mul,map_pow, S_congr b h, reduce_seventh h]

section Hensel

open Polynomial hiding X
local notation "T" => Polynomial.X

-- The reciprocal equation is monic with simple root 1 modulo 7.
private theorem lift_one (g : W[X]) (hg : g.natDegree ≤ 5) :
    ∃ r : W, IsUnit r ∧ r^7 = r^6+7*g.eval r := by
  let : IsAdicComplete (RingHom.ker residue) W := by
    rw [FortyOneWitt.residue, WittVector.ker_constantCoeff]
    infer_instance
  let f : W[X] := T^7 - (T^6 + C 7 * g)
  have mon : f.Monic := by
    apply monic_X_pow_sub
    have hd : ((T:W[X])^6 + C 7 * g).natDegree ≤ 6 :=
      natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by omega))
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show _ < 7 from hd.trans_lt (by decide)))
  have seven : (7:K) = 0 := CharP.cast_eq_zero K 7
  have root : f.eval 1 ∈ RingHom.ker residue := by
    change residue (f.eval 1) = 0
    simp only [f,eval_sub,eval_pow,eval_X,eval_add,eval_mul,eval_C,one_pow]
    rw [map_sub, map_one, map_add, map_one, map_mul, map_ofNat, seven]
    ring
  have der : IsUnit (Ideal.Quotient.mk (RingHom.ker residue) (f.derivative.eval 1)) := by
    apply IsUnit.map
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change residue (f.derivative.eval 1) ≠ 0
    simp only [f,derivative_sub,derivative_add,derivative_X_pow,derivative_C_mul,eval_sub,
      eval_add,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
    simp only [map_sub,map_add,map_mul,map_natCast,map_ofNat]
    grind only
  obtain ⟨r,hr,he⟩ := HenselianRing.is_henselian f mon 1 root der
  have res : residue r = 1 := by
    simpa only [map_sub,map_one,sub_eq_zero] using (show residue (r-1) = 0 from he)
  refine ⟨r, WittVector.isUnit_of_coeff_zero_ne_zero _ (show residue r ≠ 0 by rw [res]; exact one_ne_zero), ?_⟩
  simpa only [f,IsRoot.def,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,sub_eq_zero] using hr

/-- Every Witt unit congruent to one modulo 49 has a seventh root in W.
Writing it as 1 + 49a, we solve for the root in the form (r + 7a)/r. -/
theorem seventh_of_reduce_one (u : Wˣ) (hu : reduce (u:W) = 1) :
    ∃ v : Wˣ, u = v^7 := by
  have div : (49:W) ∣ (u:W)-1 := by
    rw [←Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change reduce ((u:W)-1) = 0
    rw [map_sub,hu,map_one,sub_self]
  obtain ⟨a,ha⟩ := div
  let g : W[X] := C (3*a)*T^5 + C (35*a^2)*T^4 + C (245*a^3)*T^3 + C (1029*a^4)*T^2 +
    C (2401*a^5)*T + C (2401*a^6)
  have deg : g.natDegree ≤ 5 := by unfold g; compute_degree
  obtain ⟨r,unit,hr⟩ := lift_one g deg
  simp only [g,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hr
  have eq : (u:W)*r^7 = (r + 7*a)^7 := by
    linear_combination r^7 * ha + 49*a * hr
  have un : IsUnit (r + 7*a) := (isUnit_pow_iff (by decide : 7 ≠ 0)).mp
    (eq ▸ u.isUnit.mul (unit.pow 7))
  refine ⟨un.unit / unit.unit, ?_⟩
  rw [div_pow,eq_div_iff_mul_eq']
  exact Units.ext eq

end Hensel

theorem character_congr (b : Branch) (t u : W) (ht : integerFrob t = t) (hu : integerFrob u = u)
    (h : residue t = residue u) : character b (disk b t ht) = character b (disk b u hu) := by
  have eq := (FortyOneLocalPower.unit_seventh_iff (ratioUnit b t ht / ratioUnit b u hu)).mpr
    (seventh_of_reduce_one _ (by
      change (Units.map reduce.toMonoidHom (ratioUnit b t ht / ratioUnit b u hu) : R) = 1
      rw [map_div,ratio_congr b t u ht hu h,div_self',Units.val_one]))
  rw [map_div,map_div,div_eq_one] at eq
  rw [character_disk,character_disk,eq]

def correction (b : Branch) (a c e : W) (ha : integerFrob a = a)
    (hc : integerFrob c = c) (he : integerFrob e = e) : Local b :=
  disk b 1 (map_one _) / disk b a ha *
    (disk b 2 (map_ofNat _ _) / disk b c hc) *
    (disk b 3 (map_ofNat _ _) / disk b e he)

theorem character_correction (b : Branch) (a c e : W) (ha : integerFrob a = a)
    (hc : integerFrob c = c) (he : integerFrob e = e)
    (ra : residue a = 1) (rc : residue c = 2) (re : residue e = 3) :
    character b (correction b a c e ha hc he) = 1 := by
  rw [correction,map_mul,map_mul,map_div,map_div,map_div,
    character_congr b 1 a _ ha (by rw [map_one,ra]),
    character_congr b 2 c _ hc (by rw [map_ofNat,rc]),
    character_congr b 3 e _ he (by rw [map_ofNat,re]),
    div_self',div_self',div_self',one_mul,one_mul]

/-- The three moving parameters can vary in their prescribed residue
classes without destroying the signed obstruction at any depth. -/
theorem exclude_corrected (b : Branch) (n : Index → ℤ)
    (h : ¬ ∃ y : R, ((∏ i, FortyOneSamples.signed b i ^ n i : Rˣ) : R) = y^7)
    (a c e : W) (ha : integerFrob a = a) (hc : integerFrob c = c) (he : integerFrob e = e)
    (ra : residue a = 1) (rc : residue c = 2) (re : residue e = 3) (m : ℕ) :
    (samples b n * correction b a c e ha hc he)^(7^m : ℕ) ∉ Set.range (loc b) := by
  intro hp
  have val : character b (samples b n * correction b a c e ha hc he) =
      character b (samples b n) := by
    rw [map_mul,character_correction b a c e ha hc he ra rc re]
    exact _root_.mul_one (character b (samples b n))
  have bad := FortyOneCurves.exclude b m _ hp (by rw [val, samples_fixed])
  exact samples_nontrivial b n h (val.symm.trans bad)

#print axioms exclude_corrected
#print axioms disk_neg
#print axioms seventh_of_reduce_one
#print axioms character_congr
#print axioms character_disk
#print axioms character_fixed
#print axioms samples_nontrivial

end
end Proofs.Beal.FortyOneDiskClass
