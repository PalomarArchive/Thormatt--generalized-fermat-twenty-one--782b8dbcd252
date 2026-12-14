module

public import Proofs.Beal.NinetySevenCircularUnits
import all Proofs.Beal.NinetySevenGlobalCharacter
import all Proofs.Beal.NinetySevenRotation
import Mathlib.Tactic

/-! # All inverted unit classes on the exponent-97 curves -/

@[expose] public section
namespace Proofs.Beal.NinetySevenNegativeUnits

open NinetySevenRotation NinetySevenSaturation NinetySevenGlobalCharacter
open NinetySevenCircularResidues NinetySevenCircularUnits SeventeenCurveDescent
open NinetySevenCharacterIdeal (unitValue jValue NoInvertedFiveClasses)
noncomputable section
set_option maxRecDepth 5000

private abbrev C := FifthClasses upper
local instance : CommGroup (FifthClasses upper) := QuotientGroup.Quotient.commGroup _
private abbrev project := QuotientGroup.mk' (fifthPowers upper)
private abbrev embed := Units.map (algebraMap O upper).toMonoidHom
private abbrev act := Units.map j.toRingHom.toMonoidHom
private def relative : upperˣ →* upperˣ := MonoidHom.id _ / act

private def allowed : Subgroup C where
  carrier := {v | Additive.ofMul v ∈ unitSpace}
  one_mem' := unitSpace.zero_mem
  mul_mem' := fun ha hb => unitSpace.add_mem ha hb
  inv_mem' := fun ha => unitSpace.neg_mem ha

private def admitted : Subgroup U := allowed.comap (project.comp (relative.comp embed))

private def root (a : Conductor) : upper := generator^a.val
private def W (a : Conductor) : upper := (1-root a)*(1-root (-a))

private theorem root_add (a b : Conductor) : root (a+b) = root a * root b := by
  simp only [root, ZMod.val_add, ← pow_eq_pow_mod _ generator_primitive.pow_eq_one, pow_add]

private theorem root_neg (a : Conductor) : root (-a) = (root a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←root_add, neg_add_cancel]
  rfl

private theorem root_nat_mul (n : ℕ) (a : Conductor) : root ((n : Conductor)*a) = root a^n := by
  induction n with
  | zero => simp [root]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, root_add, ih, pow_succ]

private theorem j_root (a : Conductor) : j (root a) = root (96*a) := by
  rw [show (96:Conductor)=(96:ℕ) by rfl, root_nat_mul]
  simp only [root, map_pow, j_generator, pow_right_comm generator 96]

private theorem W_neg (a : Conductor) : W (-a) = W a := by simp [W, mul_comm]
private theorem j_W (a : Conductor) : j (W a) = W (96*a) := by
  simp only [W, map_mul, map_sub, map_one, j_root, mul_neg]

private def param (m n : ℕ) : Conductor := m * 195 + n * 291
private abbrev xiG : upper := algebraMap basisField upper NinetySevenSaturation.globalRoot

private theorem root_param (m n : ℕ) : root (param m n) = globalZ^m * xiG^n := by
  rw [param, root_add, root_nat_mul, root_nat_mul]
  have hz : root 195 = globalZ := Subtype.ext NinetySevenGlobalCharacter.product_z
  have hx : root 291 = xiG := Subtype.ext NinetySevenGlobalCharacter.product_xi
  rw [hz, hx]

private theorem conjugate_globalZ : j globalZ = globalZ⁻¹ := by
  apply upper.val.injective
  exact (j_embeds globalZ).trans conjugate_z

private theorem param_conjugate (m n : ℕ) :
    root (96 * param m n) = (globalZ^m)⁻¹ * xiG^n := by
  rw [←j_root, root_param, map_mul, map_pow, map_pow, conjugate_globalZ, inv_pow, j_base]

private theorem W_value (h : H) : (embed (realFactor h) : upper) = W (place h) := by
  change algebraMap O upper (realFactor h : O) = _
  simp only [realFactor, Units.val_mul, factor, IsUnit.unit_spec, map_mul, map_sub, map_one, map_pow]
  rfl

/-- Every real conjugate agrees, up to sign and j, with one of the 96 parameters. -/
private theorem covers : ∀ h : H, ∃ i : Fin 48, ∃ l : Fin 2,
    let a := param (i.val+1) (l.val+1)
    place h = a ∨ place h = -a ∨ place h = 96*a ∨ place h = -(96*a) := by
  decide +kernel

private theorem relative_value (v : upperˣ) : (relative v : upper) = (v : upper) / j (v : upper) :=
  Units.val_div_eq_div_val ..

private theorem canonical (m n : ℕ) (hm : 1 ≤ m ∧ m ≤ 48) (hn : 1 ≤ n ∧ n ≤ 2)
    (u : upperˣ) (hu : (u : upper) = W (param m n) / W (96 * param m n)) : project u ∈ allowed := by
  let s := globalZ^m
  let t := xiG^n
  have sn : s ≠ 0 := pow_ne_zero _ (fun eq => z_ne_zero (congrArg upper.val eq))
  have tn : t ≠ 0 := pow_ne_zero _ ((map_ne_zero (algebraMap basisField upper)).mpr
    (global_primitive.ne_zero (by decide)))
  have order : s^97 = 1 := by
    have hz : globalZ^97 = 1 := Subtype.ext z_primitive.pow_eq_one
    rw [show s=globalZ^m from rfl, pow_right_comm, hz, one_pow]
  simp only [W, root_neg, root_param, param_conjugate] at hu
  change (u : upper) = ((1-s*t)*(1-(s*t)⁻¹)) / ((1-s⁻¹*t)*(1-(s⁻¹*t)⁻¹)) at hu
  have nz := hu ▸ u.ne_zero
  obtain ⟨num, den⟩ := div_ne_zero_iff.mp nz
  obtain ⟨np, _⟩ := mul_ne_zero_iff.mp num
  obtain ⟨dp, dm⟩ := mul_ne_zero_iff.mp den
  let v := Units.mk0 ((1-s*t)/(1-s⁻¹*t)) (div_ne_zero np dp)
  have member : project v ∈ allowed := by
    change Additive.ofMul (project v) ∈ unitSpace
    apply AddSubgroup.subset_closure
    refine ⟨v, m, n, rfl, ?_, hm.1, hm.2, hn.1, hn.2⟩
    rfl
  let w := Units.mk0 (s^19) (pow_ne_zero _ sn)
  have form : u = v^2 * w^5 := by
    apply Units.ext
    change (u : upper) = ((1-s*t)/(1-s⁻¹*t))^2 * (s^19)^5
    rw [hu, ← pow_mul]
    have cancel : s^95 = (s^2)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_add]
      exact order
    rw [show 19*5=95 by decide, cancel]
    have identity (a : upper) (ha : a ≠ 0) : (1-a)*(1-a⁻¹) = -(1-a)^2/a := by
      field_simp
      ring
    rw [identity _ (mul_ne_zero sn tn), identity _ (mul_ne_zero (inv_ne_zero sn) tn),
      div_div_div_comm, neg_div_neg_eq, ← div_pow, mul_div_mul_right _ _ tn, div_inv_eq_mul,
      ← pow_two]
    rfl
  rw [form, map_mul, map_pow, map_pow, class_fifth]
  exact allowed.mul_mem (allowed.pow_mem member 2) allowed.one_mem

private def covered (a : Conductor) := ∀ u : upperˣ,
  (u : upper) = W a / W (96*a) → project u ∈ allowed

private theorem covered_neg {a : Conductor} (ok : covered a) : covered (-a) := by
  intro u hu
  apply ok u
  simpa only [mul_neg, W_neg] using hu

private theorem covered_j {a : Conductor} (ok : covered a) : covered (96*a) := by
  intro u hu
  have jj : (96 : Conductor)*(96*a) = a := by
    rw [←mul_assoc, show (96 : Conductor)*96 = 1 by decide, one_mul]
  rw [jj] at hu
  have inv : project u⁻¹ ∈ allowed := ok u⁻¹ (by rw [Units.val_inv_eq_inv_val, hu, inv_div])
  rw [map_inv] at inv
  exact allowed.inv_mem_iff.mp inv

private theorem real_admitted (h : H) : realFactor h ∈ admitted := by
  change project (relative (embed (realFactor h))) ∈ allowed
  have all : covered (place h) := by
    obtain ⟨i,l,choice⟩ := covers h
    let a := param (i.val+1) (l.val+1)
    have ok : covered a := canonical _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    change place h = a ∨ place h = -a ∨ place h = 96*a ∨ place h = -(96*a) at choice
    rcases choice with eq | eq | eq | eq
    · exact eq ▸ ok
    · exact eq ▸ covered_neg ok
    · exact eq ▸ covered_j ok
    · exact eq ▸ covered_neg (covered_j ok)
  apply all
  rw [relative_value, W_value, j_W]

private theorem torsion_admitted : torsionGen ∈ admitted := by
  let v := embed torsionGen
  have val : (v : upper) = generator := by
    change algebraMap O upper (torsionGen : O) = _
    rw [torsionGen, IsUnit.unit_spec]
    rfl
  have action : act v = v^96 := Units.ext (by
    change j (v : upper) = (v : upper)^96
    rw [val, j_generator])
  have eq : relative v = (v⁻¹^19)^5 := by
    change v / act v = _
    rw [action, div_eq_mul_inv]
    group
  change project (relative v) ∈ allowed
  rw [eq, map_pow, class_fifth]
  exact allowed.one_mem

private theorem all_admitted (u : U) : u ∈ admitted := by
  obtain ⟨x,w,eq⟩ := representatives u
  rw [eq]
  apply admitted.mul_mem
  · apply admitted.prod_mem
    intro h _
    apply admitted.pow_mem
    by_cases hz : h = 0
    · simpa [basisUnit, hz] using torsion_admitted
    · simpa [basisUnit, hz] using real_admitted h
  · change project (relative (embed (w^5))) ∈ allowed
    rw [map_pow, map_pow, map_pow, class_fifth]
    exact allowed.one_mem

/-- Every j-inverted class represented by an integral unit is a word in the
96 actual ratios on which restriction to the completion is injective. -/
theorem negative_mem (u : U) (inverted : jValue (unitValue u) = -unitValue u) :
    unitValue u ∈ unitSpace := by
  have mem := all_admitted u
  change Additive.ofMul (project (relative (embed u))) ∈ unitSpace at mem
  have form : Additive.ofMul (project (relative (embed u))) = unitValue u - jValue (unitValue u) := by
    apply Additive.toMul.injective
    change project (embed u / act (embed u)) = project (embed u) / project (act (embed u))
    exact _root_.map_div ..
  rw [form, inverted] at mem
  have killed : (5 : ℕ) • unitValue u = 0 := by
    apply Additive.toMul.injective
    simp only [toMul_nsmul, toMul_zero]
    exact class_fifth _
  have eq : (3 : ℕ) • (unitValue u - -unitValue u) = unitValue u := by
    calc
      _ = (5 : ℕ) • unitValue u + unitValue u := by abel
      _ = _ := by rw [killed, zero_add]
  exact eq ▸ unitSpace.nsmul_mem mem 3

/-- At the global saturation step the only remaining arithmetic input is
triviality of the indicated five-torsion ideal classes. -/
theorem obstruction (classes : NoInvertedFiveClasses) (b : Branch) (m : ℕ) (q : CurveGroup b)
    (divided : (5^m : ℕ) • q ∈ Set.range (loc b))
    (fixed : conjugateValue (character b q) = character b q) : character b q = 0 :=
  NinetySevenCharacterIdeal.obstruction classes negative_mem b m q divided fixed

end
end Proofs.Beal.NinetySevenNegativeUnits
