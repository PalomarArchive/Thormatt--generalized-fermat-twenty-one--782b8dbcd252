module

public import Proofs.Beal.NinetySevenLocalDivision
import all Proofs.Beal.NinetySevenRotation
import Mathlib.Tactic

/-! # The global localization and saturation step for the three exponent-97 curves -/

@[expose] public section
namespace Proofs.Beal.NinetySevenSaturation
open Polynomial NinetySevenRotation SeventeenCurveDescent SeventeenCurveLocalization
open SeventeenRotationKernel
noncomputable section

/-- The number field generated over the prime field by the trace and the rotation. -/
def basisField : Subfield Ambient := Subfield.closure {traceZ, xi}
def baseEmbedding : basisField →+* small :=
  Subfield.inclusion (Subfield.closure_le.mpr (fun _ hx => Subfield.subset_closure (Or.inr hx)))
def globalRoot : basisField := ⟨xi,Subfield.subset_closure (Or.inr rfl)⟩
def globalDelta : basisField := 2 - (⟨traceZ,Subfield.subset_closure (Or.inl rfl)⟩ : basisField)
def globalParameter (b : Branch) := branchScale globalDelta b ^ 2 * ((globalDelta-4)/globalDelta)

theorem root_maps : baseEmbedding globalRoot=fifthRoot := rfl
theorem global_primitive : IsPrimitiveRoot globalRoot 5 :=
  IsPrimitiveRoot.of_map_of_injective (f:=baseEmbedding) fifthRoot_primitive baseEmbedding.injective
theorem parameter_maps (b : Branch) : baseEmbedding (globalParameter b)=parameter b := by
  cases b <;> rfl

private theorem global_nonsquare (b : Branch) (y : basisField) : y^2≠globalParameter b := by
  intro eq
  exact branch_nonsquare b (baseEmbedding y) (by rw [←map_pow,eq,parameter_maps])
instance (b : Branch) : IsDedekindDomain (Cover (globalParameter b)) :=
  cover_dedekind (parameter_ne_zero (global_nonsquare b))
instance (b : Branch) : Fact (Irreducible (branchPoly (globalParameter b))) :=
  ⟨irreducible_X_pow_sub_C_of_prime (by decide) (global_nonsquare b)⟩

abbrev Global (b : Branch) := Additive (ClassGroup (Cover (globalParameter b)))
def loc (b : Branch) : Global b →+ CurveGroup b :=
  (classMap baseEmbedding (parameter_maps b)).toAdditive
def turnG (b : Branch) := (rotateClass (d:=globalParameter b) globalRoot global_primitive.pow_eq_one).toAdditive
def turnL (b : Branch) := (rotateClass (d:=parameter b) fifthRoot fifthRoot_primitive.pow_eq_one).toAdditive

theorem rotate_localizes (b : Branch) (p : Global b) : loc b (turnG b p)=turnL b (loc b p) :=
  rotate_commutes baseEmbedding (parameter_maps b) _ _ _ _ root_maps p.toMul

/-- The global character field inside the same local field, with its actual branch root. -/
def upper := IntermediateField.adjoin basisField ({z} : Set Ambient)
def globalZ : upper := ⟨z,IntermediateField.subset_adjoin _ _ rfl⟩
def globalBeta (b : Branch) : upper :=
  algebraMap basisField upper (branchScale globalDelta b) * ((1+globalZ)/(1-globalZ))
theorem beta_maps (b : Branch) : (globalBeta b:Ambient)=beta b := by cases b <;> rfl
theorem beta_square (b : Branch) : globalBeta b^2=algebraMap basisField upper (globalParameter b) := by
  apply upper.val.injective
  change (globalBeta b:Ambient)^2=(baseEmbedding (globalParameter b):Ambient)
  rw [beta_maps,parameter_maps,parameter_eq]

abbrev GlobalValues := Additive (FifthClasses upper)
def globalCharacter (b : Branch) : Global b →+ GlobalValues :=
  (signedCharacter (globalBeta b) (beta_square b)).toAdditive
def restrictValues : GlobalValues →+ Values := (fifthMap upper.val.toRingHom).toAdditive

private theorem cancel_three {a d : Values} (eq : (3:ℕ) • a=3 • d) : a=d := by
  have ha := character_exponent a
  have hd := character_exponent d
  calc
    a = (3:ℕ) • a + 3 • a - 5 • a := by abel
    _ = (3:ℕ) • d + 3 • d - 5 • d := by rw [eq,ha,hd]
    _ = d := by abel

theorem localizes_character (b : Branch) (p : Global b) :
    character b (loc b p)=restrictValues (globalCharacter b p) := by
  apply cancel_three
  change (signedCharacter (beta b) (parameter_eq b).symm ((loc b p).toMul))^3 =
    (fifthMap upper.val.toRingHom ((globalCharacter b p).toMul))^3
  rw [←_root_.map_pow (fifthMap upper.val.toRingHom)]
  exact character_map baseEmbedding (parameter_maps b) upper.val.toRingHom rfl
    _ (beta_square b) _ (parameter_eq b).symm (beta_maps b) p.toMul

def step (b : Branch) (p : CurveGroup b) := p-turnL b p
theorem step_kernel (b : Branch) (p : CurveGroup b) : character b (step b p)=0 := by
  apply cancel_three
  change (signedCharacter (beta b) (parameter_eq b).symm ((step b p).toMul))^3 = (1:FifthClasses Ambient)^3
  rw [one_pow]
  exact character_isogeny (beta b) (parameter_eq b).symm fifthRoot fifthRoot_primitive.pow_eq_one p.toMul

private theorem step_injective (b : Branch) : Function.Injective (step b) := by
  intro p q eqn
  have same : rotateClass fifthRoot fifthRoot_primitive.pow_eq_one (p.toMul/q.toMul)=p.toMul/q.toMul := by
    rw [_root_.map_div]
    exact (div_eq_div_iff_div_eq_div.mp (congrArg Additive.toMul eqn)).symm
  exact Additive.toMul.injective (div_eq_one.mp (fixed (branch_nonsquare b) fifthRoot_primitive _ same))

private theorem fourth (b : Branch) (p : CurveGroup b) : step b (step b (step b (step b p))) =
    -turnL b (5 • p)+turnL b (turnL b (5 • p))-turnL b (turnL b (turnL b (5 • p))) := by
  let r := turnL b
  let v := p+r p+r (r p)+r (r (r p))+r (r (r (r p)))
  have period : r (r (r (r (r p))))=p :=
    SeventeenCyclicIdealLift.class_period (parameter b) fifthRoot fifthRoot_primitive p.toMul
  have invariant : r v=v := by simp only [v,map_add,period]; abel
  have orbit : v=0 := Additive.toMul.injective
    (fixed (branch_nonsquare b) fifthRoot_primitive v.toMul (congrArg Additive.toMul invariant))
  change p+r p+r (r p)+r (r (r p))+r (r (r (r p)))=0 at orbit
  simp only [step,map_sub,map_nsmul]
  dsimp [r] at orbit
  linear_combination (norm := abel) orbit

/-- Saturation needs detection only on the global character image. The other
arithmetic input is the global Kummer kernel for one minus rotation. -/
theorem saturated (b : Branch)
    (detect : ∀ p, restrictValues (globalCharacter b p)=0 → globalCharacter b p=0)
    (lift : ∀ p, globalCharacter b p=0 → ∃ w, w-turnG b w=p)
    (m : ℕ) (q : CurveGroup b) (hq : (5^m:ℕ) • q∈Set.range (loc b)) :
    q∈Set.range (loc b) := by
  have once (x : CurveGroup b) (hx : step b x∈Set.range (loc b)) : x∈Set.range (loc b) := by
    obtain ⟨p,hp⟩ := hx
    obtain ⟨w,hw⟩ := lift p (detect p (by rw [←localizes_character,hp,step_kernel]))
    refine ⟨w,step_injective b ?_⟩
    rw [step,←rotate_localizes,←map_sub,hw,hp]
  induction m generalizing q with
  | zero => simpa using hq
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih ((5:ℕ) • q) (by simpa only [pow_succ,mul_smul] using hq)
    apply once q
    apply once (step b q)
    apply once (step b (step b q))
    apply once (step b (step b (step b q)))
    rw [fourth,←hp]
    exact ⟨-turnG b p+turnG b (turnG b p)-turnG b (turnG b (turnG b p)),by
      simp only [map_sub,map_add,map_neg,rotate_localizes]⟩

theorem xi_inverse_root : phi.eval₂ (AdjoinRoot.of phi) xi⁻¹=0 := by
  rw [eval₂_eq_eval_map,map_cyclotomic]
  apply (isRoot_cyclotomic_iff (n:=5)).mpr
  exact (fifthRoot_primitive.map_of_injective (f:=small.subtype) small.subtype_injective).inv

def h : Ambient →+* Ambient := AdjoinRoot.lift (AdjoinRoot.of phi) xi⁻¹ xi_inverse_root
theorem h_xi : h xi=xi⁻¹ := AdjoinRoot.lift_root xi_inverse_root
theorem h_unramified (u : Unramified) : h (AdjoinRoot.of phi u)=AdjoinRoot.of phi u :=
  AdjoinRoot.lift_of xi_inverse_root
def conjugateValue : Values →+ Values := (fifthMap h).toAdditive

/-- A local character coming from the unramified field is fixed by h. -/
theorem unramified_fixed (v : Additive (FifthClasses Unramified)) :
    conjugateValue ((fifthMap (AdjoinRoot.of phi)).toAdditive v) =
      (fifthMap (AdjoinRoot.of phi)).toAdditive v := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (fifthPowers Unramified) v.toMul
  apply Additive.toMul.injective
  change fifthMap h (fifthMap (AdjoinRoot.of phi) v.toMul)=fifthMap (AdjoinRoot.of phi) v.toMul
  rw [←hu]
  apply congrArg (QuotientGroup.mk' (fifthPowers Ambient))
  exact Units.ext (h_unramified _)


/-- A global ratio in the number field, before restriction to the place over five. -/
def unitGenerators : Set GlobalValues := {v | ∃ (u : upperˣ) (m n : ℕ),
    v=Additive.ofMul (QuotientGroup.mk' (fifthPowers upper) u) ∧
    ((u:upper):Ambient)=(1-z^m*xi^n)/(1-(z^m)⁻¹*xi^n) ∧
    1≤m ∧ m≤48 ∧ 1≤n ∧ n≤2}

def unitSpace := AddSubgroup.closure unitGenerators

private theorem generator_negative {v : GlobalValues} (mem : v∈unitGenerators) :
    conjugateValue (restrictValues v) = -restrictValues v := by
  obtain ⟨u,m,n,rfl,hu,_⟩ := mem
  let s := z^m
  let w := xi^n
  have hs : s^97=1 := by rw [show s=z^m from rfl,pow_right_comm,z_primitive.pow_eq_one,one_pow]
  have ns : s≠0 := pow_ne_zero _ (z_primitive.ne_zero (by decide : 97≠0))
  have nw : w≠0 := pow_ne_zero _ ((fifthRoot_primitive.map_of_injective
    (f:=small.subtype) small.subtype_injective).ne_zero (by decide : 5≠0))
  have hz : h z=z := h_unramified _
  have hs' : h s=s := by simp [s,hz]
  have hw : h w=w⁻¹ := by simp [w,h_xi,inv_pow]
  change ((u:upper):Ambient)=(1-s*w)/(1-s⁻¹*w) at hu
  let u' := Units.map upper.val.toMonoidHom u
  have ueq : (u':Ambient)=(1-s*w)/(1-s⁻¹*w) := hu
  have den : 1-s⁻¹*w ≠ 0 := by
    intro eq
    rw [eq,div_zero] at ueq
    exact u'.ne_zero ueq
  have den' := (map_ne_zero h).mpr den
  simp only [map_sub,map_one,map_mul,map_inv₀,hs',hw] at den'
  have hunit : h (u':Ambient)=(1-s*w⁻¹)/(1-s⁻¹*w⁻¹) := by
    rw [ueq,map_div₀,map_sub,map_sub,map_one,map_mul,map_mul,map_inv₀,hs',hw]
  have norm : (u':Ambient)*h (u':Ambient)=(s^78)^5 := by
    rw [hunit,ueq,←pow_mul,show 78*5=97*4+2 by decide,pow_add,pow_mul,hs,one_pow,one_mul]
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero den den')]
    field_simp [ns,nw]
    ring
  apply Additive.toMul.injective
  change (QuotientGroup.mk' (fifthPowers Ambient) (Units.map h.toMonoidHom u')) =
    (QuotientGroup.mk' (fifthPowers Ambient) u')⁻¹
  apply eq_inv_of_mul_eq_one_left
  change QuotientGroup.mk' (fifthPowers Ambient) (Units.map h.toMonoidHom u') *
      QuotientGroup.mk' (fifthPowers Ambient) u' = 1
  rw [←map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Units.mk0 (s^78) (pow_ne_zero _ ns),Units.ext ?_⟩
  exact norm.symm.trans (mul_comm _ _)

theorem unit_negative {v : GlobalValues} (mem : v∈unitSpace) :
    conjugateValue (restrictValues v) = -restrictValues v := by
  change v∈AddSubgroup.closure unitGenerators at mem
  induction mem using AddSubgroup.closure_induction with
  | mem x hx => exact generator_negative hx
  | zero => rw [map_zero,map_zero]; rfl
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]; abel
  | neg x _ hx =>
    change fifthMap h (fifthMap upper.val.toRingHom (x.toMul)⁻¹) =
      (fifthMap upper.val.toRingHom (x.toMul)⁻¹)⁻¹
    change fifthMap h (fifthMap upper.val.toRingHom x.toMul) =
      (fifthMap upper.val.toRingHom x.toMul)⁻¹ at hx
    rw [_root_.map_inv (fifthMap upper.val.toRingHom),_root_.map_inv (fifthMap h),hx]

/-- The final fixed/anti-fixed obstruction on the actual branch groups. -/
theorem excludes_division (b : Branch)
    (unitImage : ∀ p, globalCharacter b p∈unitSpace)
    (detect : ∀ v ∈ unitSpace, restrictValues v=0 → v=0)
    (lift : ∀ p, globalCharacter b p=0 → ∃ w, w-turnG b w=p)
    (m : ℕ) (q : CurveGroup b) (hq : (5^m:ℕ) • q∈Set.range (loc b))
    (positive : conjugateValue (character b q)=character b q) : character b q=0 := by
  obtain ⟨p,rfl⟩ := saturated b (fun p => detect _ (unitImage p)) lift m q hq
  rw [localizes_character] at positive ⊢
  have twice := positive.symm.trans (unit_negative (unitImage p))
  have five := character_exponent (restrictValues (globalCharacter b p))
  let v := restrictValues (globalCharacter b p)
  have zero : v+v=0 := (congrArg (· + v) twice).trans (neg_add_cancel v)
  calc
    v = (v+v)+(v+v)+v := by rw [zero]; abel
    _ = (5:ℕ) • v := by abel
    _ = 0 := five

end
end Proofs.Beal.NinetySevenSaturation
