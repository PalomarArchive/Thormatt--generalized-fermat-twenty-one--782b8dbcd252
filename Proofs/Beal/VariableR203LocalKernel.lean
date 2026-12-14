module

public import Proofs.Beal.VariableR203LocalLog
public import Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # The simultaneous local kernel of the relative units at conductor 203

Only the part inverted by the involution on the seventh root is tested.
The two real units of conductor 7 alone reduce to constants. Projection
by the involution removes these directions, as well as torsion.
-/

@[expose] public section
namespace Proofs.Beal.VariableR203LocalKernel
open NumberField hiding place
open VariableR203OrbitUnits VariableR203LocalLog
open VariableR203LocalMap (Flat)
open VariableR203LocalRank (test kernel)
open VariableCover (PowerClasses)
open VariableDetection (relativeClass relative asUnit)
open VariableKernel (classes_exponent)

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 250000

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def act (j : E ≃+* E) : U →* U :=
  Units.map (RingOfIntegers.mapRingEquiv j).toMonoidHom

def rel (j : E ≃+* E) : U →* U := MonoidHom.id _ / act j

theorem rel_val (j : E ≃+* E) (u : U) : ((rel j u : O) : E) = (u:E) / j (u:E) := by
  rw [←VariableDetection.relative_val]
  rfl

theorem rel_class (j : E ≃+* E) (u : U) :
    relativeClass 29 j u = VariableExclusion.powerClass 29 (asUnit E (rel j u)) := rfl

variable (j : E ≃+* E) (hj : j generator = generator^146)

include hj in
private theorem action_gen : RingOfIntegers.mapRingEquiv j gen = gen^146 := by
  apply RingOfIntegers.coe_injective (K:=E)
  exact hj

include hj in
private theorem torsion : (rel j torsionGen)^29 = rel j torsionGen := by
  have h : (rel j torsionGen)^7 = 1 := by
    change (torsionGen / act j torsionGen)^7 = 1
    rw [div_pow,div_eq_one]
    apply Units.ext
    change gen^7 = (RingOfIntegers.mapRingEquiv j gen)^7
    rw [action_gen j hj,←pow_mul,pow_eq_pow_mod (146*7) primitive.pow_eq_one]
  rw [show 29=7*4+1 by decide,pow_succ,pow_mul,h,one_pow,one_mul]

private theorem turn (i : H) : place (i+42) = place i * 57 := by
  rw [place_add,show place 42=57 by decide]

private theorem swap (i : H) :
    (gen^146)^(place i).val = gen^(-place (i+42)).val ∧
    (gen^146)^(-place i).val = gen^(place (i+42)).val := by
  have h (a : Conductor) : (gen^146)^a.val = gen^(146*a).val := by
    rw [←pow_mul,ZMod.val_mul,pow_eq_pow_mod (146*a.val) primitive.pow_eq_one]
    rfl
  rw [h,h,turn,show (146 : Conductor) = -57 by decide]
  simp only [neg_mul,mul_neg,neg_neg,mul_comm,and_self]

include hj in
private theorem action_real (i : H) :
    act j (realFactor i) = realFactor (i+42) := by
  apply Units.ext
  change RingOfIntegers.mapRingEquiv j (realFactor i : O) = _
  simp only [realFactor, Units.val_mul,factor_val,map_mul,map_one,map_pow,map_add,map_sub,
    action_gen j hj,(swap i).1,(swap i).2]
  exact mul_comm _ _

private theorem correction (i : H) :
    realFactor i * basic (i+42) = realFactor (i+42) * basic i := by
  have h7 (a : Conductor) : (gen^a.val)^7 = gen^(a*7).val := by
    rw [←pow_mul,ZMod.val_mul,pow_eq_pow_mod (a.val*7) primitive.pow_eq_one]
    rfl
  have h29 (a : Conductor) : (gen^a.val)^29 = gen^(a*29).val := by
    rw [←pow_mul,ZMod.val_mul,pow_eq_pow_mod (a.val*29) primitive.pow_eq_one]
    rfl
  have h58 (a : Conductor) : (gen^a.val)^58 = (gen^(a*29).val)^2 := by
    rw [←h29,←pow_mul (gen^a.val)]
  have x : place (i+42)*7 = -(place i*7) := by
    rw [turn,mul_assoc,show (57:Conductor)*7= -7 by decide,mul_neg]
  have y : place (i+42)*29 = place i*29 := by
    rw [turn,mul_assoc,show (57:Conductor)*29=29 by decide]
  apply Units.ext
  have first_val (a : Conductor) (h : a.val.Coprime 203) :
      (first a h : O) = 1-gen^a.val := rfl
  simp only [realFactor, basic, Units.val_mul,factor_val,first_val,h7,h29,h58,neg_mul,x,y,neg_neg]
  have eq (a b c d r s t u : O) :
      (a*r*s)*(b*t*u)*(c*d) = (c*t*s)*(d*r*u)*(a*b) := by ring
  exact eq _ _ _ _ _ _ _ _

include hj in
private theorem rel_real (i : H) :
    rel j (realFactor i) = basic i / basic (i+42) := by
  change realFactor i / act j (realFactor i) = _
  rw [action_real j hj, div_eq_div_iff_mul_eq_mul, correction,mul_comm (basic i)]

private def Vanish (x : H → F) : Prop := ∀ k, ∑ i, x i * test (i+k)=0

include hj in
private theorem vanishes (x : H → F) (h : ∀ k, digit k (rel j (realWord x))=1) :
    Vanish x := by
  intro k
  have e := congrArg Multiplicative.toAdd (h k)
  simp only [realWord,map_prod,map_pow,rel_real j hj,digit_test,
    toAdd_prod,toAdd_pow,toAdd_one,toAdd_ofAdd,
    nsmul_eq_mul,ZMod.natCast_zmod_val] at e
  exact e

include hj in
private theorem word_zero (x : H → F) (h : Vanish x) (c : x 0 = x 42) :
    relativeClass 29 j (realWord x) = 1 := by
  have fixed : act j (realWord x) = realWord x := by
    rw [realWord,map_prod]
    apply Fintype.prod_equiv (Equiv.addRight 42)
    intro i
    change act j (realFactor i ^ (x i).val) = realFactor (i+42) ^ (x (i+42)).val
    rw [map_pow,action_real j hj,kernel x h c i]
  have eq : rel j (realWord x) = 1 := div_eq_one.mpr fixed.symm
  rw [rel_class,eq,map_one,map_one]

private theorem subtract {x z : H → F} (hx : Vanish x) (hz : Vanish z) (t : F) :
    Vanish (fun i => x i-t*z i) := by
  intro k
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,hx k,hz k,mul_zero,sub_zero]

private theorem sub_power (a : PowerClasses 29 E) (x z t : F) :
    a^(x-t*z).val = a^x.val / (a^z.val)^t.val := by
  rw [eq_div_iff_mul_eq',←pow_mul,mul_comm z.val,pow_eq_pow_mod (t.val*z.val) (classes_exponent a),
    ←ZMod.val_mul,←pow_add,pow_eq_pow_mod _ (classes_exponent a),←ZMod.val_add,sub_add_cancel]

private theorem sub_word (x z : H → F) (t : F) :
    relativeClass 29 j (realWord fun i => x i-t*z i) =
      relativeClass 29 j (realWord x) / relativeClass 29 j (realWord z)^t.val := by
  simp only [realWord,map_prod,map_pow,sub_power]
  have aux {G : Type} [CommGroup G] (f g : H → G) (n : ℕ) :
      ∏ i, f i / (g i)^n = (∏ i, f i)/(∏ i, g i)^n := by
    rw [Finset.prod_div_distrib,Finset.prod_pow]
  exact aux (fun i => relativeClass 29 j (realFactor i) ^ (x i).val)
    (fun i => relativeClass 29 j (realFactor i) ^ (z i).val) t.val

include hj in
private theorem real_line :
    ∃ g : PowerClasses 29 E, ∀ x : H → F, Vanish x →
      ∃ n : ℕ, n < 29 ∧ relativeClass 29 j (realWord x) = g^n := by
  by_cases hn : ∃ z : H → F, Vanish z ∧ z 0 ≠ z 42
  · obtain ⟨z,hz,nz⟩ := hn
    refine ⟨relativeClass 29 j (realWord z),?_⟩
    intro x hx
    let t := (x 0-x 42)/(z 0-z 42)
    refine ⟨t.val,ZMod.val_lt t,?_⟩
    have e : x 0-t*z 0 = x 42-t*z 42 := by
      have m : t*(z 0-z 42)=x 0-x 42 := div_mul_cancel₀ _ (sub_ne_zero.mpr nz)
      linear_combination -m
    have h := word_zero j hj _ (subtract hx hz t) e
    rwa [sub_word,div_eq_one] at h
  · refine ⟨1,?_⟩
    intro x hx
    exact ⟨0,by decide,(word_zero j hj x hx (by
      by_contra h
      exact hn ⟨x,hx,h⟩)).trans (pow_zero _).symm⟩

private theorem split (u : U) :
    ∃ (x : H → F) (n : ℕ) (w : U), u = torsionGen ^ n * realWord x * w^29 := by
  obtain ⟨x,w,rfl⟩ := representatives u
  let masked : H → F := fun i => if i=0 then 0 else x i
  refine ⟨masked,(x 0).val,w,congrArg (· * w^29) ?_⟩
  calc
    basisWord x = ∏ i : H, (if i = 0 then torsionGen^(x 0).val else 1) *
        (realFactor i)^(masked i).val := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases eq : i = 0 <;> simp [basisUnit, masked, eq]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [realWord]

include hj in
private theorem strip (u : U) :
    ∃ (x : H → F) (v : U), rel j u = rel j (realWord x) * v^29 := by
  obtain ⟨x,n,w,rfl⟩ := split u
  refine ⟨x,(rel j torsionGen)^n * rel j w,?_⟩
  rw [map_mul,map_mul,map_pow,map_pow,mul_pow,pow_right_comm,torsion j hj]
  rw [mul_assoc,mul_left_comm]

include hj in
/-- The simultaneous relative kernel has at most 29 power classes. -/
theorem line :
    ∃ g : PowerClasses 29 E, ∀ u : U, Flat (rel j u : O) →
      ∃ k : ℕ, k < 29 ∧ relativeClass 29 j u = g^k := by
  obtain ⟨g,hg⟩ := real_line j hj
  refine ⟨g,?_⟩
  intro u hu
  obtain ⟨x,v,e⟩ := strip j hj u
  have hx : Vanish x := by
    apply vanishes j hj
    intro k
    have h := flat k (rel j u) hu
    rwa [e,map_mul,digit_power,mul_one] at h
  obtain ⟨k,hk,he⟩ := hg x hx
  refine ⟨k,hk,?_⟩
  rw [←he,rel_class,rel_class,e,map_mul,map_mul,map_pow,map_pow,classes_exponent]
  exact mul_one (VariableExclusion.powerClass 29 (asUnit E (rel j (realWord x))))

#print axioms rel_val
#print axioms rel_class
#print axioms line
end
end Proofs.Beal.VariableR203LocalKernel
