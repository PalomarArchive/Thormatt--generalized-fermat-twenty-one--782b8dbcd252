module

public import Proofs.Beal.VariableOrbitCoordinates
import Mathlib.Tactic

/-! # Conductors, primitive values and parity in rectangular coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitConductor
open DirichletCharacter ZMod VariableOrbitCoordinates
open VariableOrbitZeta (Character)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {N p q m : ℕ} [NeZero N] (T : Table N p q m) {x : ℂ} (hx : IsPrimitiveRoot x m)

private def swap : Table N q p m :=
  ⟨T.hq,T.hp,T.neq.symm,T.hN.trans (mul_comm _ _),T.hm,T.right,T.left⟩

theorem through_left (χ : Character N) :
    χ.conductor ∣ p ↔ χ T.right.g=1 := by
  rw [←mem_conductorSet_iff_conductor_dvd χ (dvd_left T),mem_conductorSet_iff]
  constructor
  · rintro ⟨h,ψ,rfl⟩
    rw [changeLevel_eq_cast_of_dvd,ZMod.cast_eq_val,T.right.other,map_one]
  · intro h
    apply (factorsThrough_iff_ker_unitsMap (dvd_left T)).mpr
    intro u hu
    apply Units.ext
    have reduced := congrArg (fun v : (ZMod p)ˣ => (v:ZMod p)) (MonoidHom.mem_ker.mp hu)
    change _ = (1 : ZMod p) at reduced
    rw [ZMod.unitsMap_val,ZMod.cast_eq_val] at reduced
    change χ u=1
    rw [decompose T χ u,T.left.neutral _ reduced,pow_zero,h,one_pow,one_mul]

private theorem active (A : Axis N p q m) (hm : 0<m) (hp : p.Prime) (i : Fin (p-1))
    (hx : IsPrimitiveRoot x m) : (x^A.s)^i.val=1 ↔ i.val=0 := by
  rw [←pow_zero (x^A.s)]
  exact ⟨(hx.pow hm A.period).pow_inj i.isLt (Nat.sub_pos_of_lt hp.one_lt),
    fun h => congrArg _ h⟩

theorem conductor_eq (χ : Character N) :
    χ.conductor = level p q (parameter T hx χ).1.val (parameter T hx χ).2.val := by
  have a : χ.conductor ∣ p ↔ (parameter T hx χ).2.val=0 := by
    rw [through_left T,←(generator_values T hx χ).2]
    exact active T.right T.hm T.hq _ hx
  have b : χ.conductor ∣ q ↔ (parameter T hx χ).1.val=0 := by
    rw [through_left (swap T)]
    change χ T.left.g=1 ↔ _
    rw [←(generator_values T hx χ).1]
    exact active T.left T.hm T.hp _ hx
  simp only [level,←a,←b]
  have np := (Nat.prime_dvd_prime_iff_eq T.hp T.hq).not.mpr T.neq
  have nq := (Nat.prime_dvd_prime_iff_eq T.hq T.hp).not.mpr T.neq.symm
  rcases VariableOrbitCorrection.divisors T.hN T.hp T.hq χ.conductor_dvd_level with h|h|h|h
  · simp [h]
  · simp [h,np]
  · simp [h,nq]
  · have n₁ : ¬N ∣ p := fun bad => nq ((dvd_right T).trans bad)
    have n₂ : ¬N ∣ q := fun bad => np ((dvd_left T).trans bad)
    rw [h,ite_eq_right n₂,ite_eq_right n₁,T.hN]

private theorem reduce_lift {d a : ℕ} (hd : d ∣ N) (ha : a.Coprime d) :
    ((lift T a:ZMod N).val:ZMod d) = a := by
  rcases VariableOrbitCorrection.divisors T.hN T.hp T.hq hd with h|h|h|h <;> subst d
  · exact Subsingleton.elim _ _
  · exact lift_left T ha
  · exact lift_right T ha
  · rw [natCast_zmod_val,lift_eq T ha]

/-- The same product of the two lifted generators reduces to `a` at every
conductor on which `a` is a unit. This includes the proper conductors. -/
theorem primitive_value (χ : Character N) {a : ℕ} (ha : a.Coprime χ.conductor) :
    χ.primitiveCharacter (a:ZMod χ.conductor) =
      x^exponent T (parameter T hx χ).1.val (parameter T hx χ).2.val a := by
  have val := χ.primitiveCharacter.changeLevel_eq_cast_of_dvd χ.conductor_dvd_level (lift T a)
  rw [χ.changeLevel_primitiveCharacter,ZMod.cast_eq_val,reduce_lift T χ.conductor_dvd_level ha] at val
  rw [←val,VariableOrbitCoordinates.lift,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
    map_mul,map_pow,map_pow,←(generator_values T hx χ).1,←(generator_values T hx χ).2,
    exponent,←pow_eq_pow_mod _ hx.pow_eq_one,pow_add,pow_mul x,pow_mul x,
    pow_mul x,pow_mul x]

private theorem half (A : Axis N p q m) (hm : 0<m) (hx : IsPrimitiveRoot x m) (i : ℕ) :
    ((x^A.s)^i)^A.log (-1:ZMod N).val = (-1:ℂ)^i := by
  have e := (hx.pow hm A.minus).eq_neg_one_of_two_right
  rw [←e]
  simp only [←pow_mul]
  congr 1
  ring

theorem sign (χ : Character N) :
    χ (-1) = (-1:ℂ)^((parameter T hx χ).1.val+(parameter T hx χ).2.val) := by
  have eq := decompose T χ (-1)
  rw [Units.val_neg,Units.val_one,←(generator_values T hx χ).1,←(generator_values T hx χ).2,
    half T.left T.hm hx,half T.right T.hm hx,←pow_add] at eq
  exact eq

theorem odd_iff (χ : Character N) :
    χ.Odd ↔ ((parameter T hx χ).1.val+(parameter T hx χ).2.val)%2=1 := by
  rw [DirichletCharacter.Odd,sign T hx,neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1:ℂ) ≠ 1),
    Nat.odd_iff]

theorem even_iff (χ : Character N) :
    χ.Even ↔ ((parameter T hx χ).1.val+(parameter T hx χ).2.val)%2=0 := by
  rw [DirichletCharacter.Even,sign T hx,neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1),
    Nat.even_iff]

#print axioms conductor_eq
#print axioms primitive_value
#print axioms odd_iff
#print axioms even_iff

end
end Proofs.Beal.VariableOrbitConductor
