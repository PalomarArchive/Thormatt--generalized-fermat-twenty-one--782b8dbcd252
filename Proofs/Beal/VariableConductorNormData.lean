module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # Residue characters on circular norms at conductors 55 and 253

For the action ζₚ ↦ ζₚ⁴ fixing ζq, form the orbit product of
1−ζₚ ζq^(j+1). Divide by its conjugate under inversion of ζₚ alone.
At a split prime vary the image of ζq through the first half of its powers.
A left inverse of the resulting power-residue logarithms proves independence
whenever the selected units have these reductions.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorNormData
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev J (q : ℕ) := Fin (q/2)

/-- The orbit product before dividing by the conjugate. -/
def part (p q : ℕ) {A : Type*} [CommRing A] (r t : A) (j : J q) : A :=
  ∏ h : Fin q, (1-r^(4^h.val%p)*t^(j.val+1))

def value (p q : ℕ) {L : Type*} [Field L] (r t : L) (i j : J q) : L :=
  part p q r (t^(i.val+1)) j / part p q r⁻¹ (t^(i.val+1)) j

/-- Finite witnesses for the two roots, characters and left inverse. -/
structure Certificate (p q ℓ : ℕ) [Fact ℓ.Prime] where
  r : ZMod ℓ
  t : ZMod ℓ
  log : J q → J q → ZMod q
  dual : J q → J q → ZMod q
  rp : r^p = 1
  rn : r ≠ 1
  tq : t^q = 1
  tn : t ≠ 1
  exponent : q*((ℓ-1)/q) = ℓ-1
  den : ∀ i j : J q, part p q r⁻¹ (t^(i.val+1)) j ≠ 0
  character : ∀ i j, value p q r t i j ^ ((ℓ-1)/q) = t^(log i j).val
  left : ∀ i j, ∑ k, dual i k * log k j = if i=j then 1 else 0

variable {p q ℓ : ℕ} [hl : Fact ℓ.Prime] (C : Certificate p q ℓ)

theorem Certificate.r_primitive [Fact p.Prime] : IsPrimitiveRoot C.r p :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime C.rp C.rn)

theorem Certificate.t_primitive [Fact q.Prime] : IsPrimitiveRoot C.t q :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime C.tq C.tn)

theorem Certificate.t_power [hq : Fact q.Prime] (i : J q) :
    IsPrimitiveRoot (C.t^(i.val+1)) q := by
  apply C.t_primitive.pow_of_coprime
  exact (hq.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega)
    (by have := i.isLt; omega))).symm

theorem Certificate.eq_value (i j : J q) {x : ZMod ℓ}
    (h : x * part p q C.r⁻¹ (C.t^(i.val+1)) j = part p q C.r (C.t^(i.val+1)) j) :
    x = value p q C.r C.t i j :=
  (eq_div_iff (C.den i j)).mpr h

variable [hq : Fact q.Prime]

private theorem zero_row (e : J q → ZMod q) (i : J q) {y : ZMod ℓ}
    (he : ∏ j, value p q C.r C.t i j ^ (e j).val = y^q) :
    ∑ j, C.log i j * e j = 0 := by
  let n := ∑ j, (C.log i j).val * (e j).val
  have eq : C.t^n = y^(ℓ-1) := by
    calc
      C.t^n = ∏ j, (C.t^(C.log i j).val)^(e j).val := by
        simp only [n,Finset.prod_pow_eq_pow_sum,←pow_mul]
      _ = (∏ j, value p q C.r C.t i j ^ (e j).val)^((ℓ-1)/q) := by
        rw [←Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro j _
        rw [pow_right_comm _ (e j).val,C.character]
      _ = y^(ℓ-1) := by rw [he,←pow_mul,C.exponent]
  have ny : y ≠ 0 := by
    intro h
    have ne := pow_ne_zero n (C.t_primitive.ne_zero hq.out.ne_zero)
    rw [eq,h,zero_pow (Nat.sub_ne_zero_of_lt hl.out.one_lt)] at ne
    exact ne rfl
  have dvd := C.t_primitive.dvd_of_pow_eq_one n (eq.trans (ZMod.pow_card_sub_one_eq_one ny))
  simpa only [n,Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_zero_iff n q).mpr dvd

/-- If the product in each row is a q-th power then every exponent vanishes. -/
theorem Certificate.independent (e : J q → ZMod q)
    (he : ∀ i, ∃ y : ZMod ℓ, ∏ j, value p q C.r C.t i j ^ (e j).val = y^q) : e = 0 := by
  have vanish (i : J q) : ∑ j, C.log i j * e j = 0 := by
    obtain ⟨y,hy⟩ := he i
    exact zero_row C e i hy
  funext i
  calc
    e i = ∑ j, (if i=j then (1:ZMod q) else 0) * e j := by simp
    _ = ∑ j, (∑ k, C.dual i k * C.log k j) * e j := by simp_rw [C.left]
    _ = ∑ k, C.dual i k * (∑ j, C.log k j * e j) := by
      simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [vanish]

variable {A : Type*} [CommRing A]

theorem Certificate.unit_independent (red : J q → A →+* ZMod ℓ) (u : J q → Aˣ)
    (hu : ∀ i j, red i (u j : A) = value p q C.r C.t i j) (e : J q → ZMod q)
    (he : ∃ y : Aˣ, ∏ j, u j ^ (e j).val = y^q) : e = 0 := by
  obtain ⟨y,hy⟩ := he
  apply C.independent e
  intro i
  refine ⟨red i (y:A),?_⟩
  simpa only [Units.coe_prod,Units.val_pow_eq_pow_val,map_prod,map_pow,hu] using
    congrArg (fun v : Aˣ => red i (v:A)) hy

/-- It suffices to specify the two roots and the orbit products in the source ring. -/
theorem Certificate.norm_independent (red : J q → A →+* ZMod ℓ) (u : J q → Aˣ)
    {x x' z : A} (hx : x*x'=1) (hr : ∀ i, red i x = C.r)
    (ht : ∀ i, red i z = C.t^(i.val+1))
    (hu : ∀ j, (u j : A) * part p q x' z j = part p q x z j)
    (e : J q → ZMod q) (he : ∃ y : Aˣ, ∏ j, u j ^ (e j).val = y^q) : e = 0 := by
  apply C.unit_independent red u _ e he
  intro i j
  have inv : red i x' = C.r⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [←hr i,←map_mul,hx,map_one]
  apply C.eq_value i j
  simpa only [part,map_mul,map_prod,map_sub,map_one,map_pow,inv,hr,ht] using
    congrArg (red i) (hu j)

scoped instance : Fact (Nat.Prime 5) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 23) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 331) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 1013) := ⟨by decide⟩

theorem tau11 : IsPrimitiveRoot (4 : ZMod 11) 5 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))

def cert11 : Certificate 11 5 331 where
  r := 293
  t := 323
  log := ![![2,3],![3,3]]
  dual := ![![4,1],![1,1]]
  rp := by decide
  rn := by decide
  tq := by decide
  tn := by decide
  exponent := by decide
  den := by decide +kernel
  character := by decide +kernel
  left := by decide +kernel

theorem tau23 : IsPrimitiveRoot (4 : ZMod 23) 11 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))

def cert23 : Certificate 23 11 1013 where
  r := 223
  t := 552
  log := ![![1,6,7,10,0],![6,10,0,4,10],![7,0,5,1,10],![10,4,1,0,5],![0,10,10,5,7]]
  dual := ![![1,0,9,8,5],![0,8,6,2,10],![9,6,0,1,8],![8,2,1,5,0],![5,10,8,0,9]]
  rp := by decide
  rn := by decide
  tq := by decide
  tn := by decide
  exponent := by decide
  den := by decide +kernel
  character := by decide +kernel
  left := by decide +kernel

#print axioms Certificate.r_primitive
#print axioms Certificate.t_primitive
#print axioms Certificate.t_power
#print axioms Certificate.eq_value
#print axioms Certificate.independent
#print axioms Certificate.unit_independent
#print axioms Certificate.norm_independent
#print axioms tau11
#print axioms cert11
#print axioms tau23
#print axioms cert23

end
end Proofs.Beal.VariableConductorNormData
