module

public import Proofs.Beal.VariableSplitSymbolTorsionLift
public import Proofs.Beal.VariableSplitSymbolFiveChange
import Mathlib.Tactic

/-! # Descent of a corrected cochain to the underlying argument

We work in Z/q², using the injective additive map u ↦ q u from Z/q.
Write D for the expression on the base after subtracting the ordinary
boundary terms. The only root-dependent term left is L ∧ r, where r
lifts the torsion coordinate and L is the chosen Kummer digit. The
first-digit equality makes division by q possible. The change-of-roots
law makes the result independent of the lifted entries.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolCorrected
open VariableSplitSymbolCochain VariableSplitSymbolProduct
open VariableSplitSymbolTorsionLift VariableSplitSymbolChange
open VariableSplitSymbolSwap VariableSplitFiltrationStep
open VariableSplitCocycle (alternating)
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [Fact q.Prime]

theorem up_zero : up (0 : ZMod q) = 0 := by simp [up]

theorem up_sub (x y : ZMod q) : up (x-y) = up x - up y := by
  rw [eq_sub_iff_add_eq,←up_add,sub_add_cancel]

theorem red_up (x : ZMod q) : red (up x) = 0 := by
  rw [up,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

/-- Base functions together with a specific Kummer automorphism.
The reduction of L must be the character realized by g. -/
structure Inputs (q : ℕ) [Fact q.Prime] (K Ω : Type*) [Field K] [Field Ω]
    [Algebra K Ω] where
  ζ : K
  prim : IsPrimitiveRoot ζ q
  R : K → ZMod q
  add : Character R
  normal : R ζ = 1
  r : Ω → ZMod (q^2)
  lift : Lift R r
  L : K → ZMod (q^2)
  linear : Character L
  D : K → ZMod (q^2)
  first : ∀ {x : K}, x ≠ 0 → 1-x ≠ 0 →
    red (D x) = red (L x) * R (1-x) - red (L (1-x)) * R x
  g : Gal(Ω/K)
  act : ∀ {x : K} {a : Ω}, x ≠ 0 → a^q = algebraMap K Ω x →
    g a = (algebraMap K Ω ζ)^(red (L x)).val * a

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (u : Inputs q K Ω)

namespace Inputs
variable {x : K} {a b c a' b' c' : Ω}

abbrev ξ := algebraMap K Ω u.ζ

def det (x : K) (a b : Ω) := u.L x * u.r b - u.L (1-x) * u.r a

def value (x : K) (d : Data q Gal(Ω/K) u.ξ a b c) :=
  up (C d u.g) + u.D x - u.det x a b

private theorem on_power (n : ℕ) : u.R (u.ζ^n) = n := by
  induction n with
  | zero => rw [pow_zero,Character.one u.add,Nat.cast_zero]
  | succ n ih =>
    have nz := u.prim.ne_zero (NeZero.ne q)
    rw [pow_succ,u.add (pow_ne_zero _ nz) nz,ih,u.normal,Nat.cast_succ]

theorem shift (i : ZMod q) (ha : Rad q K a) :
    u.r (u.ξ^i.val*a) = up i + u.r a := by
  have nz := pow_ne_zero i.val (u.prim.ne_zero (NeZero.ne q))
  have rd : Rad q K (algebraMap K Ω (u.ζ^i.val)) :=
    ⟨_,pow_ne_zero q nz,(map_pow (algebraMap K Ω) _ _).symm⟩
  rw [ξ,←map_pow,u.lift.mul rd ha,u.lift.base nz,u.on_power,ZMod.natCast_zmod_val]

theorem roots (d : Data q Gal(Ω/K) u.ξ a b c) (ha : a^q = algebraMap K Ω x) :
    x ≠ 0 ∧ 1-x ≠ 0 ∧ b^q = algebraMap K Ω (1-x) := by
  have hb : b^q = algebraMap K Ω (1-x) := by rw [d.pair,ha,map_sub,map_one]
  exact ⟨fun e => pow_ne_zero q d.a (by rw [ha,e,map_zero]),
    fun e => pow_ne_zero q d.b (by rw [hb,e,map_zero]),hb⟩

theorem divisible (d : Data q Gal(Ω/K) u.ξ a b c) (ha : a^q = algebraMap K Ω x) :
    red (u.value x d) = 0 := by
  obtain ⟨nx,ny,hb⟩ := u.roots d ha
  rw [value,det,map_sub,map_add,red_up,zero_add,map_sub,map_mul,map_mul,
    u.lift.reduce nx ha,u.lift.reduce ny hb,u.first nx ny,sub_self]

theorem independent (d : Data q Gal(Ω/K) u.ξ a b c) (e : Data q Gal(Ω/K) u.ξ a' b' c')
    (ha : a^q = algebraMap K Ω x) (ha' : (a')^q = algebraMap K Ω x) :
    u.value x e = u.value x d := by
  obtain ⟨nx,ny,hb⟩ := u.roots d ha
  have mx : d.m u.g = red (u.L x) := unique d.prim
    (mul_right_cancel₀ d.a ((d.m_spec u.g).symm.trans (u.act nx ha)))
  have my : d.n u.g = red (u.L (1-x)) := unique d.prim
    (mul_right_cancel₀ d.b ((d.n_spec u.g).symm.trans (u.act ny hb)))
  have ax : (a'/a)^q = 1 := by rw [div_pow,ha',←ha,div_self (pow_ne_zero _ d.a)]
  have by' : (b'/b)^q = 1 := by
    rw [div_pow,e.pair,ha',←ha,←d.pair,div_self (pow_ne_zero _ d.b)]
  let i := digit d.prim ax
  let j := digit d.prim by'
  have eq₁ : a' = u.ξ^i.val*a := (div_eq_iff d.a).mp (digit_spec d.prim ax)
  have eq₂ : b' = u.ξ^j.val*b := (div_eq_iff d.b).mp (digit_spec d.prim by')
  clear_value i j
  subst a' b'
  have diff : C e u.g = C d u.g + j * red (u.L x) - i * red (u.L (1-x)) := by
    rw [C,C,alternating,alternating,change_c d i j e,change_m d i j e,change_n d i j e,mx,my]
    ring
  rw [value,value,det,det,u.shift i ⟨_,nx,ha⟩,u.shift j ⟨_,ny,hb⟩,diff,
    up_sub,up_add,←up_mul,←up_mul]
  ring

/-- The graph of the corrected base function. -/
def Models (f : K → ZMod q) : Prop := f 0 = 0 ∧ f 1 = 0 ∧
  ∀ {x : K} {a b c : Ω} (d : Data q Gal(Ω/K) u.ξ a b c),
    a^q = algebraMap K Ω x → up (f x) = u.value x d

theorem model [IsAlgClosed Ω] : ∃ f : K → ZMod q, u.Models f := by
  classical
  have all (x : K) : ∃ z : ZMod q, (x = 0 ∨ x = 1 → z = 0) ∧
      ∀ {a b c : Ω} (d : Data q Gal(Ω/K) u.ξ a b c), a^q = algebraMap K Ω x →
        up z = u.value x d := by
    by_cases bad : x = 0 ∨ x = 1
    · refine ⟨0,fun _ => rfl,?_⟩
      intro a b c d ha
      obtain ⟨nx,ny,_⟩ := u.roots d ha
      exact (bad.elim nx (fun h => ny (by rw [h,sub_self]))).elim
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω x) (NeZero.pos q)
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (1-a^q) (NeZero.pos q)
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (G q u.ξ a / G q u.ξ 1) (NeZero.pos q)
    have na : a ≠ 0 := by
      intro h
      rw [h,zero_pow (NeZero.ne q)] at ha
      exact bad (.inl ((algebraMap K Ω).map_eq_zero_iff.mp ha.symm))
    have nb : b ≠ 0 := by
      intro h
      rw [h,zero_pow (NeZero.ne q),ha] at hb
      exact bad (.inr ((algebraMap K Ω).injective ((sub_eq_zero.mp hb.symm).symm.trans
        (map_one _).symm)))
    have d : Data q Gal(Ω/K) u.ξ a b c :=
      ⟨u.prim.map_of_injective (algebraMap K Ω).injective,fun g => g.commutes _,na,nb,hb,
        fun g => by rw [ha]; exact g.commutes x,hc⟩
    obtain ⟨z,ez⟩ := up_of_red (u.divisible d ha)
    exact ⟨z,fun h => (bad h).elim,fun e he => ez.trans (u.independent d e ha he).symm⟩
  choose f hf using all
  exact ⟨f,(hf 0).1 (.inl rfl),(hf 1).1 (.inr rfl),fun d ha => (hf _).2 d ha⟩

end Inputs

#print axioms Inputs.independent
#print axioms Inputs.model
end
end Proofs.Beal.VariableSplitSymbolCorrected
