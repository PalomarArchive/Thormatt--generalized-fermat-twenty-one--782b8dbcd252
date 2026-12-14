module

public import Proofs.Beal.VariableSplitSymbolAbsolute
public import Proofs.Beal.VariableSplitSymbolCochain
public import Proofs.Beal.VariableSplitFiltrationStep
import Mathlib.Tactic

/-! # Lifting an additive torsion coordinate by a second radical

Let t realize R on the first radicals, and choose a primitive q²-th root
ρ above ξ. For a first radical x take any q-th root y of x. Then t(y)/y
is a q²-th root of unity. Its exponent against ρ is independent of y,
additive in x and reduces to R on the q-th power of x.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolTorsionLift
open VariableSplitSymbolCochain VariableSplitFiltrationStep
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [Fact q.Prime]

def red : ZMod (q^2) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)

def up (x : ZMod q) : ZMod (q^2) := q * (x.val : ZMod (q^2))

theorem red_val (x : ZMod (q^2)) : red x = (x.val : ZMod q) :=
  ZMod.cast_eq_val x

theorem up_red (x : ZMod (q^2)) : up (red x) = q * x := by
  rw [up,red_val,ZMod.val_natCast]
  have h := congrArg (Nat.cast : ℕ → ZMod (q^2)) (Nat.mod_add_div x.val q)
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at h
  conv_rhs => rw [←h,mul_add,←mul_assoc,←sq,←Nat.cast_pow,ZMod.natCast_self,zero_mul,add_zero]

theorem up_add (x y : ZMod q) : up (x+y) = up x + up y := by
  have i (z : ZMod q) : red (q:=q) (z.val : ZMod (q^2)) = z := by
    rw [map_natCast,ZMod.natCast_zmod_val]
  rw [←i x,←i y,←map_add,up_red,up_red,up_red,mul_add]

theorem up_mul (x : ZMod q) (y : ZMod (q^2)) : up x * y = up (x * red y) := by
  have h : red (q:=q) (x.val : ZMod (q^2)) = x := by
    rw [map_natCast,ZMod.natCast_zmod_val]
  rw [←h,←map_mul,up_red,up_red,mul_assoc]

theorem up_injective : Function.Injective (up (q:=q)) := by
  have hv (x : ZMod q) : (up x).val = q*x.val := by
    rw [up,←Nat.cast_mul,ZMod.val_natCast_of_lt]
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos q)
  intro a b h
  apply ZMod.val_injective
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos q)
  rw [←hv,←hv,h]

theorem up_of_red {x : ZMod (q^2)} (h : red x = 0) : ∃ y : ZMod q, up y = x := by
  rw [red_val,ZMod.natCast_eq_zero_iff] at h
  obtain ⟨a,ha⟩ := h
  exact ⟨red (q:=q) (a : ZMod (q^2)),by rw [up_red,←Nat.cast_mul,←ha,ZMod.natCast_zmod_val]⟩

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- A first radical is always nonzero. -/
def Rad (q : ℕ) (K : Type*) [Field K] [Algebra K Ω] (x : Ω) : Prop :=
  ∃ a : K, a ≠ 0 ∧ x^q = algebraMap K Ω a

structure Lift (R : K → ZMod q) (r : Ω → ZMod (q^2)) : Prop where
  mul : ∀ {x y : Ω}, Rad q K x → Rad q K y → r (x*y) = r x + r y
  reduce : ∀ {x : Ω} {a : K}, a ≠ 0 → x^q = algebraMap K Ω a → red (r x) = R a
  base : ∀ {a : K}, a ≠ 0 → r (algebraMap K Ω a) = up (R a)

variable {x y : Ω}

omit [Fact q.Prime] in
theorem Rad.mul (hx : Rad q K x) (hy : Rad q K y) : Rad q K (x*y) := by
  obtain ⟨a,na,ha⟩ := hx
  obtain ⟨b,nb,hb⟩ := hy
  exact ⟨a*b,mul_ne_zero na nb,by rw [mul_pow,ha,hb,map_mul]⟩

omit [Fact q.Prime] in
theorem Rad.div (hx : Rad q K x) (hy : Rad q K y) : Rad q K (x/y) := by
  obtain ⟨a,na,ha⟩ := hx
  obtain ⟨b,nb,hb⟩ := hy
  exact ⟨a/b,div_ne_zero na nb,by rw [div_pow,ha,hb,map_div₀]⟩

theorem Rad.ne (hx : Rad q K x) : x ≠ 0 := by
  obtain ⟨a,na,ha⟩ := hx
  intro e
  rw [e,zero_pow (NeZero.ne q)] at ha
  exact na ((algebraMap K Ω).map_eq_zero_iff.mp ha.symm)

theorem Lift.div {R : K → ZMod q} {r : Ω → ZMod (q^2)} (t : Lift R r)
    (hx : Rad q K x) (hy : Rad q K y) : r (x/y) = r x - r y := by
  rw [eq_sub_iff_add_eq,←t.mul (hx.div hy) hy,div_mul_cancel₀ _ hy.ne]

omit [Fact q.Prime] in
private theorem higher {ξ ρ : Ω} (prim : IsPrimitiveRoot ξ q) (h : ρ^q = ξ) :
    IsPrimitiveRoot ρ (q^2) := by
  refine ⟨by rw [sq,pow_mul,h,prim.pow_eq_one],?_⟩
  intro l hl
  have hq := prim.dvd_of_pow_eq_one l (by rw [←h,pow_right_comm,hl,one_pow])
  obtain ⟨m,rfl⟩ := hq
  rw [pow_mul,h] at hl
  rw [sq]
  exact mul_dvd_mul_left _ (prim.dvd_of_pow_eq_one m hl)


/-- Construct the lift without choosing generators in the local unit group. -/
theorem exists_lift (Ω : Type*) [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [IsAlgClosed Ω] {ζ : K} (prim : IsPrimitiveRoot ζ q) {R : K → ZMod q}
    (add : Character R) : ∃ r : Ω → ZMod (q^2), Lift R r := by
  classical
  let i := algebraMap K Ω
  let ξ := i ζ
  have hξ : IsPrimitiveRoot ξ q := prim.map_of_injective i.injective
  have fix (s : Gal(Ω/K)) : s ξ = ξ := s.commutes ζ
  obtain ⟨t,act⟩ := VariableSplitSymbolAbsolute.all hξ fix
    (fun a => R (a:K)) (fun a b => add a.ne_zero b.ne_zero)
  have run (x : Ω) (a : K) (na : a ≠ 0) (h : x^q = i a) :
      t x = ξ^(R a).val * x := act (Units.mk0 a na) x h.symm
  obtain ⟨ρ,hρ⟩ := IsAlgClosed.exists_pow_nat_eq ξ (NeZero.pos q)
  have hp := higher hξ hρ
  choose y hy using fun x : Ω => IsAlgClosed.exists_pow_nat_eq x (NeZero.pos q)
  have ny (x : Ω) (hx : Rad q K x) : y x ≠ 0 :=
    fun e => hx.ne (by rw [←hy x,e,zero_pow (NeZero.ne q)])
  have tors (x : Ω) (hx : Rad q K x) : (t (y x)/y x)^(q^2) = 1 := by
    obtain ⟨a,na,ha⟩ := hx
    rw [sq,div_pow,←map_pow,pow_mul,hy,ha,t.commutes,
      div_self ((map_ne_zero_iff _ i.injective).mpr na)]
  let r := fun x : Ω => if h : Rad q K x then digit hp (tors x h) else 0
  have independent {x u : Ω} (hx : Rad q K x) (hu : u^q = x) :
      t u = ρ^(r x).val * u := by
    have e : t (y x) = ρ^(r x).val * y x := by
      rw [show r x = digit hp (tors x hx) from dite_eq_left hx]
      exact (div_eq_iff (ny x hx)).mp (digit_spec hp (tors x hx))
    have d : (u/y x)^q = 1 := by rw [div_pow,hu,hy,div_self hx.ne]
    obtain ⟨j,_,hj⟩ := hξ.eq_pow_of_pow_eq_one d
    have f := (div_eq_iff (ny x hx)).mp hj.symm
    rw [f,map_mul,map_pow,fix,e,mul_left_comm]
  have pow (n : ℕ) : ρ^((n : ZMod (q^2)).val) = ρ^n := by
    rw [ZMod.val_natCast,←pow_eq_pow_mod _ hp.pow_eq_one]
  refine ⟨r,?_,?_,?_⟩
  · intro x w hx hw
    apply unique hp
    apply mul_right_cancel₀ (mul_ne_zero (ny x hx) (ny w hw))
    rw [←independent (hx.mul hw) (show (y x * y w)^q=x*w by rw [mul_pow,hy,hy]),
      map_mul,independent hx (hy x),independent hw (hy w),pow_add_mod hp,mul_mul_mul_comm]
  · intro x a na ha
    have hx : Rad q K x := ⟨a,na,ha⟩
    have e := congrArg (fun u => u^q) (independent hx (hy x))
    rw [←map_pow,mul_pow,pow_right_comm,hρ,hy,run x a na ha] at e
    apply unique hξ
    rw [red_val,ZMod.val_natCast,←pow_eq_pow_mod _ hξ.pow_eq_one]
    exact mul_right_cancel₀ hx.ne e.symm
  · intro a na
    have hx : Rad q K (i a) := ⟨a^q,pow_ne_zero q na,by rw [map_pow]⟩
    apply unique hp
    apply mul_right_cancel₀ (ny (i a) hx)
    rw [←independent hx (hy (i a)),run _ _ na (hy _),up,←Nat.cast_mul,pow,pow_mul,hρ]

#print axioms up_injective
#print axioms up_of_red
#print axioms exists_lift
end
end Proofs.Beal.VariableSplitSymbolTorsionLift
