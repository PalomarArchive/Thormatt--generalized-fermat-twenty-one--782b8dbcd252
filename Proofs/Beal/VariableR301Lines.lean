module

public import Proofs.Beal.VariableR301Flat
public import Proofs.Beal.VariableR301Nonpower
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.Tactic

/-! # Identification of the two missing directions

Projecting a relation to one of two distinct eigenvalues kills the other
factor. The nonzero centered units therefore span the abstract lines of
the same weight. The argument requires no enumeration of local fields.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301Lines
open VariableR301Centered VariableOrbitUnits
open VariableR301Local (line)
open VariableOrbitLocalMap (Flat)
open VariableOrbitLocalKernel (rel)
open VariableLocalization (powerMap)
open VariableDetection (relativeClass asUnit)
open VariableExclusion (powerClass)
open VariableKernel (classes_exponent)
open scoped VariableR301Local
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

section Abstract
variable {q : ℕ} [Fact q.Prime] {M : Type*} [CommGroup M]

theorem same_exponent {x : M} (hq : x^q=1) (nx : x≠1)
    {a b : ZMod q} (e : x^a.val=x^b.val) : a=b := by
  have h : IsPrimitiveRoot x q := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hq nx)
  exact ZMod.val_injective _ (h.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) e)

theorem project (σ : M →* M) {x y z : M} {u v : ZMod q}
    (h : u ≠ v) (hy : y^q=1) (sx : σ x=x^u.val)
    (sy : σ y=y^v.val) (sz : σ z=z^u.val) {a b : ℕ}
    (e : z=x^a*y^b) : z=x^a := by
  have eq : (y^b)^u.val=(y^b)^v.val := by
    apply mul_left_cancel (a:=(x^a)^u.val)
    rw [←mul_pow,←e,←sz,e,map_mul,map_pow,map_pow,sx,sy,pow_right_comm x,pow_right_comm y]
  have one : y^b=1 := by
    by_contra ne
    exact h (same_exponent (by rw [pow_right_comm,hy,one_pow]) ne eq)
  rw [e,one,mul_one]

theorem recover {x z : M} (hx : x^q=1) (hz : z^q=1) (nz : z≠1)
    (hq : 2 < q) {a : ZMod q} (eq : z^2=x^a.val) :
    ∃ b : ZMod q, x=z^b.val := by
  have ne : a ≠ 0 := by
    intro h
    rw [h,ZMod.val_zero,pow_zero] at eq
    have d := orderOf_dvd_of_pow_eq_one eq
    rw [orderOf_eq_prime hz nz] at d
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq d
  refine ⟨(2*a⁻¹:ZMod q),?_⟩
  rw [ZMod.val_mul,←pow_eq_pow_mod _ hz,
    show (2:ZMod q).val = 2 by
      simpa using ZMod.val_natCast_of_lt (n:=q) hq,
    pow_mul,eq,←pow_mul,pow_eq_pow_mod (_*_) hx,←ZMod.val_mul,
    mul_inv_cancel₀ ne,ZMod.val_one,pow_one]

end Abstract

variable {m : ℕ} {j : E 301 ≃+* E 301}

theorem relative (hm : Good m) (hj : j (generator 301) = generator 301^216) :
    relativeClass 43 j (t m) = (T m)^2 := by
  change powerClass 43 (asUnit (E 301) (t m) / Units.map j.toMonoidHom (asUnit (E 301) (t m))) = _
  rw [_root_.map_div (powerClass 43) (asUnit (E 301) (t m))
    (Units.map j.toMonoidHom (asUnit (E 301) (t m)))]
  change T m / powerMap 43 j.toRingHom (T m) = _
  rw [VariableR301Eigen.inverted hm hj,div_inv_eq_mul,sq]

open IsCyclotomicExtension.Rat in
private theorem realize (v : G 301) : ∃ σ : E 301 ≃+* E 301,
    σ (generator 301) = generator 301 ^ (v:ZMod 301).val := by
  let σ := (galEquivZMod 301 (E 301)).symm v
  refine ⟨σ.toRingEquiv,?_⟩
  change σ (generator 301) = _
  rw [galEquivZMod_apply_of_pow_eq 301 (E 301) σ (generator_primitive 301).pow_eq_one,
    show σ=(galEquivZMod 301 (E 301)).symm v from rfl,MulEquiv.apply_symm_apply]

theorem component (hm : Good m) : ∃ a : ZMod 43, (T m)^2 = line m ^ a.val := by
  obtain ⟨σ,hs⟩ := realize ⟨218,29,by decide,by decide⟩
  obtain ⟨j,hj⟩ := realize ⟨216,216,by decide,by decide⟩
  change σ (generator 301) = generator 301 ^ 218 at hs
  change j (generator 301) = generator 301 ^ 216 at hj
  obtain ⟨a,b,eq⟩ := VariableR301Local.kernel hj (t m) (VariableR301Flat.relative hm j)
  rw [relative hm hj] at eq
  have h : powerMap 43 σ.toRingHom ((T m)^2) = ((T m)^2)^((3:ZMod 43)^m).val := by
    rw [map_pow,VariableR301Eigen.weight hm hs,pow_right_comm]
  have s := VariableR301Local.weight hs
  rcases hm with rfl|rfl
  · exact ⟨a,project (powerMap 43 σ.toRingHom) (x:=line 7) (y:=line 9) (z:=(T 7)^2)
      (by decide : (3:ZMod 43)^7≠3^9) (classes_exponent (line 9)) (s 7) (s 9) h eq⟩
  · rw [mul_comm (line 7 ^ a.val) (line 9 ^ b.val)] at eq
    exact ⟨b,project (powerMap 43 σ.toRingHom) (x:=line 9) (y:=line 7) (z:=(T 9)^2)
      (by decide : (3:ZMod 43)^9≠3^7) (classes_exponent (line 7)) (s 9) (s 7) h eq⟩

theorem identify (hm : Good m) : ∃ b : ZMod 43, line m = T m ^ b.val := by
  obtain ⟨a,ha⟩ := component hm
  exact recover (classes_exponent _) (classes_exponent _)
    (VariableR301Nonpower.nontrivial hm) (by decide) ha

theorem kernel (hj : j (generator 301) = generator 301^216) (u : U 301)
    (hu : Flat 43 (rel j u : O 301)) :
    ∃ a b : ZMod 43, relativeClass 43 j u = T 7 ^ a.val * T 9 ^ b.val := by
  obtain ⟨a,b,e⟩ := VariableR301Local.kernel hj u hu
  obtain ⟨x,hx⟩ := identify seven
  obtain ⟨y,hy⟩ := identify nine
  refine ⟨x*a,y*b,?_⟩
  rw [e,hx,hy,←pow_mul,←pow_mul,ZMod.val_mul,ZMod.val_mul,
    ←pow_eq_pow_mod _ (classes_exponent (T 7)),←pow_eq_pow_mod _ (classes_exponent (T 9))]

#print axioms project
#print axioms identify
#print axioms kernel
end
end Proofs.Beal.VariableR301Lines
