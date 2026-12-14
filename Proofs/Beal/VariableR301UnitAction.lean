module

public import Proofs.Beal.VariableR301GlobalField
import Mathlib.Tactic

/-! # The order-84 unit action and the cubic action at conductor 301 -/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitAction
open NumberField IsCyclotomicExtension.Rat VariableOrbitUnits
open VariableR301Admissible (z ξ hz hξ)
open VariableR301GlobalField (tameGal signGal)
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

abbrev Δ := Multiplicative (ZMod 2) × (ZMod 43)ˣ

def sign7 (d : Multiplicative (ZMod 2)) : ZMod 7 :=
  if d.toAdd = 0 then 1 else -1

theorem sign_mul : ∀ d e, sign7 (d*e) = sign7 d * sign7 e := by decide

def crt : ZMod 301 ≃+* ZMod 7 × ZMod 43 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 7 43)

def residue : Δ →* ZMod 301 where
  toFun d := crt.symm (sign7 d.1,d.2.val)
  map_one' := map_one crt.symm
  map_mul' d e := by
    rw [←map_mul]
    exact congrArg crt.symm (Prod.ext (sign_mul _ _) rfl)

def b : Δ →* Gal(E 301/ℚ) :=
  (galEquivZMod 301 (E 301)).symm.toMonoidHom.comp residue.toHomUnits

theorem spec (d : Δ) :
    ((residue d).val : ZMod 7) = sign7 d.1 ∧ ((residue d).val : ZMod 43) = d.2.val := by
  have h : crt (((residue d).val : ℕ) : ZMod 301) = (sign7 d.1,d.2.val) := by
    rw [ZMod.natCast_zmod_val]
    exact crt.apply_symm_apply _
  rw [map_natCast] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem b_pow (d : Δ) {x : E 301} (hx : x^301 = 1) : b d x = x^(residue d).val := by
  rw [galEquivZMod_apply_of_pow_eq 301 (E 301) (b d) hx]
  change x^((galEquivZMod 301 (E 301)) ((galEquivZMod 301 (E 301)).symm (residue.toHomUnits d))).val.val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem b_z (d : Δ) : b d z = if d.1.toAdd = 0 then z else z⁻¹ := by
  rw [b_pow d (by change z^(7*43) = 1; rw [pow_mul,hz.pow_eq_one,one_pow] : z^301=1)]
  split_ifs with h
  · have e : (residue d).val ≡ 1 [MOD 7] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_one,(spec d).1,sign7,ite_eq_left h]
    rw [pow_eq_pow_of_modEq e hz.pow_eq_one,pow_one]
  · apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ]
    have e : 7 ∣ (residue d).val+1 := by
      rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,(spec d).1,sign7,ite_eq_right h,
        neg_add_cancel]
    obtain ⟨m,hm⟩ := e
    rw [hm,pow_mul,hz.pow_eq_one,one_pow]

theorem b_ξ (d : Δ) : b d ξ = ξ^d.2.val.val := by
  have e : (residue d).val ≡ d.2.val.val [MOD 43] := by
    rw [←ZMod.natCast_eq_natCast_iff,(spec d).2,ZMod.natCast_zmod_val]
  rw [b_pow d (by change ξ^(43*7) = 1; rw [pow_mul,hξ.pow_eq_one,one_pow] : ξ^301=1),
    pow_eq_pow_of_modEq e hξ.pow_eq_one]

def s : Δ := (1,⟨3,29,by decide,by decide⟩)
def jIndex : Δ := (Multiplicative.ofAdd 1,1)

theorem b_s : b s = tameGal := by
  apply congrArg (galEquivZMod 301 (E 301)).symm
  apply Units.ext
  apply crt.injective
  change crt (crt.symm _) = crt (218 : ZMod 301)
  rw [RingEquiv.apply_symm_apply,←Nat.cast_ofNat (n:=218),map_natCast]
  decide

theorem b_j : b jIndex = signGal := by
  apply congrArg (galEquivZMod 301 (E 301)).symm
  apply Units.ext
  apply crt.injective
  change crt (crt.symm _) = crt (216 : ZMod 301)
  rw [RingEquiv.apply_symm_apply,←Nat.cast_ofNat (n:=216),map_natCast]
  decide

theorem card : Nat.card Δ = 84 := by
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  change Fintype.card (ZMod 2) * Nat.totient 43 = _
  rw [ZMod.card,Nat.totient_prime (by decide : Nat.Prime 43)]

theorem cop : Nat.Coprime 43 (Nat.card Δ) := by rw [card]; decide

def two : Gal(E 301/ℚ) := (galEquivZMod 301 (E 301)).symm ⟨44,130,by decide,by decide⟩

theorem two_pow {x : E 301} (hx : x^301 = 1) : two x = x^44 := by
  rw [galEquivZMod_apply_of_pow_eq 301 (E 301) _ hx,two,MulEquiv.apply_symm_apply]
  rfl

theorem two_z : two z = z^2 := by
  rw [two_pow (by change z^(7*43) = 1; rw [pow_mul,hz.pow_eq_one,one_pow] : z^301=1)]
  exact pow_eq_pow_of_modEq (by decide) hz.pow_eq_one

theorem two_ξ : two ξ = ξ := by
  rw [two_pow (by change ξ^(43*7) = 1; rw [pow_mul,hξ.pow_eq_one,one_pow] : ξ^301=1),
    pow_eq_pow_of_modEq (show 44 ≡ 1 [MOD 43] by decide) hξ.pow_eq_one,pow_one]

#print axioms b_z
#print axioms b_ξ
#print axioms b_s
#print axioms b_j
#print axioms cop
#print axioms two_z
#print axioms two_ξ

end
end Proofs.Beal.VariableR301UnitAction
