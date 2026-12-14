module

public import Proofs.Beal.VariableSplitSymbolCochain
public import Proofs.Beal.VariableSplitSymbolReindex
import Mathlib.Tactic

/-! # Naturality under every change of primitive generator

Changing ξ to ξ^k with α and β fixed rescales the two Kummer
coordinates by k and the cochain by k² when expressed back in the
original basis. The proof allows arbitrary compatible γ choices.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolNatural
open VariableSplitSymbolProduct VariableSplitSymbolCochain VariableSplitSymbolReindex
noncomputable section
set_option maxHeartbeats 750000

variable {q k : ℕ} [NeZero q] {L : Type*} [Field L] {Γ : Type*} [Group Γ]
  [MulSemiringAction Γ L] {ξ η α β γ γ' : L}

omit [NeZero q] in
theorem scale (h : IsPrimitiveRoot ξ q) (k : ℕ) (i : ZMod q) :
    ξ^((k:ZMod q)*i).val = (ξ^k)^i.val := by
  rw [pow_mul_mod h,ZMod.val_natCast,←pow_eq_pow_mod k h.pow_eq_one]

variable (d : Data q Γ ξ α β γ) (other : Data q Γ (ξ^k) α β γ')
include d other

theorem natural_m (g : Γ) : d.m g = (k:ZMod q) * other.m g := by
  apply unique d.prim
  rw [scale d.prim]
  apply mul_right_cancel₀ d.a
  rw [←d.m_spec,←other.m_spec]

theorem natural_n (g : Γ) : d.n g = (k:ZMod q) * other.n g := by
  apply unique d.prim
  rw [scale d.prim]
  apply mul_right_cancel₀ d.b
  rw [←d.n_spec,←other.n_spec]

private theorem cop : k.Coprime q :=
  (d.prim.pow_iff_coprime (NeZero.pos q) k).mp other.prim

private theorem H_alpha : H q k ξ α ≠ 0 :=
  H_ne d.prim (cop d other) α
    (G_ne other.prim (show 1-α^q ≠ 0 from d.pair ▸ pow_ne_zero q d.b))

/-- The chosen auxiliary roots differ by a q-th root of unity after
applying the explicit correction product. -/
theorem correction :
    ∃ i : ℕ, γ'^k * H q k ξ 1 = ξ^i * (γ * H q k ξ α) := by
  have hk := cop d other
  have e : (γ'^k * H q k ξ 1 / (γ * H q k ξ α))^q = 1 := by
    rw [div_pow,mul_pow,mul_pow,pow_right_comm γ',d.root,other.root,div_pow,
      reindex_G d.prim hk,reindex_G d.prim hk]
    have h := G_ne d.prim (show 1-α^q ≠ 0 from d.pair ▸ pow_ne_zero q d.b)
    have h1 := G_one_ne d.prim
    have ha := H_alpha d other
    have hb := H_ne d.prim hk 1 (G_one_ne other.prim)
    field_simp
  obtain ⟨i,_,hi⟩ := d.prim.eq_pow_of_pow_eq_one e
  exact ⟨i,(div_eq_iff (mul_ne_zero d.gamma_ne (H_alpha d other))).mp hi.symm⟩

theorem correction_action (g : Γ) :
    (g • γ' / γ')^k * H q k ξ α = (g • γ / γ) * H q k ξ (g • α) := by
  obtain ⟨i,hi⟩ := correction d other
  let f := MulSemiringAction.toRingHom Γ L g
  have fixed : f ξ = ξ := d.fix g
  have hg := congrArg f hi
  rw [map_mul,map_pow,map_H,map_one,map_mul,map_pow,map_mul,map_H,fixed] at hg
  change (f γ' / γ')^k * H q k ξ α = (f γ / γ) * H q k ξ (f α)
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero k other.gamma_ne) d.gamma_ne]
  apply mul_right_cancel₀ (H_ne d.prim (cop d other) 1 (G_one_ne other.prim))
  calc
    _ = ((f γ')^k * H q k ξ 1) * (γ * H q k ξ α) := by ac_rfl
    _ = (f γ * H q k ξ (f α)) * (γ'^k * H q k ξ 1) := by rw [hg,hi]; ac_rfl
    _ = _ := by rw [←mul_assoc]

private theorem corrected_prefix (lt : k < q) (g : Γ) :
    normalized (ξ^k) α β (other.m g).val ^ k * H q k ξ α =
      normalized ξ α β (d.m g).val * H q k ξ (g • α) := by
  have e : d.m g = (↑(k*(other.m g).val) : ZMod q) := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,natural_m d other]
  rw [reindex_normalized d.prim (cop d other) lt,e,ZMod.val_natCast,
    (periodic d.prim d.pair d.b).map_mod_nat,other.m_spec]

private theorem natural_c_lt (lt : k < q) (g : Γ) :
    d.c g = (k:ZMod q)^2 * other.c g := by
  have eq := correction_action d other g
  rw [other.c_spec,d.c_spec,mul_pow,mul_assoc,corrected_prefix d other lt,
    ←mul_assoc] at eq
  have hn : H q k ξ (g • α) ≠ 0 := by
    rw [other.m_spec]
    apply H_ne d.prim (cop d other)
    apply G_ne other.prim
    rw [twist other.prim,←d.pair]
    exact pow_ne_zero _ d.b
  have c := mul_right_cancel₀ (normalized_ne d.prim d.pair d.b _)
    (mul_right_cancel₀ hn eq)
  apply unique d.prim
  rw [sq,mul_assoc,scale d.prim,scale other.prim,pow_right_comm (ξ^k) k]
  exact c.symm

omit other in
private theorem reduce {η : L} (e : Data q Γ η α β γ') (he : η = ξ^k) (lt : k < q)
    (g : Γ) : d.c g = (k:ZMod q)^2 * e.c g := by
  subst η
  exact natural_c_lt d e lt g

theorem natural_c (g : Γ) : d.c g = (k:ZMod q)^2 * other.c g := by
  simpa only [ZMod.natCast_mod] using
    reduce d other (pow_eq_pow_mod k d.prim.pow_eq_one) (Nat.mod_lt _ (NeZero.pos q)) g

theorem natural (g : Γ) :
    d.m g = (k:ZMod q)*other.m g ∧ d.n g = (k:ZMod q)*other.n g ∧
      d.c g = (k:ZMod q)^2*other.c g :=
  ⟨natural_m d other g,natural_n d other g,natural_c d other g⟩

#print axioms correction
#print axioms correction_action
#print axioms natural
end
end Proofs.Beal.VariableSplitSymbolNatural
