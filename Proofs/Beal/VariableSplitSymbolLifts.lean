module

public import Proofs.Beal.VariableSplitSymbolSection
public import Proofs.Beal.VariableSplitSymbolCochain
public import Proofs.Beal.VariableSplitSymbolKummer
import Mathlib.Tactic

/-! # A finite Galois realization of a signed family of symbols

The first layer carries compatible lifts of the tame action. Apply
that action to the first two radicals, then construct the second
layer using all required cyclic products and the extra Kummer class.
The second layer needs only individual lifts of the tame automorphisms.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolLifts
open VariableSplitSymbolCochain VariableSplitSymbolProduct VariableSplitSymbolKummer
open VariableSplitSymbolNormal
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    [Algebra E L] [Normal ℚ L]
variable {I Δ : Type*} [Fintype I] [Group Δ] [Fintype Δ]

theorem first (cop : Nat.Coprime 29 (Nat.card Δ))
    (b : Δ →* Gal(E/ℚ)) (u : Δ →* Gal(L/ℚ))
    (ext : ∀ d x, u d (algebraMap E L x) = algebraMap E L (b d x))
    {ξ : E} (prim : IsPrimitiveRoot ξ 29) (A : I → E) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (_ : Normal ℚ F)
      (s : Δ →* Gal(F/ℚ)) (α β : Δ × I → F),
      (∀ d x, s d (algebraMap L F x) = algebraMap L F (u d x)) ∧
      (∀ d i, α (d,i)^29 = algebraMap L F (algebraMap E L (b d (A i)))) ∧
      (∀ d i, β (d,i)^29 = 1-α (d,i)^29) ∧
      (∀ t d i, α (t*d,i) = s t (α (d,i))) ∧
      (∀ t d i, β (t*d,i) = s t (β (d,i))) := by
  let B : I ⊕ I → L := Sum.elim (fun i => algebraMap E L (A i))
    (fun i => 1-algebraMap E L (A i))
  let F := Layer 29 B
  let a := root 29 B
  obtain ⟨s,hs⟩ := VariableSplitSymbolSection.lift B
    (prim.map_of_injective (algebraMap E L).injective) cop u
  let α := fun p : Δ × I => s p.1 (a (.inl p.2))
  let β := fun p : Δ × I => s p.1 (a (.inr p.2))
  refine ⟨F,_,NumberField.of_module_finite L F,_,normal B,s,α,β,hs,?_,?_,?_,?_⟩
  · intro d i
    change s d (root 29 B (.inl i)) ^ 29 = _
    rw [←map_pow,root_pow,hs]
    exact congrArg (algebraMap L F) (ext d (A i))
  · intro d i
    change s d (root 29 B (.inr i)) ^ 29 = 1 - s d (root 29 B (.inl i)) ^ 29
    rw [←map_pow,←map_pow,root_pow,root_pow]
    simp only [B,Sum.elim_inr,Sum.elim_inl,map_sub,map_one]
  · intro t d i
    simp only [α,map_mul,AlgEquiv.mul_apply]
  · intro t d i
    simp only [β,map_mul,AlgEquiv.mul_apply]

omit [NumberField E] in
theorem character {M : Type} [Field M] [Algebra E M] {ξ : M} (prim : IsPrimitiveRoot ξ 29)
    (y : Eˣ) {x : M} (hx : x^29 = algebraMap E M (y:E)) :
    ∃ η : Gal(M/E) → ZMod 29, Represents ξ η y := by
  have nz : x ≠ 0 := by
    intro h
    have e : algebraMap E M (y:E) = 0 := by rw [←hx,h,zero_pow (by decide : 29≠0)]
    exact y.ne_zero ((algebraMap E M).map_eq_zero_iff.mp e)
  have hu (g : Gal(M/E)) : (g x/x)^29 = 1 := by
    rw [div_pow,←map_pow,hx,g.commutes,←hx,div_self (pow_ne_zero _ nz)]
  exact ⟨fun g => digit prim (hu g),x,hx.symm,
    fun g => (div_eq_iff nz).mp (digit_spec prim (hu g))⟩

omit [NumberField E] in
theorem data {M : Type} [Field M] [Algebra E M] {ξ : E} (prim : IsPrimitiveRoot ξ 29)
    {a : E} (ha : a ≠ 0) (hb : a ≠ 1) {α β γ : M}
    (a' : α^29 = algebraMap E M a) (b' : β^29 = 1-α^29)
    (c' : γ^29 = G 29 (algebraMap E M ξ) α / G 29 (algebraMap E M ξ) 1) :
    Data 29 Gal(M/E) (algebraMap E M ξ) α β γ := by
  refine ⟨prim.map_of_injective (algebraMap E M).injective,
    fun g => g.commutes ξ,?_,?_,b',?_,c'⟩
  · intro e
    rw [e,zero_pow (by decide : 29 ≠ 0)] at a'
    exact ha ((algebraMap E M).map_eq_zero_iff.mp a'.symm)
  · intro e
    rw [e,zero_pow (by decide : 29 ≠ 0),a'] at b'
    exact hb ((algebraMap E M).injective (by rw [map_one,←sub_eq_zero.mp b'.symm]))
  · intro g
    rw [a']
    exact g.commutes a

/-- A compatible system on the entire Δ-orbit of each symbol. The last
two identities are exact equalities of the chosen radicals. -/
theorem realize (cop : Nat.Coprime 29 (Nat.card Δ))
    (b : Δ →* Gal(E/ℚ)) (u : Δ →* Gal(L/ℚ))
    (ext : ∀ d x, u d (algebraMap E L x) = algebraMap E L (b d x))
    {ξ : E} (prim : IsPrimitiveRoot ξ 29) (A : I → E)
    (ha : ∀ i, A i ≠ 0) (hb : ∀ i, A i ≠ 1) (y : Eˣ) (τ : Gal(L/E)) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : Algebra E M)
      (_ : IsScalarTower E L M) (_ : IsGalois L M) (_ : Normal ℚ M)
      (α β γ : Δ × I → M) (η : Gal(M/E) → ZMod 29) (t : Gal(M/E)) (v : Δ → M ≃+* M),
      (∀ k, Data 29 Gal(M/E) (algebraMap E M ξ) (α k) (β k) (γ k)) ∧
      Represents (algebraMap E M ξ) η y ∧
      (∀ x, t (algebraMap L M x) = algebraMap L M (τ x)) ∧
      (∀ d x, v d (algebraMap L M x) = algebraMap L M (u d x)) ∧
      (∀ d i, α (d,i)^29 = algebraMap E M (b d (A i))) ∧
      (∀ k d i, α (k*d,i) = v k (α (d,i))) ∧
      (∀ k d i, β (k*d,i) = v k (β (d,i))) := by
  obtain ⟨F,_,_,_,_,s,a,c,hs,ra,rc,sa,sc⟩ := first cop b u ext prim A
  let h := (algebraMap L F).comp (algebraMap E L)
  let B : Option (Δ × I) → F
    | none => h (y:E)
    | some k => G 29 (h ξ) (a k) / G 29 (h ξ) 1
  let M := Layer 29 B
  let : NumberField M := NumberField.of_module_finite F M
  let f := algebraMap F M
  let : Algebra E M := ((algebraMap L M).comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Normal ℚ M := normal B
  have : Normal E M := Normal.tower_top_of_normal ℚ E M
  have : IsGalois L M := {to_normal := Normal.tower_top_of_normal ℚ L M}
  let α := fun k => f (a k)
  let β := fun k => f (c k)
  let γ := fun k => root 29 B (some k)
  let v := fun d => ((s d).liftNormal M).toRingEquiv
  have pow (d : Δ) (i : I) : α (d,i)^29 = algebraMap E M (b d (A i)) := by
    unfold α
    rw [←map_pow,ra]
    rfl
  obtain ⟨η,hη⟩ := character (prim.map_of_injective (algebraMap E M).injective) y
    (show root 29 B none ^ 29 = algebraMap E M (y:E) from root_pow B none)
  refine ⟨M,_,inferInstance,_,_,inferInstance,inferInstance,inferInstance,
    α,β,γ,η,τ.liftNormal M,v,?_,hη,τ.liftNormal_commutes M,?_,pow,?_,?_⟩
  · rintro ⟨d,i⟩
    have na : b d (A i) ≠ 0 := (map_ne_zero_iff _ (b d).injective).mpr (ha i)
    have nb : b d (A i) ≠ 1 := (map_ne_one_iff _ (b d).injective).mpr (hb i)
    apply data prim na nb (pow d i)
    · unfold β α
      rw [←map_pow,rc,map_sub,map_one,map_pow]
    · unfold γ α
      rw [root_pow]
      change f (G 29 (h ξ) _ / G 29 (h ξ) 1) = _
      rw [map_div₀,map_G,map_G,map_one]
      rfl
  · intro d x
    change (s d).liftNormal M (algebraMap F M (algebraMap L F x)) =
      algebraMap F M (algebraMap L F (u d x))
    rw [AlgEquiv.liftNormal_commutes,hs]
  · intro k d i
    unfold α
    rw [sa]
    exact ((s k).liftNormal_commutes M _).symm
  · intro k d i
    unfold β
    rw [sc]
    exact ((s k).liftNormal_commutes M _).symm

#print axioms first
#print axioms character
#print axioms data
#print axioms realize

end
end Proofs.Beal.VariableSplitSymbolLifts
