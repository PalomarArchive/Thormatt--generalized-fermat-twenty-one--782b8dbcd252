module

public import Proofs.Beal.VariableR203Principal
import Mathlib.Tactic

/-! # Two independent classes at a prime of multiplicity at most two -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitVirtualPair
open NumberField VariableCover VariableLocalization VariableDetection
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime]

section Finite
variable {G : Type*} [CommGroup G] {a b : G}

/-- Distinct eigenvalues forbid the second eigenvector from lying on the
line of the first. Only the second vector needs to be nontrivial here. -/
theorem independent (σ : G →* G) {d e : ℕ} (qa : a^q=1) (qb : b^q=1) (nb : b≠1)
    (ha : σ a=a^d) (hb : σ b=b^e) (distinct : ¬d ≡ e [MOD q]) :
    b ∉ Subgroup.zpowers a := by
  intro mem
  have finite := isOfFinOrder_iff_pow_eq_one.mpr ⟨q,hq.out.pos,qa⟩
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff b a).mp (finite.mem_powers_iff_mem_zpowers.mpr mem)
  have eq : b^d=b^e := by rw [←hb,←hk,map_pow,ha,pow_right_comm]
  have r := pow_eq_pow_iff_modEq.mp eq
  rw [orderOf_eq_prime qb nb] at r
  exact distinct r

/-- Kill the first line and apply the one-generator result in the quotient. -/
theorem on_plane [Finite G] (size : ¬q^3 ∣ Nat.card G)
    (qa : a^q=1) (na : a≠1) (qb : b^q=1) (ind : b ∉ Subgroup.zpowers a)
    {x : G} (qx : x^q=1) : ∃ k l : ℕ, k<q ∧ l<q ∧ x=a^k*b^l := by
  let H := Subgroup.zpowers a
  let π := QuotientGroup.mk' H
  have card : Nat.card H = q := (Nat.card_zpowers a).trans (orderOf_eq_prime qa na)
  have small : ¬q^2 ∣ Nat.card (G ⧸ H) := by
    intro hd
    apply size
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H,card,pow_succ q 2]
    exact mul_dvd_mul hd dvd_rfl
  have ne : π b ≠ 1 := fun h => ind ((QuotientGroup.eq_one_iff _).mp h)
  obtain ⟨l,hl,eq⟩ := VariableR203Virtual.on_line small
    (show π b^q=1 by rw [←map_pow,qb,map_one]) ne (show π x^q=1 by rw [←map_pow,qx,map_one])
  have mem : x/b^l ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (x/b^l)=1
    rw [map_div,map_pow,eq,div_self']
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ a).mp
    ((isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers.mpr mem)
  refine ⟨k%q,l,Nat.mod_lt _ hq.out.pos,hl,?_⟩
  rw [←pow_eq_pow_mod k qa,hk,div_mul_cancel]

end Finite

section Quotient
variable {E : Type*} [Field E] [NumberField E]

/-- Units in the group of power classes. -/
def image (q : ℕ) (E : Type*) [Field E] [NumberField E] :
    Subgroup (PowerClasses q E) := ((powerClass q).comp (asUnit E)).range

instance normal (q : ℕ) (E : Type*) [Field E] [NumberField E] : (image q E).Normal := by
  constructor
  intro a ha b
  rwa [mul_comm b,mul_assoc,mul_inv_cancel,mul_one]

abbrev Space (q : ℕ) (E : Type*) [Field E] [NumberField E] :=
  PowerClasses q E ⧸ image q E

def residue (q : ℕ) : Eˣ →* Space q E :=
  (QuotientGroup.mk' (image q E)).comp (powerClass q)

def action (q : ℕ) (σ : E ≃+* E) : Space q E →* Space q E :=
  QuotientGroup.map _ _ (powerMap q σ.toRingHom) (by
    rintro _ ⟨u,rfl⟩
    exact ⟨Units.map (RingOfIntegers.mapRingEquiv σ).toMonoidHom u,rfl⟩)

omit hq in
theorem eq_residue {x y : Eˣ} :
    residue q x = residue q y ↔
      ∃ u : (𝓞 E)ˣ, powerClass q x = powerClass q (asUnit E u) * powerClass q y := by
  rw [←div_eq_one]
  change QuotientGroup.mk' (image q E) (powerClass q x) /
    QuotientGroup.mk' (image q E) (powerClass q y) = 1 ↔ _
  rw [←map_div]
  refine (QuotientGroup.eq_one_iff (N:=image q E) _).trans ?_
  exact exists_congr fun u => by
    change powerClass q (asUnit E u)=powerClass q x / powerClass q y ↔ _
    exact eq_div_iff_mul_eq'.trans eq_comm

omit hq in
theorem zero_residue {x : Eˣ} :
    residue q x = 1 ↔ ∃ u : (𝓞 E)ˣ, powerClass q x = powerClass q (asUnit E u) := by
  refine (QuotientGroup.eq_one_iff (N:=image q E) _).trans ?_
  exact exists_congr (fun _ => eq_comm)

omit hq in
theorem killed (x : Eˣ) : residue q x ^ q = 1 := by
  rw [residue,MonoidHom.comp_apply,←map_pow,VariableKernel.classes_exponent,map_one]

theorem nonzero {A : 𝓞 E} (nz : A ≠ 0) {I : Ideal (𝓞 E)}
    (base : Ideal.span {A}=I^q) (bad : ¬I.IsPrincipal) {a : Eˣ} (ha : (a:E)=(A:E)) :
    residue q a ≠ 1 := by
  intro h
  obtain ⟨u,hu⟩ := zero_residue.mp h
  obtain ⟨y,hy⟩ := VariableR203Principal.eq_class.mp hu
  rw [ha] at hy
  exact VariableR203Principal.no_unit nz base bad u y hy

theorem eigen (σ : E ≃+* E) {d : ℕ} {A : 𝓞 E} {a : Eˣ} (ha : (a:E)=(A:E))
    (eig : ∃ (u : (𝓞 E)ˣ) (t:E), σ (A:E)=(u:E)*((A:E)^d*t^q)) :
    action q σ (residue q a)=residue q a ^ d := by
  change residue q (Units.map σ.toMonoidHom a)=_
  rw [←map_pow,eq_residue]
  obtain ⟨u,t,h⟩ := eig
  refine ⟨u,?_⟩
  rw [←map_mul,VariableR203Principal.eq_class]
  refine ⟨t,?_⟩
  rw [Units.val_mul,Units.val_pow_eq_pow_val,ha,mul_assoc]
  change σ (a:E)=_
  rw [ha]
  exact h

end Quotient

#print axioms independent
#print axioms on_plane
#print axioms nonzero
#print axioms eigen

end
end Proofs.Beal.VariableOrbitVirtualPair
