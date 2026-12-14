module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-! # A finite independence criterion for unit indices

An independent family of size rank plus one modulo q-th powers exhausts
the unit quotient. One slot is available for a torsion generator. Any
subgroup containing the family then has finite index prime to q.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBasis
open NumberField
noncomputable section
set_option maxHeartbeats 850000

variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [NumberField K]
    {H : Type*} [Fintype H]

local notation "U" => (𝓞 K)ˣ
local notation "F" => ZMod q

def word (b : H → U) (x : H → F) : U := ∏ i, b i ^ (x i).val

def Independent (q : ℕ) (b : H → U) : Prop :=
  ∀ x : H → ZMod q, ∀ w : U, word b x = w^q → x=0

private abbrev powers (q : ℕ) (K : Type*) [Field K] [NumberField K] :=
  (powMonoidHom q : (𝓞 K)ˣ →* (𝓞 K)ˣ).range

local notation "Q" => (U ⧸ powers q K)
local notation "π" => QuotientGroup.mk' (powers q K)

omit [Fact q.Prime] in
private theorem killed (u : U) : (π u)^q = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

private def encode (b : H → U) : (H → F) →+ Additive Q where
  toFun x := Additive.ofMul (π (word b x))
  map_zero' := by change π (word b 0) = 1; simp [word]
  map_add' x y := by
    change π (word b (x+y)) = π (word b x)*π (word b y)
    simp only [word,map_prod,map_pow,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Pi.add_apply,ZMod.val_add,←pow_eq_pow_mod _ (killed _),pow_add]

private theorem reduce (u : U) (k : ℤ) : (π u)^k = (π u)^((k:F).val) := by
  have hk : (π u)^(q:ℤ) = 1 := by exact_mod_cast killed (q:=q) u
  calc
    _ = (π u)^(k%q + q*(k/q)) := congrArg ((π u)^·) (Int.emod_add_mul_ediv k q).symm
    _ = (π u)^(k%q) := by rw [zpow_add,_root_.zpow_mul (π u) (q:ℤ) (k/q),hk,one_zpow,mul_one ((π u)^(k%(q:ℤ)))]
    _ = _ := by rw [←zpow_natCast,ZMod.val_intCast]

private theorem bound :
    ∃ f : F × (Fin (NumberField.Units.rank K) → F) → Additive Q, Function.Surjective f := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := NumberField.Units.torsion K)
  refine ⟨fun c => Additive.ofMul ((π (g : U))^c.1.val *
    ∏ i, (π (NumberField.Units.fundSystem K i))^(c.2 i).val), ?_⟩
  intro y
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (powers q K) y.toMul
  obtain ⟨⟨t,m⟩,ht,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  obtain ⟨k,hk⟩ := hg t
  refine ⟨((k : F),fun i => (m i : F)),?_⟩
  apply Additive.toMul.injective
  rw [←hu,ht]
  change _ = π ((t : U)*∏ i, NumberField.Units.fundSystem K i ^ m i)
  rw [←hk,Subgroup.coe_zpow,map_mul,map_zpow,map_prod]
  simp only [map_zpow,reduce,toMul_ofMul]

theorem representatives {b : H → U} (ind : Independent q b)
    (count : Fintype.card H=NumberField.Units.rank K+1) (u : U) :
    ∃ (x : H → F) (w : U), u = word b x * w^q := by
  classical
  have inj : Function.Injective (encode (q:=q) b) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change π (word b x) = 1 at hx
    obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp hx
    exact ind x w hw.symm
  obtain ⟨f,hf⟩ := bound (K:=K) (q:=q)
  let : Finite (Additive Q) := Finite.of_surjective f hf
  let : Fintype (Additive Q) := Fintype.ofFinite _
  have size : Fintype.card (F × (Fin (NumberField.Units.rank K) → F)) = Fintype.card (H → F) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,count,pow_succ']
  have surj : Function.Surjective (encode (q:=q) b) := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,?_⟩).surjective
    exact le_antisymm (Fintype.card_le_of_injective _ inj)
      ((Fintype.card_le_of_surjective f hf).trans_eq size)
  obtain ⟨x,hx⟩ := surj (Additive.ofMul (π u))
  change π (word b x) = π u at hx
  have trivial : π (u / word b x) = 1 := by rw [_root_.map_div,hx,div_self']
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp trivial
  change w^q = u / word b x at hw
  exact ⟨x,w,(div_eq_iff_eq_mul.mp hw.symm).trans (mul_comm ..)⟩

theorem card_prime_to (G : Type*) [CommGroup G] [Group.FG G]
    (surj : Function.Surjective fun g : G => g^q) : ¬q ∣ Nat.card G := by
  let A := Additive G
  let : Module ℤ A := AddCommGroup.toIntModule A
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let I := Ideal.span ({(q:ℤ)} : Set ℤ)
  have top : (⊤ : Submodule ℤ A) ≤ I • (⊤ : Submodule ℤ A) := by
    intro x _
    obtain ⟨y,hy⟩ := surj x.toMul
    have eq : (q:ℤ) • (Additive.ofMul y : A) = x := by
      change Additive.ofMul (y^(q:ℤ)) = x
      simpa using congrArg Additive.ofMul hy
    rw [←eq]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  obtain ⟨r,hr,ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (⊤ : Submodule ℤ A) Module.Finite.fg_top top
  have nr : r ≠ 0 := by
    have h : (q:ℤ) ∣ r-1 := Ideal.mem_span_singleton.mp hr
    rintro rfl
    rw [zero_sub,Int.dvd_neg] at h
    exact (Fact.out : q.Prime).ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast h))
  let : Finite A := Module.finite_of_fg_torsion A fun {x} =>
    ⟨⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr nr⟩,ann x Submodule.mem_top⟩
  let : Finite G := Finite.of_equiv A Additive.toMul
  intro hd
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' q hd
  have inj := Finite.injective_iff_surjective.mpr surj
  have g1 := inj (show g^q = (1:G)^q by rw [←hg,pow_orderOf_eq_one,one_pow])
  rw [g1,orderOf_one] at hg
  exact (Fact.out : q.Prime).ne_one hg.symm

theorem index {b : H → U} (ind : Independent q b)
    (count : Fintype.card H=NumberField.Units.rank K+1)
    (S : Subgroup U) (mem : ∀ i, b i ∈ S) : ¬ q ∣ S.index := by
  rw [Subgroup.index_eq_card]
  apply card_prime_to
  intro y
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective S y
  obtain ⟨x,w,hu⟩ := representatives ind count u
  have h : word b x ∈ S := S.prod_mem fun i _ => S.pow_mem (mem i) _
  use QuotientGroup.mk' S w
  have trivial : QuotientGroup.mk' S (word b x) = 1 := (QuotientGroup.eq_one_iff _).mpr h
  rw [hu,map_mul,map_pow,trivial]
  exact (_root_.one_mul ((QuotientGroup.mk' S w)^q)).symm

#print axioms representatives
#print axioms index
end
end Proofs.Beal.VariableOrbitBasis
