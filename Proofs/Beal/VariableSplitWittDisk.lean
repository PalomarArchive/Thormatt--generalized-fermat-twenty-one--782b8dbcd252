module

public import Proofs.Beal.VariableSplitWitt
public import Proofs.Beal.VariableAwayJointDisk
public import Proofs.Beal.VariableCommonDepth
import Mathlib.Tactic

/-! # Specialization and division on a split Witt disk

Start with the original residue field and enlarge it once to solve all
first-moment equations. Specialize the global divisor directly to the
enlarged ring. Its prescribed depth is unchanged, its residue multiplier
descends, and each successful test excludes all multiples of the branch
digit after the enlargement.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitWittDisk
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real real_compat embed f_embed integers)
open VariableAwayJointDisk (curve beta beta_square scalar)
open VariableSplitWitt (disk TestAt origin)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] {w : L}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)

abbrev baseMap : VariableAwayFields.k E h →+* T q L :=
  (f E h hw).comp (algebraMap (VariableAwayFields.k E h) E)

theorem real_integers (a : O B) :
    ∃ r : W q L, incl q L r = baseMap E h hw (real E h hv (a : F B)) :=
  integers E h hw hv (algebraMap (O B) (𝓞 B) a)

def localReal : O B →+* W q L where
  toFun a := (real_integers E h hv hw a).choose
  map_zero' := by
    apply incl_injective q L
    rw [(real_integers E h hv hw 0).choose_spec]
    simp
  map_one' := by
    apply incl_injective q L
    rw [(real_integers E h hv hw 1).choose_spec]
    simp
  map_add' a b := by
    apply incl_injective q L
    rw [map_add,(real_integers E h hv hw _).choose_spec,
      (real_integers E h hv hw _).choose_spec,(real_integers E h hv hw _).choose_spec]
    simp
  map_mul' a b := by
    apply incl_injective q L
    rw [map_mul,(real_integers E h hv hw _).choose_spec,
      (real_integers E h hv hw _).choose_spec,(real_integers E h hv hw _).choose_spec]
    simp

theorem integral (a : O B) :
    baseMap E h hw (real E h hv (a : F B)) = incl q L (localReal E h hv hw a) :=
  (real_integers E h hv hw a).choose_spec.symm

theorem delta_image : incl q L (localReal E h hv hw (delta hv)) =
    2 - ((Z q w)^q + ((Z q w)^q)⁻¹) := by
  rw [←integral,baseMap,RingHom.comp_apply,real_compat]
  change f E h hw (embed E h hv (algebraMap (F B) B (D hv))) = _
  rw [map_D,map_sub,map_ofNat,map_add,map_inv₀,map_sub,map_ofNat,map_add,map_inv₀,f_embed]

theorem delta_residue :
    ρ q L (localReal E h hv hw (delta hv)) = 2 - (w^q+(w^q)⁻¹) := by
  let d := localReal E h hv hw (delta hv)
  have hi : ((Z q w)^q)⁻¹ = ((Z q w)^q)^(p-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_succ',Nat.sub_add_cancel hp.out.one_le,
      (VariableAwayDisk.power_primitive h.ne (Z_primitive q hw)).pow_eq_one]
  have hd : d = 2-((liftRoot q w)^q+((liftRoot q w)^q)^(p-1)) := by
    apply incl_injective q L
    rw [show incl q L d = _ from delta_image E h hv hw,
      map_sub,map_ofNat,map_add,map_pow,map_pow,map_pow,hi]
    rfl
  have hr := congrArg (ρ q L) hd
  rw [map_sub,map_ofNat,map_add,map_pow,map_pow,map_pow,residue_liftRoot] at hr
  have hi' : (w^q)⁻¹ = (w^q)^(p-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_succ',Nat.sub_add_cancel hp.out.one_le,
      (VariableAwayDisk.power_primitive h.ne hw).pow_eq_one]
  rw [hi']
  exact hr

abbrev localCurve (p q : ℕ) [Fact q.Prime] (br : Branch) (w : L) [CharP L q] :=
  incl q L (VariableSplitWitt.constant p q br w)

abbrev localBeta := incl q L (disk h br odd hw).β

theorem sign : f E h hw (beta E h hv br) = localBeta h br odd hw := by
  have he : f E h hw (embed E h hv (algebraMap (F B) B (D hv))) =
      2 - ((Z q w)^q + ((Z q w)^q)⁻¹) := by
    rw [map_D,map_sub,map_ofNat,map_add,map_inv₀,map_sub,map_ofNat,map_add,map_inv₀,f_embed]
  have val : localBeta h br odd hw = VariableWittDisk.value p q br (Z q w ^ q) := by
    change incl q L (VariableWittDisk.gamma p q br (w^q)) = _
    rw [VariableWittDisk.gamma_value odd (VariableAwayDisk.power_primitive h.ne hw) br,
      liftRoot_pow,map_pow,Z]
  rw [val,VariableWittDisk.value,beta,scalar,real_compat,map_mul,map_div₀,map_add,map_sub,
    map_one,f_embed]
  cases br <;> simp only [Branch.scale,map_div₀,map_pow,map_mul,map_ofNat,map_natCast,he]

theorem localSquare :
    localBeta h br odd hw ^ 2 = localCurve p q br w :=
  (disk h br odd hw).beta_square (incl q L)

theorem localNe : localBeta h br odd hw ≠ 0 :=
  (disk h br odd hw).beta_ne (incl_injective q L)

include odd in
theorem curve_map :
    baseMap E h hw (curve E h hv br) = localCurve p q br w := by
  rw [baseMap,RingHom.comp_apply,←beta_square,map_pow,sign E h hv br odd hw,localSquare]

abbrev χ [Fact (Odd q)] [IsDedekindDomain (Cover q (localCurve p q br w))] :=
  VariableSplitSigned.signedCharacter q (localSquare h br odd hw) (localNe h br odd hw)

variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}

theorem division {M : Type*} [Field M] [Finite M] [CharP M q]
    {i : L →+* M} (solves : VariableSplitSamples.Solves q i)
    [IsDedekindDomain (Cover q (curve E h hv br))]
    [IsDedekindDomain (Cover q (localCurve p q br (i w)))]
    (global : Global hv q a b br P P₀) :
    let hi := hw.map_of_injective i.injective
    let D := globalPointClass (real E h hv) (global.onCurve odd).1 /
      globalPointClass (real E h hv) (global.onCurve odd).2
    ∃ (u : ClassGroup (Cover q (localCurve p q br (i w)))) (b' : M),
      classMap q (baseMap E h hi) (curve_map E h hv br odd hi) D = u^(q^(br.depth q a b) : ℕ) ∧
      Reads q (ρ q M) (incl q M) (χ h br odd hi u) b' ∧
      (TestAt h br odd hw → ∀ c : M, c^q=c → b' ≠ 2*shift q (ρ q M (disk h br odd hi).E)*c) := by
  intro hi D
  have two := hq.out.two_le
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  have pos : 0 < q/2 := by omega
  let A := disk h br odd hi
  have hd := A.origin_dvd odd
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg A.kernel hd
  have hc := curve_map E h hv br odd hi
  obtain ⟨t,t₀,r,l,pair⟩ := global.common_parameters hg pos h.ne A.onto A.kernel
    (localReal E h hv hi) (incl_injective q M)
    ((baseMap E h hi).comp (real E h hv)) (integral E h hv hi) hd hc hs hr
  obtain ⟨a',ha',ha⟩ := VariableSplitWitt.scalar i pair.scalar
  have hγ : ρ q M A.γ = i (ρ q L (disk h br odd hw).γ) := by
    change ρ q M (VariableWittDisk.gamma p q br (i w)) =
      ρ q M (WittVector.map i (VariableWittDisk.gamma p q br w))
    rw [VariableSplitWitt.map_gamma br odd hw]
  have hE : ρ q M A.E = i (ρ q L (disk h br odd hw).E) :=
    (VariableSplitWitt.map_residue h br odd hw i).symm
  let v' := br.target (q/2) (2-(w^q+(w^q)⁻¹)) (ρ q L (origin p q br w))
  have mom (j : ℕ) (hj : j < q/2) : ρ q M r * ρ q M t₀^(2*j) = i (a' * v' j) := by
    dsimp only [v']
    rw [pair.moments j hj,delta_residue,map_mul,ha',VariableSplitWitt.target,
      VariableSplitWitt.map_origin br odd hw,map_sub,map_ofNat,map_add,map_inv₀,map_pow]
  obtain ⟨u,b',eq,read,out⟩ := A.division hg pos (incl_injective q M) hs hr pair.positive
    pair.difference solves hγ hE ha mom
  refine ⟨u,b',?_,read,?_⟩
  · dsimp only [D]
    rw [map_div,globalPointClass_map _ _ (incl_injective q M) hc hs _ pair.point,
      globalPointClass_map _ _ (incl_injective q M) hc hs _ pair.point₀,eq]
  · intro test
    rw [←VariableSplitWitt.map_residue h br odd hw i]
    exact out test

#print axioms integral
#print axioms delta_residue
#print axioms sign
#print axioms curve_map
#print axioms division

end
end Proofs.Beal.VariableSplitWittDisk
