module

public import Proofs.Beal.VariableConductorDisk
public import Proofs.Beal.VariableConductorPoint
public import Proofs.Beal.VariableConductorTwists
public import Proofs.Beal.VariableSplitResidue
public import Proofs.Beal.VariableSplitWittDisk
import Mathlib.Tactic

/-! # The twisted disk over an unrestricted residue field

Construct the disk over the whole Witt ring. Its first digit commutes
with extension, and the ordinary ramified lift certificate gives both
local checks for all conductor exponents via the same eliminant.
-/

@[expose] public section
namespace Proofs.Beal.VariableConductorSplitDisk
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real real_compat embed f_embed)
open VariableSplitWittDisk (baseMap localReal integral)
open VariableConductorDisk (gamma gamma_value gamma_nonzero digit_exists)
open VariableConductorTwists (eliminant twisted_test)
open VariableResidue (ev)
open VariableSplitSamples (transport)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {L : Type*} [Field L] [Finite L] [CharP L q] {w : L}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (r : ℕ)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)

abbrev origin (p q r : ℕ) [Fact q.Prime] (w : L) [CharP L q] : W q L :=
  -(gamma p q r w)^2

abbrev square (p q r : ℕ) [Fact q.Prime] (w : L) [CharP L q] : W q L :=
  gamma p q r (w^q)^2

def disk : VariableSplitLocal.Disk q (ρ q L) (origin p q r w) (square p q r w) where
  onto := onto q L
  kernel := kernel q L
  γ := gamma p q r w
  β := gamma p q r (w^q)
  E := (digit_exists h.ne h.odd odd hw r).choose
  nonzero := gamma_nonzero h.ne h.odd odd hw r
  origin := rfl
  square := rfl
  digit := (digit_exists h.ne h.odd odd hw r).choose_spec

def TestAt : Prop :=
  VariableSplitSamples.Test q (ρ q L (disk h r odd hw).γ) (ρ q L (disk h r odd hw).E) infinityTarget

def Shift : Prop := shift q (ρ q L (disk h r odd hw).E) ≠ 0

/-- Apply the uniform criterion to the base lift at a single root. -/
theorem tests {c : VariableAwayResidue.Cert} (hd : q ∣ p-1) (hc : c.liftCheck p q .ramified)
    (good : eliminant q (shift q (ev w c.E)) (ev w c.G) ≠ 0) :
    Shift h r odd hw ∧ TestAt h r odd hw := by
  obtain ⟨m,hm⟩ := hd
  have hp' : p = 1 + q*m := by have := hp.out.one_le; omega
  let A := VariableSplitWitt.disk h .ramified odd hw
  let D := disk h r odd hw
  have nz : A.γ ≠ 0 := fun he => A.nonzero (by rw [he,map_zero])
  obtain ⟨hg,he⟩ := VariableSplitResidue.residues h odd hw hc
  rw [←hg,←he] at good
  have d : (p:W q L)^r * A.β = ((p:W q L)^r * A.γ)^q * (1+q*D.E) := D.digit
  obtain ⟨hs,ht⟩ := twisted_test (ρ q L) hp' nz A.digit d good
  have first : transport (ρ q L D.γ) infinityTarget 0 = ρ q L D.γ := by
    simp [transport,infinityTarget]
  have total : ∑ i ∈ Finset.range (q/2), transport (ρ q L D.γ) infinityTarget i =
      ρ q L D.γ := by
    rw [Finset.sum_eq_single 0]
    · exact first
    · intro i _ hi
      simp [transport,infinityTarget,hi]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by have := hq.out.two_le; omega))).elim
  refine ⟨hs,?_⟩
  change VariableSplitSamples.Test q (ρ q L D.γ) (ρ q L D.E) infinityTarget
  rw [VariableSplitSamples.Test,first,total]
  exact ht

section Extension
variable {M : Type*} [Field M] [Finite M] [CharP M q]

include hw odd in
omit [Finite L] in
theorem map_gamma (i : L →+* M) :
    WittVector.map i (gamma p q r w) = gamma p q r (i w) := by
  rw [gamma,gamma,map_mul,map_pow,map_natCast,VariableSplitWitt.map_gamma .ramified odd hw]

theorem map_digit (i : L →+* M) :
    WittVector.map i (disk h r odd hw).E = (disk h r odd (hw.map_of_injective i.injective)).E := by
  let D := disk h r odd (hw.map_of_injective i.injective)
  have hd := congrArg (WittVector.map i) (disk h r odd hw).digit
  have gm : WittVector.map i (disk h r odd hw).γ = D.γ := map_gamma r odd hw i
  have bm : WittVector.map i (disk h r odd hw).β = D.β := by
    change WittVector.map i (gamma p q r (w^q)) = gamma p q r ((i w)^q)
    rw [map_gamma r odd (VariableAwayDisk.power_primitive h.ne hw),map_pow]
  rw [bm,D.digit,map_mul,map_pow,gm,map_add,map_one,map_mul,map_natCast] at hd
  have nz : D.γ ≠ 0 := fun e => D.nonzero (by rw [e,map_zero])
  have ht := add_left_cancel (mul_left_cancel₀ (pow_ne_zero _ nz) hd)
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero) ht.symm

theorem map_residue (i : L →+* M) :
    i (ρ q L (disk h r odd hw).E) = ρ q M (disk h r odd (hw.map_of_injective i.injective)).E := by
  rw [←map_digit h r odd hw i]
  rfl

theorem Shift.map (hs : Shift h r odd hw) (i : L →+* M) :
    Shift h r odd (hw.map_of_injective i.injective) := by
  unfold Shift at *
  rw [← map_residue h r odd hw i]
  simpa only [shift,map_sub,map_sum,map_inv₀,map_natCast] using (map_ne_zero i).mpr hs

end Extension

abbrev curve := real E h hv (constant (D hv) (VariableConductorPoint.scale p q r))
def beta : E := VariableConductorPoint.beta p q r (embed E h hv v)

omit [IsCMField B] in
theorem scale : VariableExceptional.Scale p q (embed E h hv v)
    (VariableConductorPoint.scale p q r) := .inr (.inr ⟨q-1+r,rfl⟩)

theorem beta_square :
    beta E h hv r ^ 2 = algebraMap (VariableAwayFields.k E h) E (curve E h hv r) := by
  rw [beta,curve,real_compat,←VariableConductorPoint.beta_square, map_pow,
    VariableConductorPoint.map_beta]

omit [IsCMField B] in
theorem beta_neg : VariableAwayFields.j E h (beta E h hv r) = -beta E h hv r := by
  have hz := VariableAwayJointDisk.root E h hv
  have cj : (VariableAwayFields.j E h).toRingHom (embed E h hv v) = (embed E h hv v)⁻¹ :=
    VariableAwayFields.embed_conj E h hv (VariableAwayAssembly.root E h)
  refine (VariableConductorPoint.map_beta (VariableAwayFields.j E h).toRingHom p q r
    (embed E h hv v)).trans ?_
  rw [cj,beta,
    VariableConductorPoint.beta_inverse p q r (hz.ne_zero hp.out.ne_zero) (hz.ne_one hp.out.one_lt)]

abbrev localCurve (p q r : ℕ) [Fact q.Prime] (w : L) [CharP L q] :=
  incl q L (square p q r w)

abbrev localBeta := incl q L (disk h r odd hw).β

omit [IsCMField B] in
theorem sign : f E h hw (beta E h hv r) = localBeta h r odd hw := by
  change f E h hw (VariableConductorPoint.beta p q r (embed E h hv v)) =
    incl q L (gamma p q r (w^q))
  rw [VariableConductorPoint.map_beta,f_embed,gamma_value odd (VariableAwayDisk.power_primitive h.ne hw) r,
    liftRoot_pow,map_pow,Z]
  rfl

theorem localSquare :
    localBeta h r odd hw ^ 2 = localCurve p q r w :=
  (disk h r odd hw).beta_square (incl q L)

theorem localNe : localBeta h r odd hw ≠ 0 :=
  (disk h r odd hw).beta_ne (incl_injective q L)

include odd in
theorem curve_map :
    baseMap E h hw (curve E h hv r) = localCurve p q r w := by
  rw [baseMap,RingHom.comp_apply,←beta_square,map_pow,sign E h hv r odd hw,localSquare]

abbrev χ [Fact (Odd q)] [IsDedekindDomain (Cover q (localCurve p q r w))] :=
  VariableSplitSigned.signedCharacter q (localSquare h r odd hw) (localNe h r odd hw)

variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}

theorem division {M : Type*} [Field M] [Finite M] [CharP M q]
    {i : L →+* M} (solves : VariableSplitSamples.Solves q i)
    [IsDedekindDomain (Cover q (curve E h hv r))]
    [IsDedekindDomain (Cover q (localCurve p q r (i w)))]
    (global : VariableConductorPoint.Global hv q a b r P P₀) :
    let hi := hw.map_of_injective i.injective
    let D := globalPointClass (real E h hv) (global.onCurve).1 /
      globalPointClass (real E h hv) (global.onCurve).2
    ∃ (u : ClassGroup (Cover q (localCurve p q r (i w)))) (b' : M),
      classMap q (baseMap E h hi) (curve_map E h hv r odd hi) D = u^(q^(Branch.ramified.depth q a b) : ℕ) ∧
      Reads q (ρ q M) (incl q M) (χ h r odd hi u) b' ∧
      (TestAt h r odd hw → ∀ c : M, c^q=c → b' ≠ 2*shift q (ρ q M (disk h r odd hi).E)*c) := by
  intro hi D
  have two := hq.out.two_le
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  have pos : 0 < q/2 := by omega
  let A := disk h r odd hi
  have hd := A.origin_dvd odd
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg A.kernel hd
  have hc := curve_map E h hv r odd hi
  obtain ⟨t,t₀,z,l,pair⟩ := global.common_parameters hg A.onto A.kernel
    (localReal E h hv hi) (incl_injective q M)
    ((baseMap E h hi).comp (real E h hv)) (integral E h hv hi) hd hc hs hr
  obtain ⟨a',ha',ha⟩ := VariableSplitWitt.scalar i pair.scalar
  have hγ : ρ q M A.γ = i (ρ q L (disk h r odd hw).γ) := by
    change ρ q M (gamma p q r (i w)) =
      ρ q M (WittVector.map i (gamma p q r w))
    rw [map_gamma r odd hw]
  have hE : ρ q M A.E = i (ρ q L (disk h r odd hw).E) :=
    (map_residue h r odd hw i).symm
  have mom (j : ℕ) (hj : j < q/2) : ρ q M z * ρ q M t₀^(2*j) = i (a' * infinityTarget j) := by
    rw [pair.moments j hj,map_mul,ha']
    simp only [infinityTarget,apply_ite i,map_one,map_zero]
  obtain ⟨u,b',eq,read,out⟩ := A.division hg pos (incl_injective q M) hs hr pair.positive
    pair.difference solves hγ hE ha mom
  refine ⟨u,b',?_,read,?_⟩
  · dsimp only [D]
    rw [map_div,globalPointClass_map _ _ (incl_injective q M) hc hs _ pair.point,
      globalPointClass_map _ _ (incl_injective q M) hc hs _ pair.point₀,eq]
  · intro test
    rw [←map_residue h r odd hw i]
    exact out test

#print axioms tests
#print axioms map_digit
#print axioms Shift.map
#print axioms beta_square
#print axioms beta_neg
#print axioms sign
#print axioms curve_map
#print axioms division

end
end Proofs.Beal.VariableConductorSplitDisk
