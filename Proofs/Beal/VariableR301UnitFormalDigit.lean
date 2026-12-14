module

public import Proofs.Beal.VariableR301UnitFormalLift
import Mathlib.Tactic

/-! # Only the residue of the formal real torsion coordinate matters

The mod-43 logarithmic coordinate vanishes on T by the local radical,
and on D by its weight. Hence any symmetric array of lifts of the
first real torsion digit gives the true doubled-precision residual.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitFormalDigit
local notation "E" => VariableOrbitUnits.E 301
open VariableR301UnitAction VariableR301UnitObstruction
open VariableR301UnitClosed VariableR301UnitLocalData VariableR301UnitRealLift
open VariableR301UnitRealResidue VariableSplitSymbolTorsionLift VariableSplitFiltrationStep
open VariableR301UnitAnchor VariableR301Boundary VariableR301CubicData VariableR301UnitReal
open VariableSplitSymbolCoordinate VariableR301UnitFormalLift
open VariableR301UnitFormalResidual (Grid)
open VariableR301UnitTorsion (bar)
open VariableR301UnitWord (T)
open VariableR301BranchUnit (D D_eq)
open VariableR301LocalData (Base)
open VariableR301Admissible (z ξ hz hξ)
open VariableR301Centered (Good)
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500
variable {m : ℕ} (hm : Good m)

variable {K : Type*} [Field K] {ι : E →+* K} (h : Base m ι)

def logarithm (x : E) : R := by
  classical
  exact if x = 0 then 0 else red (h.L (ι x))

def torsion (x : E) : R := by
  classical
  exact if x = 0 then 0 else h.R (ι x)

theorem linear : Functional (logarithm h) := by
  classical
  refine ⟨by simp [logarithm],?_⟩
  intro x y nx ny
  simp only [logarithm,ite_eq_right nx,ite_eq_right ny,ite_eq_right (mul_ne_zero nx ny),
    map_mul,h.linear ((map_ne_zero_iff ι ι.injective).mpr nx)
      ((map_ne_zero_iff ι ι.injective).mpr ny),map_add]

theorem additive : Functional (torsion h) := by
  classical
  refine ⟨by simp [torsion],?_⟩
  intro x y nx ny
  simp only [torsion,ite_eq_right nx,ite_eq_right ny,ite_eq_right (mul_ne_zero nx ny),
    map_mul,h.add ((map_ne_zero_iff ι ι.injective).mpr nx)
      ((map_ne_zero_iff ι ι.injective).mpr ny)]

theorem torsion_ξ : torsion h ξ = 1 := by
  classical
  rw [torsion,ite_eq_right (VariableR301Admissible.hξ.ne_zero (by decide)),h.normal]

theorem side_zero (wt : ∀ {x : K}, x ≠ 0 →
    h.w.b * red (h.L (h.w.σ x)) = h.w.z * red (h.L x)) :
    red (h.L (ι (D:E))) = 0 := by
  have fixed : b s (D:E) = (D:E) := by
    have z' : b s z = z := by rw [b_z,ite_eq_left (by decide)]
    simp only [D_eq,map_mul,map_pow,map_sub,map_one,z']
  have v := wt ((map_ne_zero_iff ι ι.injective).mpr D.ne_zero)
  rw [←h.ext,fixed] at v
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr v.symm))).resolve_left
    (sub_ne_zero.mpr h.tame.weight)

include hm in
theorem log_data {t : K} (ht : t^43 = ι (T m)) (kill : h.L (ι ξ) = 0)
    (side : red (h.L (ι (D:E))) = 0) : Log h (real (logarithm h)) := by
  classical
  have k : logarithm h ξ = 0 := by
    rw [logarithm,ite_eq_right (VariableR301Admissible.hξ.ne_zero (by decide)),kill,map_zero]
  have l {x : E} (nx : x ≠ 0) : logarithm h x = red (h.L (ι x)) :=
    ite_eq_right nx
  refine ⟨symmetric (linear h),?_,?_,?_,?_⟩
  · intro u
    obtain ⟨hi,_,hij,_⟩ := valid_row hm u.2
    have e := VariableR301UnitAtoms.first (linear h) u.1 _ _ ((rows m).get u.2).2.2.1
      ((rows m).get u.2).2.2.2 hi hij
    rw [k,mul_zero,zero_div,sub_zero] at e
    exact (l (X_ne hm u)).symm.trans e
  · intro u
    obtain ⟨_,hj,hij,_⟩ := valid_row hm u.2
    have e := VariableR301UnitAtoms.second (linear h) u.1 _ _ ((rows m).get u.2).2.2.1
      ((rows m).get u.2).2.2.2 hj hij
    rw [k,mul_zero,zero_div,add_zero,map_sub,map_one] at e
    rw [show 1-arg m ι u = ι (1-X u) by rw [map_sub,map_one];rfl]
    exact (l (Y_ne hm u)).symm.trans e
  · apply mul_left_cancel₀ (by decide : (2:R) ≠ 0)
    rw [←VariableR301UnitWord.left m (linear h),mul_zero]
    by_cases z : T m = 0
    · exact z ▸ (linear h).1
    have nt : t ≠ 0 := by
      intro w
      exact z (ι.map_eq_zero_iff.mp (ht.symm.trans (by rw [w,zero_pow (by decide)])))
    have c : Character (fun x => red (h.L x)) :=
      fun {_ _} nx ny => (congrArg red (h.linear nx ny)).trans (map_add _ _ _)
    rw [l z,←ht]
    simpa [show (43:R)=0 by decide] using c.zpow nt (43:ℤ)
  · rw [←VariableR301UnitWord.right (linear h),l D.ne_zero,side]

theorem bar_W (i : S) (a : R) : b bar (W i a) = W (-i) (-a) := by
  rw [W,W_action,show sign7 bar.1 = -1 by decide,show (bar.2:R) = -1 by rfl,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,neg_one_mul,neg_one_mul]

theorem array {φ : E → B} (e : EvenLift h φ) (zero : φ 0 = 0) :
    Symmetric (VariableR301UnitFormalResidual.read φ) ∧ ∀ i a,
      red (VariableR301UnitFormalResidual.read φ i a) = real (torsion h) i a := by
  classical
  constructor
  · intro i a
    simp only [VariableR301UnitFormalResidual.read,←bar_W]
    simpa only [map_sub,map_one] using e.stable (1-W i a)
  intro i a
  have l := additive h
  have mono := monomial l i a
  rw [torsion_ξ,mul_one] at mono
  rw [VariableR301UnitFormalResidual.read,real,torsion_ξ,mul_one]
  by_cases w : W i a = 1
  · have za : a = 0 := by rw [←mono,w,one l]
    rw [w,sub_self,zero,map_zero,za,l.1,zero_div,sub_zero]
  have n := sub_ne_zero.mpr (Ne.symm w)
  have nb := (map_ne_zero_iff _ (b bar).injective).mpr n
  have t : 2 * red (φ (1-W i a)) =
      torsion h (1-W i a) + torsion h (b bar (1-W i a)) := by
    rw [e.red_real n,torsion,ite_eq_right n,torsion,ite_eq_right nb]
  have u := nz i a
  rw [map_sub,map_one,bar_W,W_inv,show 1-(W i a)⁻¹ = -(1-W i a)/W i a by field_simp;ring,
    VariableR301UnitReal.div l (neg_ne_zero.mpr n) u,neg l,mono] at t
  have : (2:R) ≠ 0 := by decide
  apply mul_left_cancel₀ this
  rw [t,mul_sub,mul_div_cancel₀ _ this]
  ring


include hm in
theorem normalize {φ : E → B} (e : EvenLift h φ) :
    ∃ ψ, EvenLift h ψ ∧ ψ 0 = 0 ∧ realResidue h ψ = realResidue h φ := by
  classical
  let ψ := fun x : E => if x=0 then 0 else φ x
  refine ⟨ψ,⟨?_,?_,?_⟩,ite_eq_left rfl,?_⟩
  · intro x y nx ny
    simp only [ψ,ite_eq_right nx,ite_eq_right ny,ite_eq_right (mul_ne_zero nx ny),e.lin nx ny]
  · intro x
    simp only [ψ,(map_eq_zero_iff _ (b bar).injective),e.stable]
  · intro x nx
    simp only [ψ,ite_eq_right nx,e.red_real nx]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ψ,ite_eq_right (X_ne hm k),ite_eq_right (Y_ne hm k)]

include hm in
theorem independent {t : K} (ht : t^43 = ι (T m)) (kill : h.L (ι ξ) = 0)
    (side : red (h.L (ι (D:E))) = 0) {F : Grid} (hf : Symmetric F)
    (lift : ∀ i a, red (F i a) = real (torsion h) i a)
    {φ : E → B} (e : EvenLift h φ) :
    realResidue h φ = VariableR301UnitFormalResidual.residual h F := by
  obtain ⟨ψ,k,z,eq⟩ := normalize hm h e
  obtain ⟨sym,red'⟩ := array h k z
  rw [←eq,VariableR301UnitFormalResidual.actual hm h k]
  exact same hm h (log_data hm h ht kill side) sym hf (fun i a => (red' i a).trans (lift i a).symm)

include hm in
theorem nonzero (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {t : K} (ht : t^43 = ι (T m)) (kill : h.L (ι ξ) = 0)
    (side : red (h.L (ι (D:E))) = 0) {F : Grid} (hf : Symmetric F)
    (lift : ∀ i a, red (F i a) = real (torsion h) i a)
    (nz : VariableR301UnitFormalResidual.residual h F ≠ 0) : h.Nonzero Ω := by
  apply VariableR301UnitRealResidue.nonzero hm h Ω kill
  intro φ e
  rwa [independent hm h ht kill side hf lift e]

#print axioms side_zero
#print axioms log_data
#print axioms array
#print axioms independent
#print axioms nonzero
end
end Proofs.Beal.VariableR301UnitFormalDigit
