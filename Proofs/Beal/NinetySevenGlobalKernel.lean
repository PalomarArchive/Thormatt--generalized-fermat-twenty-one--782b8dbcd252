module

public import Proofs.Beal.NinetySevenSaturation
public import Proofs.Beal.SeventeenGlobalIsogenyLift
import all Proofs.Beal.NinetySevenSaturation
import all Proofs.Beal.NinetySevenRotation
import all Proofs.Beal.SeventeenFunctionNormTransfer
import Mathlib.Tactic

/-! # The global Kummer kernel on all three exponent-97 curves -/

@[expose] public section
namespace Proofs.Beal.NinetySevenGlobalKernel
open Polynomial ElevenAffineRing SeventeenCurveDescent SeventeenCurveLocalization
open SeventeenFunctionNormTransfer SeventeenReducedCharacter SeventeenSplitFunctionNorm
open SeventeenRotationKernel SeventeenCyclicIdealLift SeventeenKummerEvaluation
open NinetySevenRotation NinetySevenSaturation
noncomputable section

private def traceCoefficient : basisField := ⟨traceZ,Subfield.subset_closure (Or.inl rfl)⟩
private def quadratic : basisField[X] := X^2 - C traceCoefficient*X+1
private theorem quadratic_vanishes : aeval z quadratic=0 := by
  simp only [quadratic,map_add,map_sub,map_pow,aeval_X,map_mul,aeval_C,map_one]
  change z^2-(z+z⁻¹)*z+1=0
  field_simp [z_ne_zero]
  ring

private theorem quadratic_monic : quadratic.Monic := by
  show (X^2 - C traceCoefficient*X+1).Monic
  rw [show (X^2 - C traceCoefficient*X+1 : basisField[X]) =
      X^2+(1-C traceCoefficient*X) by ring]
  apply monic_X_pow_add
  compute_degree!

private theorem z_integral : IsIntegral basisField z := ⟨quadratic,quadratic_monic,quadratic_vanishes⟩
local instance upperFinite : FiniteDimensional basisField upper :=
  IntermediateField.adjoin.finiteDimensional z_integral

theorem upper_degree : Module.finrank basisField upper=2 := by
  have degree : quadratic.natDegree=2 := by unfold quadratic; compute_degree!
  have le : Module.finrank basisField upper≤2 := by
    rw [upper,IntermediateField.adjoin.finrank z_integral,←degree]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd basisField z quadratic_vanishes) quadratic_monic.ne_zero
  have pos := Module.finrank_pos (R:=basisField) (M:=upper)
  have ne : Module.finrank basisField upper≠1 := by
    intro one
    obtain ⟨y,hy⟩ := IntermediateField.finrank_adjoin_simple_eq_one_iff.mp one
    have fixedZ : conjugation z=z := by
      rw [←hy]
      exact fixed_on_small (baseEmbedding y)
    have sq : z^2=1 := by
      calc
        z^2 = (conjugation z)*z := by rw [fixedZ,sq]
        _ = 1 := by rw [conjugate_z,inv_mul_cancel₀ z_ne_zero]
    have := z_primitive.dvd_of_pow_eq_one _ sq
    omega
  omega

section Kernel
variable {k E : Type*} [Field k] [CharZero k] [Field E] [CharZero E]
  [Algebra k E] [FiniteDimensional k E] {d : k}
  [IsDedekindDomain (Cover d)] [Fact (Irreducible (branchPoly d))]
local instance : Module.Free k[X] (Cover d) := Module.Free.of_basis (basis d).basis
local instance : Module.Finite k[X] (Cover d) := (basis d).finite

/-- A trivial evaluation of the signed character has a preimage under one minus
rotation. Transfer only uses the constant extension degree and the degree-two
bound on a reduced divisor. -/
theorem lift_signed (r : k) (hr : IsPrimitiveRoot r 5) (B : E)
    (square : B^2=algebraMap k E d) (nonsquare : ∀ y:k,y^2≠d)
    (cop : (Module.finrank k E).Coprime 5)
    (P : ClassGroup (Cover d)) (trivial : signedCharacter B square P=1) :
    ∃ Q : ClassGroup (Cover d), Q/rotateClass r hr.pow_eq_one Q=P := by
  classical
  have dn : d≠0 := fun h => nonsquare 0 (by simp [h])
  let : IsDedekindDomain (Curve d) := ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr dn)
  let f := ClassGroup.mulEquiv (curveEquiv d).symm
  obtain ⟨u,v,mon,deg,_,cv,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (f.symm P)
  have pair : P=pairClass d u v := f.symm_apply_eq.mp rep
  have divides : u∣branchPolynomial (-d)-v^2 := by simpa only [neg_sub] using dvd_neg.mpr cv
  have cn := constant_ne_zero nonsquare (by simpa [branchPolynomial] using divides)
  obtain ⟨a,ha,ev⟩ := character_pair B square dn u v mon divides cn
  have one : (QuotientGroup.mk' (fifthPowers E)) a=1 := by
    rw [←ev,←pair]
    change (signedCharacter B square P)^3=1
    rw [trivial,one_pow]
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp one
  let U := u.map (algebraMap k E)
  let L := U.SplittingField
  let i := algebraMap E L
  let : SMul k L := Algebra.toSMul
  let : Module k L := Algebra.toModule
  let : FiniteDimensional k L := Module.Finite.trans E L
  have comp : algebraMap k L=i.comp (algebraMap k E) := IsScalarTower.algebraMap_eq k E L
  let e := i B
  have he : algebraMap k L d=e^2 := by rw [comp,RingHom.comp_apply,←square,map_pow]
  have en : e≠0 := fun h => (map_ne_zero (algebraMap k L)).mpr dn
    (he.trans (by rw [h,zero_pow (by decide : 2≠0)]))
  let : IsDedekindDomain (Cover (e^2)) := cover_dedekind (pow_ne_zero 2 en)
  have rank : Module.finrank E L≤2 := splitting_rank U (natDegree_map_le.trans deg)
  have pos := Module.finrank_pos (R:=E) (M:=L)
  have totalCop : (Module.finrank k L).Coprime 5 := by
    rw [←Module.finrank_mul_finrank k E L,Nat.coprime_mul_iff_left]
    refine ⟨cop,?_⟩
    rcases (show Module.finrank E L=1 ∨ Module.finrank E L=2 by omega) with h|h <;> rw [h] <;> decide
  have split : (u.map (algebraMap k L)).Splits := by
    rw [comp]; simpa only [U,Polynomial.map_map] using SplittingField.splits U
  have lifted : ∃ t : L, t^5=value (u.map (algebraMap k L)) (v.map (algebraMap k L)) e := by
    refine ⟨i (w:E),?_⟩
    rw [comp]
    have powEq : (w:E)^5=(a:E) := congrArg Units.val hw
    simpa only [map_pow,value_map,Polynomial.map_map] using congrArg i (powEq.trans ha)
  obtain ⟨p,monic,span,hn⟩ := descend_graph d e _ (hr.map_of_injective (algebraMap k L).injective)
    he en totalCop u v mon deg cn divides split lifted
  obtain ⟨s,t,sn,tn,eq⟩ := SeventeenGlobalIsogenyLift.clear_norm d p monic.ne_zero hn
  have nrm : Ideal.relNorm k[X] (graph d u v)*Ideal.span {Algebra.norm k[X] t} =
      Ideal.span {Algebra.norm k[X] s} := by rw [span,Ideal.span_singleton_mul_span_singleton,eq]
  obtain ⟨Q,hQ⟩ := norm_lift d r hr (graphIdeal d u v) s t sn tn nrm
  have graphRep : pairClass d u v=ClassGroup.mk0 (graphIdeal d u v) := ClassGroup.mulEquiv_mk0 _ _
  exact ⟨Q,hQ.trans (graphRep.symm.trans pair.symm)⟩
end Kernel

/-- The global lift input on the actual number fields, with no arithmetic hypothesis. -/
theorem global_lift (b : Branch) (p : Global b) (zero : globalCharacter b p=0) :
    ∃ w, w-turnG b w=p := by
  have cop : (Module.finrank basisField upper).Coprime 5 := by rw [upper_degree]; decide
  obtain ⟨q,hq⟩ := lift_signed NinetySevenSaturation.globalRoot global_primitive (globalBeta b) (beta_square b)
    (global_nonsquare b) cop p.toMul (congrArg Additive.toMul zero)
  exact ⟨Additive.ofMul q,Additive.toMul.injective hq⟩

/-- Equality of the signed character kernel and the image of one minus rotation. -/
theorem kernel_iff (b : Branch) (p : Global b) :
    globalCharacter b p=0 ↔ ∃ w, w-turnG b w=p := by
  refine ⟨global_lift b p,?_⟩
  rintro ⟨w,rfl⟩
  let v := signedCharacter (globalBeta b) (beta_square b) ((w-turnG b w).toMul)
  have cube : v^3=1 := character_isogeny (globalBeta b) (beta_square b)
    NinetySevenSaturation.globalRoot global_primitive.pow_eq_one w.toMul
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (fifthPowers upper) v
  have five : v^5=1 := by
    rw [←hu,←map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
  change v=1
  have order : orderOf v ∣ Nat.gcd 3 5 :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one cube) (orderOf_dvd_of_pow_eq_one five)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp order)

/-- Both remaining arithmetic hypotheses concern the explicit unit space. -/
theorem obstruction (b : Branch)
    (unitImage : ∀ p, globalCharacter b p∈unitSpace)
    (detect : ∀ v ∈ unitSpace, restrictValues v=0 → v=0)
    (m : ℕ) (q : CurveGroup b) (hq : (5^m:ℕ) • q∈Set.range (loc b))
    (fixed : conjugateValue (character b q)=character b q) : character b q=0 :=
  excludes_division b unitImage detect (global_lift b) m q hq fixed

end
end Proofs.Beal.NinetySevenGlobalKernel
