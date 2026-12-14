module

public import Proofs.Beal.VariableOrbitDefectAverage
public import Proofs.Beal.VariableR301DefectSupport
public import Proofs.Beal.VariableR301LiftWeights
import Mathlib.Tactic

/-! # Simultaneous tame normalization of the defect class at conductor 301

The same normalized class works at every compatible place. In particular
the integer specifying local membership in the branch line can vary with
the place.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301DefectNormalize
open NumberField VariableCover VariableLocalization
open VariableR301LiftWeights (multiplier weight)
open VariableR301DefectSupport (Supported act)
open VariableSplitTameLine (OnLine)
open VariableOrbitDefectAverage (Weights trace)
open scoped VariableR301GlobalField
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8000


theorem weights (m : ℕ) : Weights 43 42 (multiplier m) (weight m) := by
  unfold multiplier weight
  split_ifs <;> constructor <;> decide

private theorem mixed {C : Type*} [CommGroup C] (A : C →* C) (y : C) (n : ℤ)
    {e : ℕ} (h : A y=y^e) : A (y^n)=(y^n)^e := by
  rw [map_zpow,h]
  exact (map_zpow (powMonoidHom e) y n).symm

variable {L K : Type*} [Field L] [Field K]
    (A B C : L ≃+* L)
local notation "S" => act A
local notation "J" => act B
local notation "T" => act C

theorem local_zero (m : ℕ) (order : ∀ z, S^[42] z=z) {x e : PowerClasses 43 L}
    (fixed : S e=e) {f : L →+* K} {σ : K ≃+* K}
    (compat : ∀ z, f (A z)=σ (f z)) (line : OnLine 43 f x e) :
    powerMap 43 f (trace S (multiplier m) 42 x)=1 := by
  obtain ⟨n,hn⟩ := line
  have c := VariableR301DefectSupport.natural (A:=A) (σ:=σ) (f:=f) compat
  refine VariableOrbitDefectAverage.local_zero (C:=PowerClasses 43 L) (D:=PowerClasses 43 K)
    S (weights m) (fun z => VariableKernel.classes_exponent z) order
    (powerMap 43 f) (act σ) c (x:=x) ?_
  rw [c,hn,map_zpow,←c,fixed]

variable [NumberField L]

theorem normalize (m : ℕ) (σ : K ≃+* K)
    (order : ∀ z, S^[42] z=z)
    (conj : ∀ z, T (S z)=S (T^[weight m] z))
    (comm : Function.Commute J S)
    {x e : PowerClasses 43 L} (fixed : T e=e) (fix : S e=e)
    (away : Supported x) (sign : ∃ p : ℤ, x * J x=e^p)
    {n : ℤ} (hn : ¬(43:ℤ) ∣ n) (rel : T x/x=e^n) :
    ∃ y : PowerClasses 43 L, Supported y ∧ J y=y⁻¹ ∧ S y=y^weight m ∧ T y/y=e ∧
      ∀ f : L →+* K, (∀ z, f (A z)=σ (f z)) → OnLine 43 f x e → powerMap 43 f y=1 := by
  have tors : ∀ z : PowerClasses 43 L, z^43=1 := fun z => VariableKernel.classes_exponent z
  have avg := VariableOrbitDefectAverage.defect (C:=PowerClasses 43 L) (x:=x) (e:=e^n)
    S (weights m) tors T conj (by rw [map_zpow,fixed]) (by rw [map_zpow,fix]) rel 42
  obtain ⟨k,hk⟩ := VariableOrbitDefectAverage.normalize (C:=PowerClasses 43 L)
    (x:=trace S (multiplier m) 42 x) (e:=e) (weights m) T hn (tors e) avg
  refine ⟨(trace S (multiplier m) 42 x)^k,?_,?_,?_,hk,?_⟩
  · apply VariableR301DefectSupport.integer
    apply VariableOrbitDefectAverage.stable (C:=PowerClasses 43 L) S (multiplier m) Supported
      VariableR301DefectSupport.one VariableR301DefectSupport.mul _ _ away
    exact fun z h => VariableR301DefectSupport.power _ _ (VariableR301DefectSupport.rotate A z h)
  · obtain ⟨p,hp⟩ := sign
    have hj := VariableOrbitDefectAverage.negative (C:=PowerClasses 43 L) (x:=x)
      S (weights m) tors order J comm (by rw [hp,map_zpow,fix])
    rw [map_zpow,hj,inv_zpow]
  · exact mixed (C:=PowerClasses 43 L) S _ k
      (VariableOrbitDefectAverage.eigen S (weights m) tors order x)
  · intro f hf line
    rw [map_zpow,local_zero A m order fix (f:=f) (σ:=σ) hf line,one_zpow]

#print axioms weights
#print axioms local_zero
#print axioms normalize

end
end Proofs.Beal.VariableR301DefectNormalize
