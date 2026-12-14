module

public import Proofs.Beal.VariableR301UnitLocalData
public import Proofs.Beal.VariableSplitSymbolTransport
import Mathlib.Tactic

/-! # Local nonvanishing for the unit family from the lifted digit

Restrict the given number-field symbols through the local embedding.
Simultaneous inversion on the first radicals is inherited from the
given complement. The comparison on the local orbited arguments then
gives the desired value on the original finite Galois group.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301UnitLocalTest
open VariableR301LocalData
open VariableR301Admissible (ξ hξ)
local notation "E" => VariableOrbitUnits.E 301
open NumberField VariableR301UnitAction VariableR301UnitObstruction
open VariableR301UnitClosed VariableR301UnitWord VariableR301UnitLocalData
open VariableSplitSymbolTorsionLift VariableSplitSymbolCochain VariableSplitSymbolSwap
open VariableR301SymbolAssembled VariableOrbitSymbolTower VariableSplitSymbolTransport
open VariableSplitSymbolProduct VariableSplitSection VariableOrbitSymbolRestriction
open VariableR301UnitTorsion (bar)
open VariableSplitCocycle (alternating)
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : NeZero (2 : ZMod 43) := ⟨by decide⟩
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable {L : Type} [Field L] [NumberField L] [Algebra E L]
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {ι : E →+* K}

theorem localTest {m : ℕ} (hm : VariableR301Centered.Good m) (h : Base m ι) (small : h.Small Ω) (nz : h.Nonzero Ω)
    (u : Δ →* Gal(L/ℚ)) (ext : ∀ d, Extends (b d) (u d))
    (f : L →+* K) (hf : ∀ x, f (algebraMap E L x) = ι x)
    {x : L} (hx : x^43 = algebraMap E L (T m)) :
    LocalTest Ω b u (A m) (a m) f h.digit := by
  intro M _ _ _ _ _ _ _ α β γ D v hv pow vl vr e he g t act match_g
  have : CharZero Ω := charZero_of_injective_ringHom (e.comp (algebraMap E M)).injective
  have eq (x : E) : e (algebraMap E M x) = algebraMap K Ω (ι x) := by
    rw [IsScalarTower.algebraMap_apply E L M,he,hf]
  have root : e (algebraMap E M rootOfUnity) = algebraMap K Ω (ι ξ) := eq ξ
  have run : h.Acts g := by
    intro z w n hw
    rw [←root]
    exact act (Units.mk0 z n) w hw.symm
  obtain ⟨r,hr⟩ := exists_lift Ω (hξ.map_of_injective ι.injective) h.add
  let p := h.inputs hr run
  have px (k : J m) : e (α k) ^ 43 = algebraMap K Ω (arg m ι k) := by
    rw [←map_pow,pow k.1 k.2,eq]
    rfl
  have real : RealRoots m ι (e ∘ α) (e ∘ β) := by
    refine ⟨M, inferInstance, inferInstance, v bar, e, α, β, eq, ?_,
      fun k => pow k.1 k.2, ?_,fun k => (vl bar k.1 k.2).symm,
      fun k => (vr bar k.1 k.2).symm,fun _ => rfl,fun _ => rfl⟩
    · intro z
      rw [IsScalarTower.algebraMap_apply E L M,hv,ext bar,←IsScalarTower.algebraMap_apply E L M]
    · intro k
      rw [(D k).pair,pow k.1 k.2,map_sub,map_one]
  have projected' := projected ι hm h.w h.weight h.ext
  have closed' := closed ι hm (t:=f x) (by rw [←map_pow,hx,hf])
  have d (k : J m) : Data 43 Gal(Ω/K) p.ξ (e (α k)) (e (β k)) (e (γ k)) := by
    refine ⟨p.prim.map_of_injective (algebraMap K Ω).injective, fun s => s.commutes _,
      (map_ne_zero_iff e e.injective).mpr (D k).a,(map_ne_zero_iff e e.injective).mpr (D k).b,
      ?_,?_,?_⟩
    · rw [←map_pow,(D k).pair,map_sub,map_one,map_pow]
    · intro s
      rw [px]
      exact s.commutes _
    · rw [←map_pow,(D k).root,map_div₀,map_G,map_G,map_one,root]
      rfl
  have result := VariableSplitSymbolComparison.detect p (by decide) h.raw
    (small hr run) h.tame projected' closed' d px (coeff_red m) (nz hr real)
  have agrees : (∑ i, a m i * C (d i) p.g) = sum D (a m) (lower E L M t) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨hm,hn,hc⟩ := mapped (D k) e (show e (algebraMap E M rootOfUnity) = p.ξ from root)
      (d k) (g:=p.g) (g':=lower E L M t) (fun z => (match_g z).symm)
    rw [C,alternating,alternating,hc,hm,hn]
  exact agrees ▸ result

#print axioms localTest
end
end Proofs.Beal.VariableR301UnitLocalTest
