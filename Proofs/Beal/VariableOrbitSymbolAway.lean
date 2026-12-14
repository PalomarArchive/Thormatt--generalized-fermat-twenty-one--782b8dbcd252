module

public import Proofs.Beal.VariableOrbitSymbolKummer
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.Tactic

/-! # The Kummer valuation of a class trivial on inertia

A root fixed by the inertia group belongs to its fixed field. The
ramification indices from the top to this field and to the original
field are both the order of inertia. Cancel this common positive
index in the two normalized valuation formulas.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSymbolAway
open IsDedekindDomain NumberField VariableOrbitSymbolKummer
noncomputable section
variable {ℓ : ℕ} [Fact ℓ.Prime]
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {L M : Type*} [Field L] [Field M] [NumberField L] [NumberField M]
    [Algebra L M] [IsGalois L M]

abbrev fixed (L : Type*) [Field L] [Algebra L M] (P : Ideal (𝓞 M)) : IntermediateField L M :=
  FixedPoints.intermediateField (P.inertia Gal(M/L))

theorem same_index (L : Type*) [Field L] [NumberField L] [Algebra L M] [IsGalois L M]
    (P : Ideal (𝓞 M)) [P.IsPrime] :
    P.ramificationIdx (𝓞 (fixed L P)) = P.ramificationIdx (𝓞 L) := by
  let H := P.inertia Gal(M/L)
  let K := fixed L P
  have : IsGaloisGroup H K M := IsGaloisGroup.subgroup Gal(M/L) L M H
  have : IsGaloisGroup Gal(M/L) (𝓞 L) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ L M
  have : IsGaloisGroup H (𝓞 K) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ K M
  have all : P.inertia H = ⊤ :=
    top_unique (fun g _ => Ideal.coe_mem_inertia.mp g.prop)
  change P.ramificationIdx (𝓞 K) = _
  rw [←Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 K)) P H,
    ←Ideal.card_inertia_eq_ramificationIdxIn (G:=H) _ P,all,
    ←Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 L)) P Gal(M/L),
    ←Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(M/L)) _ P]
  simp [H]

theorem downstairs {ξ : M} {d : Gal(M/L) → ZMod ℓ} {w : Lˣ} (h : Represents ξ d w)
    (v : HeightOneSpectrum (𝓞 L)) (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver v.asIdeal]
    (zero : ∀ g ∈ P.inertia Gal(M/L), d g = 0) :
    (ℓ:ℤ) ∣ WithZero.log (v.valuation L (w:L)) := by
  obtain ⟨x,hx,he⟩ := h
  let K := fixed L P
  have hxK : x ∈ K := by
    intro g
    change (g.val:Gal(M/L)) x = x
    rw [he,zero _ g.prop,ZMod.val_zero,pow_zero,one_mul]
  let y : K := ⟨x,hxK⟩
  have eq : algebraMap L M (w:L) = (algebraMap K M y)^ℓ := hx
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,inferInstance,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let r : HeightOneSpectrum (𝓞 K) := ⟨P.under (𝓞 K),inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot (P.under (𝓞 K))⟩
  have : u.asIdeal.LiesOver v.asIdeal := ‹P.LiesOver v.asIdeal›
  have : u.asIdeal.LiesOver r.asIdeal := Ideal.over_under (A:=𝓞 K) P
  have lhs := v.valuation_liesOver M u (w:L)
  rw [eq,map_pow,←r.valuation_liesOver M u y,same_index L u.asIdeal] at lhs
  have hlog := congrArg WithZero.log lhs
  simp only [WithZero.log_pow,nsmul_eq_mul] at hlog
  refine ⟨WithZero.log (r.valuation K y),?_⟩
  apply mul_left_cancel₀ (show (u.asIdeal.ramificationIdx (𝓞 L):ℤ) ≠ 0 from
    Int.ofNat_ne_zero.mpr (Ideal.ramificationIdx_pos_of_isDedekindDomain' _ v.ne_bot).ne')
  rw [hlog,mul_left_comm]

#print axioms same_index
#print axioms downstairs

end
end Proofs.Beal.VariableOrbitSymbolAway
