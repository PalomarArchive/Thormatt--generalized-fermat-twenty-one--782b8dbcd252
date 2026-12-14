module

public import Proofs.Beal.VariableR301SymbolComplete
public import Proofs.Beal.VariableSplitSymbolAbsolute
public import Proofs.Beal.VariableOrbitSymbolExterior
public import Proofs.Beal.VariableOrbitSymbolLifts
import Mathlib.Tactic

/-! # A base-field exterior identity and a local evaluation suffice

Produce the normal number field and all the lifted symbols, identify
the Kummer characters in a formal exterior relation, and restrict a
local automorphism prescribing the chosen functional. The local test
is on compatible lifts of the first two radicals. The hypotheses do
not require a separate nonvanishing test on independently altered roots.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301SymbolAssembled
open NumberField IsDedekindDomain Polynomial VariableOrbitUnits
open VariableR301LiftWeights (weight)
open VariableR301LiftAction (poly)
open VariableR301GlobalField (tameGal signGal j tame_ξ)
open VariableR301Admissible (hξ)
open VariableSplitSection (Extends)
open VariableSplitInflation (extUnit)
open VariableOrbitSevenVirtual (Away)
open VariableOrbitSymbolAction
open VariableOrbitSymbolTower VariableOrbitSymbolProjector VariableR301SymbolUnits
open VariableSplitSymbolCochain VariableOrbitSymbolRestriction VariableOrbitSymbolExterior
open VariableCover VariableExclusion VariableLocalization
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "E" => VariableOrbitUnits.E 301
variable {m : ℕ} (hm : VariableR301Centered.Good m)

variable {I Δ : Type*} [Fintype I] [Group Δ] [Fintype Δ]

theorem argument_map {R S : Type*} [Field R] [Field S] (f : R →+* S)
    {x : R} (h : Argument x) : Argument (f x) := by
  obtain ⟨X,Y,hx,hy,rfl⟩ := h
  exact ⟨f X,f Y,by rw [←map_pow,hx,map_one],by rw [←map_pow,hy,map_one],
    by rw [map_div₀,map_sub,map_sub,map_one,map_mul]⟩

def orbit {M : Type*} [Field M] {α β : Δ × I → M} {a : Δ × I → ZMod 43}
    (d : Δ) {r : ZMod 43} {v : M ≃+* M}
    (vl : ∀ k i, α (d*k,i) = v (α (k,i))) (vr : ∀ k i, β (d*k,i) = v (β (k,i)))
    (wt : ∀ k i, r * a (d*k,i) = a (k,i)) : Orbit v r α β a where
  perm := (Equiv.mulLeft d).prodCongr (Equiv.refl I)
  left := fun k => vl k.1 k.2
  right := fun k => vr k.1 k.2
  coeff := fun k => wt k.1 k.2

variable {L : Type} [Field L] [NumberField L] [Algebra E L]
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

abbrev rootOfUnity := VariableR301Admissible.ξ

/-- Evaluate the symbol sum on any local automorphism realizing ℓ.
The finite field and roots are universally quantified, and exact
transport of the first two roots is retained. -/
def LocalTest (Ω : Type*) [Field Ω] [Algebra K Ω]
    (b : Δ →* Gal(E/ℚ)) (u : Δ →* Gal(L/ℚ))
    (A : I → E) (a : Δ × I → ZMod 43) (f : L →+* K) (ℓ : Kˣ → ZMod 43) : Prop :=
  ∀ {M : Type} [Field M] [NumberField M] [Algebra L M] [Algebra E M]
    [IsScalarTower E L M] [IsGalois L M] [Normal ℚ M]
    {α β γ : Δ × I → M}
    (D : ∀ k, Data 43 Gal(M/E) (algebraMap E M rootOfUnity) (α k) (β k) (γ k))
    (v : Δ → M ≃+* M),
    (∀ d x, v d (algebraMap L M x) = algebraMap L M (u d x)) →
    (∀ d i, α (d,i)^43 = algebraMap E M (b d (A i))) →
    (∀ k d i, α (k*d,i) = v k (α (d,i))) →
    (∀ k d i, β (k*d,i) = v k (β (d,i))) →
    ∀ (r : M →+* Ω), (∀ z, r (algebraMap L M z) = algebraMap K Ω (f z)) →
    ∀ (g : Gal(Ω/K)) (t : Gal(M/L)),
    (∀ (X : Kˣ) (x : Ω), algebraMap K Ω (X:K) = x^43 →
        g x = (r (algebraMap E M rootOfUnity))^(ℓ X).val * x) →
    (∀ x, r (t x) = g (r x)) → sum D a (lower E L M t) ≠ 0

theorem local_element [IsAlgClosed Ω] [IsGalois K Ω]
    {M : Type} [Field M] [NumberField M] [Algebra L M] [Algebra E M]
    [IsScalarTower E L M] [IsGalois L M] [Normal ℚ M]
    {b : Δ →* Gal(E/ℚ)} {u : Δ →* Gal(L/ℚ)}
    {A : I → E} {a : Δ × I → ZMod 43} {f : L →+* K} {ℓ : Kˣ → ZMod 43}
    (add : ∀ x y, ℓ (x*y) = ℓ x + ℓ y) (test : LocalTest Ω b u A a f ℓ)
    {α β γ : Δ × I → M}
    (D : ∀ k, Data 43 Gal(M/E) (algebraMap E M rootOfUnity) (α k) (β k) (γ k))
    (v : Δ → M ≃+* M)
    (hv : ∀ d x, v d (algebraMap L M x) = algebraMap L M (u d x))
    (pow : ∀ d i, α (d,i)^43 = algebraMap E M (b d (A i)))
    (vl : ∀ k d i, α (k*d,i) = v k (α (d,i)))
    (vr : ∀ k d i, β (k*d,i) = v k (β (d,i))) :
    ∃ (r : M →+* Ω) (t : Gal(M/L)), (∀ z, r (algebraMap L M z) = algebraMap K Ω (f z)) ∧
      (∀ x y, r x = algebraMap K Ω y → t x = x) ∧ sum D a (lower E L M t) ≠ 0 := by
  let : Algebra L Ω := ((algebraMap K Ω).comp f).toAlgebra
  let r : M →+* Ω := (IsAlgClosed.lift : M →ₐ[L] Ω).toRingHom
  have ex (z : L) : r (algebraMap L M z) = algebraMap K Ω (f z) :=
    (IsAlgClosed.lift : M →ₐ[L] Ω).commutes z
  have base : ∃ x : K, r (algebraMap E M rootOfUnity) = algebraMap K Ω x := by
    refine ⟨f (algebraMap E L rootOfUnity),?_⟩
    rw [IsScalarTower.algebraMap_apply E L M,ex]
  obtain ⟨g,t,hg,ht,_,hold⟩ := VariableSplitSymbolAbsolute.simultaneous f r ex
    (hξ.map_of_injective (algebraMap E M).injective) base ℓ add
  exact ⟨r,t,ex,hold,test D v hv pow vl vr r ex g t hg ht⟩

variable [IsSplittingField E L (poly m)]

include hm in
theorem obstruction [IsAlgClosed Ω] [IsGalois K Ω]
    (cop : Nat.Coprime 43 (Nat.card Δ))
    (b : Δ →* Gal(E/ℚ)) (u : Δ →* Gal(L/ℚ))
    (ext : ∀ d x, u d (algebraMap E L x) = algebraMap E L (b d x))
    {s j' : Δ} (hs : b s = tameGal) (hj' : b j' = signGal)
    {τ : Gal(L/E)} (ne : τ ≠ 1)
    (uniq : VariableR301SymbolCriterion.Unique (u s) (u j') τ m) {z : L} (nz : z ≠ 0)
    {W : E} (hz' : z^43 = algebraMap E L W)
    (rotate : τ z = algebraMap E L rootOfUnity * z)
    {y : Eˣ} (ay : Away 7 43 (extUnit E L y))
    (A : I → E) (ha : ∀ i, A i ≠ 0) (hb : ∀ i, A i ≠ 1)
    (arg : ∀ i, Argument (A i)) (a : Δ × I → ZMod 43)
    (wt : ∀ k i, 3^m * a (s*k,i) = a (k,i))
    (sg : ∀ k i, (-1) * a (j'*k,i) = a (k,i))
    (bound : Boundary (fun k : Δ × I => b k.1 (A k.2)) a W (y:E))
    {f : L →+* K} {ℓ : Kˣ → ZMod 43} (add : ∀ x y, ℓ (x*y) = ℓ x + ℓ y)
    (test : LocalTest Ω b u A a f ℓ)
    {w : Lˣ} (hw : Away 7 43 w)
    (nw : act 43 (u j').toRingEquiv (powerClass 43 w) = (powerClass 43 w)⁻¹)
    (tw : act 43 (u s).toRingEquiv (powerClass 43 w) = powerClass 43 w ^ weight m)
    (same : act 43 τ.toRingEquiv (powerClass 43 w) / powerClass 43 w =
      powerClass 43 (extUnit E L y)) :
    powerMap 43 f (powerClass 43 w) ≠ 1 := by
  have : IsGalois ℚ L := VariableR301LiftAction.galois hm L
  obtain ⟨M,_,_,_,_,_,_,_,α,β,γ,η,t,v,D,hη,ht,hv,pow,vl,vr⟩ :=
    VariableOrbitSymbolLifts.realize cop b u ext hξ A ha hb y τ
  have wz : (algebraMap L M z)^43 = algebraMap E M W := by
    rw [←map_pow,hz',←IsScalarTower.algebraMap_apply E L M]
  obtain ⟨T,root,boundary⟩ := relation hξ bound wz hη D (fun k => pow k.1 k.2)
  obtain ⟨r,g,ex,hold,hg⟩ := local_element add test D v hv pow vl vr
  have hS : Extends tameGal (u s) := by
    intro x
    rw [ext,hs]
  have vE (k : Δ) (x : E) : v k (algebraMap E M x) = algebraMap E M (b k x) := by
    rw [IsScalarTower.algebraMap_apply E L M,hv,ext,←IsScalarTower.algebraMap_apply E L M]
  have vs : v s (algebraMap E M rootOfUnity) = algebraMap E M rootOfUnity ^ 3 := by
    rw [vE,hs,show tameGal rootOfUnity = rootOfUnity^3 from tame_ξ,map_pow]
  have vj : v j' (algebraMap E M rootOfUnity) = algebraMap E M rootOfUnity := by
    rw [vE,hj',show signGal rootOfUnity = rootOfUnity from VariableR301Admissible.fix VariableR301GlobalField.hj]
  have rot : algebraMap L M (τ z) =
      algebraMap E M rootOfUnity * algebraMap L M z := by
    rw [rotate,map_mul,← IsScalarTower.algebraMap_apply E L M]
  have args (k : Δ × I) : Argument (α k ^ 43) := by
    rcases k with ⟨d,i⟩
    rw [pow]
    exact argument_map (algebraMap E M) (argument_map (b d).toRingHom (arg i))
  exact VariableR301SymbolComplete.obstruction hm ne hS uniq ht
    (hξ.map_of_injective (algebraMap E M).injective) (fun g => g.commutes rootOfUnity)
    nz rot root hη ay D a args boundary (hv s) (hv j') vs vj
    (orbit s (vl s) (vr s) wt) (orbit j' (vl j') (vr j') sg)
    f (algebraMap K Ω) r ex g hold hg hw nw tw same

#print axioms local_element
#print axioms obstruction

end
end Proofs.Beal.VariableR301SymbolAssembled
