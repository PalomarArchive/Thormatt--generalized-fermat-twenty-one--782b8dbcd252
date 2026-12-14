module

public import Proofs.Beal.VariableOrbitWittPlaces
import Mathlib.Tactic

/-! # Every place over q is realized in the Witt cyclotomic extension -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWittValuation
open NumberField IsDedekindDomain VariableAmbient VariableWitt
open VariableOrbitUnits (E O)
open scoped VariableOrbitUnits
open VariableOrbitInvisible (Γ)
open VariableOrbitWittPlaces
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8500

variable {N p q : ℕ} [NeZero N] [hq : Fact q.Prime]
local instance : IsGalois ℚ (E N) := IsCyclotomicExtension.isGalois {N} ℚ (E N)

variable {B K : Type} [CommRing B] [IsDedekindDomain B]
    [Field K] [Algebra B K] [IsFractionRing B K]

theorem same_value (hN : N = p*q) (hn : ¬q ∣ p)
    (v : HeightOneSpectrum (O N)) (h : (q:O N) ∈ v.asIdeal)
    (w : HeightOneSpectrum B) (hw : (q:B) ∈ w.asIdeal)
    (bound : ∃ e : ℕ, e ≤ q-1 ∧ w.intValuation (q:B) = WithZero.exp (-(e:ℤ)))
    (i : O N →+* B) (g : E N →+* K)
    (hi : ∀ x, algebraMap B K (i x) = g (algebraMap (O N) (E N) x))
    (lide : w.asIdeal.comap i = v.asIdeal) (x : E N) :
    w.valuation K (g x) = v.valuation (E N) x := by
  let _ : Algebra (O N) B := i.toAlgebra
  let _ : Module.IsTorsionFree (O N) B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      intro a b eq
      apply IsFractionRing.injective (O N) (E N)
      apply g.injective
      rw [←hi,←hi,show i a = i b from eq])
  let _ : w.asIdeal.LiesOver v.asIdeal := ⟨lide.symm⟩
  obtain ⟨e,le,val⟩ := bound
  have idx : w.asIdeal.ramificationIdx (O N) = 1 := by
    have ab := HeightOneSpectrum.intValuation_liesOver v w (q:O N)
    rw [map_natCast (algebraMap (O N) B)] at ab
    have nz : w.asIdeal.ramificationIdx (O N) ≠ 0 := by
      intro ez
      rw [ez,pow_zero] at ab
      exact (w.intValuation_lt_one_iff_mem _ |>.mpr hw).ne ab.symm
    rw [VariableOrbitRamification.value hN hn v h, val,
        ←WithZero.exp_nsmul,WithZero.exp_inj,nsmul_eq_mul] at ab
    have := hq.out.one_lt
    by_contra ne
    have g2 : 2 ≤ w.asIdeal.ramificationIdx (O N) := by omega
    have eq : (2:ℤ) ≤ (w.asIdeal.ramificationIdx (O N):ℤ) := by exact_mod_cast g2
    have le' : (e:ℤ) ≤ (q:ℤ)-1 := by omega
    nlinarith
  have comm (a : O N) :
      w.valuation K (g (algebraMap (O N) (E N) a)) =
      v.valuation (E N) (algebraMap (O N) (E N) a) := by
    rw [←hi,w.valuation_of_algebraMap,v.valuation_of_algebraMap]
    have h' := HeightOneSpectrum.intValuation_liesOver v w a
    rw [idx,pow_one] at h'
    exact h'.symm
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (O N) x
  rw [map_div₀,map_div₀,map_div₀,comm,comm]

theorem transport (hN : N = p*q) (hn : ¬q ∣ p)
    (v : HeightOneSpectrum (O N)) (h : (q:O N) ∈ v.asIdeal)
    (w : HeightOneSpectrum B) (hw : (q:B) ∈ w.asIdeal)
    (bound : ∃ e : ℕ, e ≤ q-1 ∧ w.intValuation (q:B) = WithZero.exp (-(e:ℤ)))
    (i : O N →+* B) (g : E N →+* K)
    (hi : ∀ x, algebraMap B K (i x) = g (algebraMap (O N) (E N) x)) :
    ∃ f : E N →+* K, ∀ x, w.valuation K (f x) = v.valuation (E N) x := by
  let P := w.asIdeal.comap i
  let R := Ideal.span {(q:ℤ)}
  have Pp : P.IsPrime := Ideal.comap_isPrime _ _
  have Pq : P.LiesOver R := by
    apply (Ideal.liesOver_span_iff Pp.ne_top (Nat.prime_iff_prime_int.mp hq.out)).mpr
    unfold P
    rw [map_natCast,Ideal.mem_comap,map_natCast]
    exact hw
  have Vq : v.asIdeal.LiesOver R := by
    apply (Ideal.liesOver_span_iff v.2.ne_top (Nat.prime_iff_prime_int.mp hq.out)).mpr
    rw [map_natCast]
    exact h
  obtain ⟨σ,eq⟩ := Ideal.exists_smul_eq_of_isGaloisGroup R v.asIdeal P Gal((E N)/ℚ)
  let ρ := MulSemiringAction.toRingHom Gal((E N)/ℚ) (O N) σ
  change v.asIdeal.map ρ = P at eq
  refine ⟨g.comp σ.toRingEquiv.toRingHom, same_value hN hn v h w hw bound (i.comp ρ)
    _ (fun a => hi (ρ a)) ?_⟩
  have le : v.asIdeal ≤ P.comap ρ := Ideal.map_le_iff_le_comap.mp eq.le
  exact (v.isMaximal.eq_of_le (Ideal.comap_isPrime (i.comp ρ) w.asIdeal).ne_top le).symm

theorem realized (hN : N = p*q) (hn : ¬q ∣ p)
    {M : Type} [Field M] [Finite M] [CharP M q] (f : E N →+* T q M)
    (v : HeightOneSpectrum (O N)) (h : (q:O N) ∈ v.asIdeal) :
    ∃ (g : E N →+* T q M) (ν : Valuation (T q M) Γ),
       ∀ x, ν (g x) = v.valuation (E N) x := by
  let _ := frac q M
  obtain ⟨w,hw,bound⟩ := exists_place q M
  let i : O N →+* A q M := (f.comp (algebraMap (O N) (E N))).codRestrict
    (integralClosure (W q M) (T q M)) (fun x =>
      IsIntegral.map_of_comp_eq (Int.castRingHom (W q M)) f (RingHom.ext_int _ _) x.property)
  obtain ⟨g,hg⟩ := transport hN hn v h w hw bound i f (fun _ => rfl)
  exact ⟨g,w.valuation (T q M),hg⟩

#print axioms realized
end
end Proofs.Beal.VariableOrbitWittValuation
