module

public import Proofs.Beal.VariableOrbitLocalLog
public import Proofs.Beal.VariableOrbitLocalRank
public import Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # Simultaneous local tests on a corrected cyclotomic unit family

A real basis modulo powers leaves one slot for torsion. Project by 1−j,
where j fixes the q-th roots and translates the real family by J. If
the corrections disappear in this projection, the local logarithms
of the basic factors suffice to determine the possible power classes.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLocalKernel
open VariableOrbitUnits VariableOrbitBasis VariableOrbitLocalRank VariableOrbitLocalLog
open VariableOrbitLocalMap (Flat)
open VariableDetection (asUnit relativeClass)
open VariableExclusion (powerClass)
open VariableCover (PowerClasses)
open VariableKernel (classes_exponent)
open VariableLocalization (powerMap)
open NumberField Polynomial
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {N q p : ℕ} [NeZero N] {F : ℤ[X]} (hF : Valid N F)
  {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]
  {I : Type*} [Fintype I] {e : H → G N} {J : H}

def act (j : E N ≃+* E N) : U N →* U N :=
  Units.map (RingOfIntegers.mapRingEquiv j).toMonoidHom

def rel (j : E N ≃+* E N) : U N →* U N := MonoidHom.id _ / act j

theorem rel_val (j : E N ≃+* E N) (u : U N) :
    ((rel j u : O N) : E N) = (u:E N)/j (u:E N) := by
  rw [←VariableDetection.relative_val]
  rfl

def cls (q : ℕ) (N : ℕ) [NeZero N] : U N →* PowerClasses q (E N) :=
  (powerClass q).comp (asUnit (E N))

theorem rel_class (q : ℕ) (j : E N ≃+* E N) (u : U N) :
    relativeClass q j u = cls q N (rel j u) := rfl

variable {σ : E N ≃+* E N} {v : G N}

theorem act_factor (hs : σ (generator N) = generator N ^ (v:ZMod N).val) (a : G N) :
    act σ (factor hF a) = factor hF (v*a) := by
  apply Units.ext
  let f := (RingOfIntegers.mapRingEquiv σ).toRingHom
  have hf : f (gen N) = gen N ^ (v:ZMod N).val := by
    apply RingOfIntegers.coe_injective (K:=E N)
    exact hs
  change f (factor hF a : O N) = _
  rw [map_factor,hf,←pow_mul,factor_val,Units.val_mul,ZMod.val_mul,
    ←pow_eq_pow_mod _ (primitive N).pow_eq_one]

theorem act_real (hs : σ (generator N) = generator N ^ (v:ZMod N).val) (a : G N) :
    act σ (realFactor hF a) = realFactor hF (v*a) := by
  rw [realFactor,map_mul,act_factor hF hs,act_factor hF hs,mul_neg,realFactor]

theorem torsion (hs : σ (generator N) = generator N ^ (v:ZMod N).val)
    (ht : (q+(v:ZMod N).val)%N = (1+(v:ZMod N).val*q)%N) :
    (rel σ (torsionGen N))^q = rel σ (torsionGen N) := by
  change (torsionGen N / act σ (torsionGen N))^q = torsionGen N / act σ (torsionGen N)
  rw [div_pow,div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  have h : RingOfIntegers.mapRingEquiv σ (gen N) = gen N ^ (v:ZMod N).val := by
    apply RingOfIntegers.coe_injective (K:=E N)
    exact hs
  change gen N^q * RingOfIntegers.mapRingEquiv σ (gen N) =
    gen N * (RingOfIntegers.mapRingEquiv σ (gen N))^q
  rw [h,←pow_add,←pow_mul,←pow_succ',add_comm ((v:ZMod N).val*q)]
  exact pow_eq_pow_of_modEq ht (primitive N).pow_eq_one

def column (q : ℕ) (e : H → G N) (i : H) :=
  cls q N (realFactor hF (e i))

def character (e : H → G N) (χ : H → ZMod q) :=
  line (column hF q e) χ

omit [DecidableEq H] in
theorem eigen (add : ∀ i j, e (i+j)=e i*e j) (s : H)
    (hs : σ (generator N) = generator N ^ (e s:ZMod N).val)
    (χ : H → ZMod q) (mul : ∀ d k, χ (d+k)=χ d*χ k) :
    powerMap q σ.toRingHom (character hF e χ) = character hF e χ ^ (χ s).val := by
  refine line_eigen (column hF q e) (fun _ => classes_exponent _) χ mul s _ ?_
  intro k
  change cls q N (act σ (realFactor hF (e k))) = cls q N (realFactor hF (e (k+s)))
  rw [act_real hF hs,add,mul_comm (e s)]

variable [Fact q.Prime] (hN : N=p*q) (hpq : ¬q ∣ p) {z : ZMod q}
  (hz : IsPrimitiveRoot z p) (h₀ : Valid N (1-X))
  (add : ∀ i j, e (i+j)=e i*e j)
  {j : E N ≃+* E N}
  (hj : j (generator N) = generator N ^ (-(e J:ZMod N)).val)

include add hj in
omit [Fintype H] [DecidableEq H] in
theorem translate (i : H) :
    act j (realFactor hF (e i)) = realFactor hF (e (i+J)) := by
  have h : j (generator N) = generator N ^ ((-e J:G N):ZMod N).val := hj
  rw [act_real hF h,add,neg_mul,mul_comm (e J),realFactor,neg_neg,realFactor,mul_comm]

include hN hpq hz add hj h₀ in
omit [DecidableEq H] in
theorem vanishing (hp : 1 < p) (hq : 2 < q)
    (corr : ∀ i, realFactor hF (e i) / realFactor hF (e (i+J)) =
      realFactor h₀ (e i) / realFactor h₀ (e (i+J)))
    (x : H → ZMod q) (w : U N)
    (hu : Flat q (↑(rel j (word (fun i => realFactor hF (e i)) x) * w^q : U N) : O N)) :
    ∀ k, ∑ i, x i * (pair z (e (i+k):ZMod N) - pair z (e (i+k+J):ZMod N))=0 := by
  intro k
  have h := flat hN hpq hz (e k) _ hu
  rw [map_mul,digit_power,mul_one] at h
  have each (i : H) : digit hN hpq hz (e k) (rel j (realFactor hF (e i))) =
      Multiplicative.ofAdd (pair z (e (i+k):ZMod N) - pair z (e (i+k+J):ZMod N)) := by
    change digit hN hpq hz (e k) (realFactor hF (e i) / act j (realFactor hF (e i))) = _
    rw [translate hF add hj,corr,_root_.map_div,digit_pair hN hpq hz h₀ hp hq,
      digit_pair hN hpq hz h₀ hp hq,←add,←add,add_comm k i,←add_assoc,add_comm k i]
    rfl
  have eq := congrArg Multiplicative.toAdd h
  simp only [word,map_prod,map_pow,each,toAdd_prod,toAdd_pow,toAdd_one,toAdd_ofAdd,
    nsmul_eq_mul,ZMod.natCast_zmod_val] at eq
  exact eq

def test (z : ZMod q) (e : H → G N) (J i : H) :=
  pair z (e i:ZMod N) - pair z (e (i+J):ZMod N)

include hN hpq hz add hj h₀ in
theorem kernel (hp : 1 < p) (hq : 2 < q)
    (ht : (q+(-(e J:ZMod N)).val)%N = (1+(-(e J:ZMod N)).val*q)%N)
    (corr : ∀ i, realFactor hF (e i) / realFactor hF (e (i+J)) =
      realFactor h₀ (e i) / realFactor h₀ (e (i+J)))
    (ind : Independent q (family hF e))
    (size : Fintype.card H = NumberField.Units.rank (E N) + 1)
    {v : H → ZMod q} {c : ZMod q} {ψ : I → H → ZMod q}
    (miss : Missing (test z e J) v J c ψ)
    (u : U N) (hu : Flat q (rel j u : O N)) :
    ∃ b : I → ZMod q, relativeClass q j u = ∏ i, character hF e (ψ i) ^ (b i).val := by
  obtain ⟨x,w,rfl⟩ := representatives ind size u
  let y := fun i => if i=0 then 0 else x i
  let a := fun i => realFactor hF (e i)
  let t := (rel j (torsionGen N))^(x 0).val * rel j w
  have tor : (rel j (torsionGen N))^q = rel j (torsionGen N) :=
    torsion (v := -e J) hj ht
  have split : rel j (word (family hF e) x * w^q) = rel j (word a y) * t^q := by
    rw [family,VariableOrbitMatrix.split,map_mul,map_mul,map_pow,map_pow]
    unfold t
    rw [mul_pow,pow_right_comm,tor,mul_assoc,mul_left_comm]
  rw [split] at hu
  have zero := vanishing hF hN hpq hz h₀ add hj hp hq corr y t hu
  refine ⟨coordinate ψ c y,?_⟩
  rw [rel_class,split,map_mul,map_pow,classes_exponent,mul_one ((cls q N) ((rel j) (word a y)))]
  rw [word,map_prod,map_prod]
  have each (k : H) : cls q N (rel j (a k ^ (y k).val)) =
      (column hF q e k / column hF q e (k+J)) ^ (y k).val := by
    rw [map_pow,map_pow]
    change cls q N (realFactor hF (e k) / act j (realFactor hF (e k))) ^ (y k).val = _
    rw [translate hF add hj,_root_.map_div]
    rfl
  simp_rw [each]
  exact miss.expand (column hF q e) (fun _ => classes_exponent _) y zero

theorem bound {M : Type*} [CommGroup M] {S : Set M} (f : I → M)
    (expand : ∀ a ∈ S, ∃ b : I → ZMod q, a = ∏ i, f i ^ (b i).val) :
    S.Finite ∧ S.ncard ≤ q ^ Fintype.card I := by
  classical
  let g := fun b : I → ZMod q => ∏ i, f i ^ (b i).val
  have sub : S ⊆ g '' Set.univ := by
    intro a ha
    obtain ⟨b,rfl⟩ := expand a ha
    exact ⟨b,Set.mem_univ _,rfl⟩
  have fin := (Set.finite_univ.image g)
  refine ⟨fin.subset sub, (Set.ncard_le_ncard sub fin).trans ?_⟩
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  simp only [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,le_refl]

#print axioms eigen
#print axioms kernel
#print axioms bound
end
end Proofs.Beal.VariableOrbitLocalKernel
