module

public import Proofs.Beal.VariableNumerators
public import Proofs.Beal.VariableDescent
public import Proofs.Beal.VariableLocalObstruction
import Mathlib.Tactic

/-! # Comparing the global and local curve data

The two tower diagrams, the residue test and the three choices of
scale are specified independently of the integer equation.
-/

@[expose] public section
namespace Proofs.Beal.VariableDescent
open VariableCover VariableLocalization VariableDetection VariableExceptional
open NumberField
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {p q : ℕ} [Fact p.Prime]
variable {k E l T : Type*} [Field k] [Field E] [NumberField E] [IsCMField E]
    [Algebra k E]
    [Field l] [Field T] [Algebra l T]
open VariableCusp VariableRealFactor VariableSubstitution
variable
    {B : Type*} [Field B] [NumberField B] [IsCMField B]
    {R W K L M : Type*} [CommRing R] [CommRing W] [Field K] [Field L] [Field M]
    [Algebra W M] [Algebra M T]
    {π : R →+* K} {ρ : W →+* L} {z : B} {hz : IsPrimitiveRoot z p}
    {C : Setup p q k E l T}

structure Place (hz : IsPrimitiveRoot z p) (C : Setup p q k E l T)
    (R W M : Type*) [CommRing R] [CommRing W] [Field M] [Algebra W M] [Algebra M T] where
  embed : B →+* E
  real : F B →+* k
  comm : ∀ a, algebraMap k E (real a) = embed (algebraMap (F B) B a)
  conj : C.j (embed z) = (embed z)⁻¹
  ι : R →+* l
  inject : Function.Injective ι
  localReal : O B →+* R
  integral : ∀ y : O B, C.i (real (y:F B)) = ι (localReal y)
  cop : (Module.finrank M T).Coprime q
  fix : ∀ a, C.H (through W M T a) = through W M T a

namespace Place
variable (A : Place hz C R W M) (br : Branch)

def scalar : E := algebraMap k E (A.real (br.scale p q (D hz)))
def beta : E := A.scalar br * ((1+A.embed z)/(1-A.embed z))
abbrev curve : k := A.real (constant (D hz) (br.scale p q (D hz)))

omit [Fact p.Prime] [NumberField B] [IsCMField B] in
theorem root : IsPrimitiveRoot (A.embed z) p := hz.map_of_injective A.embed.injective

theorem scale : Scale p q (A.embed z) (A.scalar br) := by
  have e : algebraMap k E (A.real (D hz))=2-(A.embed z+(A.embed z)⁻¹) := by
    rw [A.comm,map_D,map_sub,map_add,map_ofNat,map_inv₀]
  cases br with
  | axis =>
    refine .inl ⟨(q-1)/2+1,?_⟩
    simp only [scalar,Branch.scale,map_div₀,map_pow,map_ofNat,e]
  | unramified =>
    refine .inr (.inl ⟨VariableRealUnit.scale p q,?_⟩)
    simp only [scalar,Branch.scale,map_div₀,map_pow,map_ofNat,map_natCast]
  | ramified =>
    refine .inr (.inr ⟨q-1,?_⟩)
    simp only [scalar,Branch.scale,map_mul,map_pow,map_ofNat,map_natCast]

theorem beta_square : (A.beta br)^2 = algebraMap k E (A.curve br) := by
  rw [beta,scalar,A.comm,curve,A.comm,map_constant]
  simp only [map_pow,map_mul,map_div₀,map_add,map_sub,map_one]

omit [IsCMField B] in
theorem beta_neg : C.j (A.beta br) = -A.beta br := by
  have h : A.embed z ≠ 0 := A.root.ne_zero (Fact.out : p.Prime).ne_zero
  have n := A.root.ne_one (Fact.out : p.Prime).one_lt
  have e : (1+(A.embed z)⁻¹)/(1-(A.embed z)⁻¹) =
      -((1+A.embed z)/(1-A.embed z)) := by
    have hi : 1-(A.embed z)⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa using n)
    field_simp [hi,sub_ne_zero.mpr n.symm]
    ring
  rw [beta,map_mul,scalar,C.fixed,map_div₀,map_add,map_sub,map_one,A.conj,e,mul_neg]

/-- An integral branch at the selected place. The nonvanishing test is
kept separate so it need only hold at one of several places. -/
structure Model (A : Place hz C R W M) (br : Branch) (π : R →+* K) (ρ : W →+* L) where
  x : R
  d : R
  disk : Disk q π ρ x d
  square : ∀ b, algebraMap l T (A.ι b) = through W M T (disk.lift b)
  sign : C.f (A.beta br) = through W M T disk.β
  nonsquare : ∀ y : l, y^2 ≠ A.ι d

variable {A br}
namespace Model
variable (V : Model A br π ρ)
def Test : Prop :=
  V.disk.Test (br.target (q/2) (π (A.localReal (delta hz))) (π V.x))

theorem curve_map : C.i (A.curve br) = A.ι V.d := by
  apply (algebraMap l T).injective
  have h := DFunLike.congr_fun C.square (A.curve br)
  rw [RingHom.comp_apply,RingHom.comp_apply,←A.beta_square,map_pow,V.sign] at h
  exact h.symm.trans (V.disk.beta_square V.square)

include V in
theorem global_nonsquare (y : k) : y^2 ≠ A.curve br := by
  intro e
  exact V.nonsquare (C.i y) (by rw [←map_pow,e,V.curve_map])

omit [IsCMField B] in
theorem local_ne : A.ι V.d ≠ 0 := by
  intro e
  exact V.nonsquare 0 (by rw [e]; simp)

include V in
theorem global_ne : A.curve br ≠ 0 := by
  intro e
  exact V.global_nonsquare 0 (by rw [e]; simp)

end Model
end Place

/-- A specialized point of the disk is the base change of a class. -/
theorem point_in_range {q : ℕ} [NeZero q] {B k l R : Type*} [Field B] [Field k] [Field l]
    [CommRing R] {e : B} (real : B →+* k) (i : k →+* l) {ι : R →+* l}
    {x d t : R} {S : R → R} (hι : Function.Injective ι)
    (hi : i (real e)=ι d)
    [IsDedekindDomain (Cover q (real e))] [IsDedekindDomain (Cover q (ι d))]
    (hs : ∀ y, (S y)^2=(radicand q x d).eval y)
    {P : Option (B × B)} (onP : OnCurve q e P)
    (rep : Represents q ι (i.comp real) x S t P) :
    pointClass hι hs t ∈ Set.range (classMap q i hi) := by
  cases P with
  | none =>
    change t=0 at rep
    exact ⟨1,by rw [map_one,rep,pointClass_zero]⟩
  | some P =>
    obtain ⟨a,b⟩ := P
    change a^q=b^2-e at onP
    obtain ⟨ht,ha,hb⟩ := rep
    have eq : (real a)^q = (real b)^2-real e := by rw [←map_pow,onP,map_sub,map_pow]
    refine ⟨pointIdealClass (real a) (real b) eq,?_⟩
    rw [pointClass_of_ne hι hs ht]
    exact point_class_map q i hi _ _ eq _ _ (point_curve hι hs ht) ha hb

#print axioms Place.Model.curve_map
#print axioms point_in_range
end
end Proofs.Beal.VariableDescent
