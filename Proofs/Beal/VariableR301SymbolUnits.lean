module

public import Proofs.Beal.VariableSplitSymbolSupport
public import Proofs.Beal.VariableOrbitSymbolAway
public import Proofs.Beal.VariableOrbitSymbolTower
import Mathlib.Tactic

/-! # Support for the seventh-root Steinberg symbols

A signed product of seventh and forty-third roots has order dividing
602. For arguments A = (1-X)/(1-XY) built from these products, the
two Steinberg factors are local units away from 2, 7 and 43. Thus every
weighted sum of their alternating cochains restricts to zero on inertia
there. Its Kummer representative has orders divisible by 43 there.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301SymbolUnits
open NumberField IsDedekindDomain VariableSplitSymbolCochain VariableSplitSymbolSupport
open VariableOrbitSymbolKummer VariableOrbitSymbolTower VariableSplitCocycle
noncomputable section
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
set_option maxHeartbeats 850000

variable {M : Type*} [Field M]

def Argument (A : M) : Prop :=
  ∃ X Y : M, X^602 = 1 ∧ Y^602 = 1 ∧ A = (1-X)/(1-X*Y)

theorem signed {z ξ : M} (hz : z^7 = 1) (hξ : ξ^43 = 1) (s i a : ℕ) :
    ((-1)^s*z^i*ξ^a)^602 = 1 := by
  have hu : (-1:M)^602 = 1 := by rw [show 602 = 2*301 by rfl,pow_mul]; simp
  have hv : z^602 = 1 := by rw [show 602 = 7*86 by rfl,pow_mul,hz,one_pow]
  have hw : ξ^602 = 1 := by rw [show 602 = 43*14 by rfl,pow_mul,hξ,one_pow]
  rw [mul_pow,mul_pow,pow_right_comm (-1:M),pow_right_comm z,pow_right_comm ξ,
    hu,hv,hw,one_pow,one_pow,one_pow,mul_one,mul_one]

theorem argument {z ξ : M} (hz : z^7 = 1) (hξ : ξ^43 = 1) (s i a t j b : ℕ) :
    Argument ((1-(-1)^s*z^i*ξ^a)/(1-((-1)^s*z^i*ξ^a)*((-1)^t*z^j*ξ^b))) :=
  ⟨_,_,signed hz hξ s i a,signed hz hξ t j b,rfl⟩

variable [NumberField M] (v : HeightOneSpectrum (𝓞 M))

omit [NumberField M] in
theorem away (h2 : (2:𝓞 M) ∉ v.asIdeal) (h7 : (7:𝓞 M) ∉ v.asIdeal)
    (h43 : (43:𝓞 M) ∉ v.asIdeal) : (602:𝓞 M) ∉ v.asIdeal := by
  rw [show (602:𝓞 M) = 2*7*43 by norm_num]
  intro h
  exact (v.isPrime.mem_or_mem h).elim
    (fun h' => (v.isPrime.mem_or_mem h').elim h2 h7) h43

theorem units {A : M} (arg : Argument A) (ha : A ≠ 0) (hb : 1-A ≠ 0)
    (hp : (602:𝓞 M) ∉ v.asIdeal) :
    v.valuation M A = 1 ∧ v.valuation M (1-A) = 1 := by
  obtain ⟨X,Y,hx,hy,rfl⟩ := arg
  have nx : X ≠ 1 := by intro e; simp [e] at ha
  have nxy : X*Y ≠ 1 := by intro e; simp [e] at ha
  have ny : Y ≠ 1 := by
    intro e
    apply hb
    rw [e,mul_one,div_self (sub_ne_zero.mpr (Ne.symm nx)),sub_self]
  have eq : 1-(1-X)/(1-X*Y) = X*(1-Y)/(1-X*Y) := by
    have nz := sub_ne_zero.mpr (Ne.symm nxy)
    rw [eq_div_iff nz,sub_mul,div_mul_cancel₀ _ nz]
    ring
  have hn : 602 ≠ (0:ℕ) := by decide
  have hu := unit_diff v hn hp hx nx
  have hv := unit_diff v hn hp hy ny
  have hw := unit_diff v hn hp (by rw [mul_pow,hx,hy,mul_one] : (X*Y)^602 = 1) nxy
  have hX := unit_pow v hn (by rw [hx,map_one] : v.valuation M (X^602) = 1)
  simp only [eq,map_div₀,map_mul,hu,hv,hw,hX,mul_one,div_one,and_self]

variable {E : Type*} [Field E] [Algebra E M] {ξ α β γ : M}

theorem zero (d : Data 43 Gal(M/E) ξ α β γ) (arg : Argument (α^43))
    (h2 : (2:𝓞 M) ∉ v.asIdeal) (h7 : (7:𝓞 M) ∉ v.asIdeal) (h43 : (43:𝓞 M) ∉ v.asIdeal)
    {g : Gal(M/E)} (hg : g ∈ v.asIdeal.inertia Gal(M/E)) :
    alternating d.c d.m d.n g = 0 := by
  have hb : 1-α^43 ≠ 0 := d.pair ▸ pow_ne_zero _ d.b
  obtain ⟨ha,hb'⟩ := units v arg (pow_ne_zero _ d.a) hb (away v h2 h7 h43)
  rw [←d.pair] at hb'
  obtain ⟨hm,hn,hc⟩ := VariableSplitSymbolSupport.zero v d h43 ha hb' hg
  simp [alternating,hm,hn,hc]

variable {L : Type*} [Field L] [NumberField L] [Algebra E L] [Algebra L M]
    [IsScalarTower E L M] [IsGalois L M]

omit [NumberField L] [IsGalois L M] in
theorem supported {I : Type*} [Fintype I] {α β γ : I → M}
    (D : ∀ i, Data 43 Gal(M/E) ξ (α i) (β i) (γ i)) (a : I → ZMod 43)
    (arg : ∀ i, Argument (α i ^ 43))
    (r : HeightOneSpectrum (𝓞 M)) (h2 : (2:𝓞 M) ∉ r.asIdeal)
    (h7 : (7:𝓞 M) ∉ r.asIdeal) (h43 : (43:𝓞 M) ∉ r.asIdeal)
    (g : Gal(M/L)) (hg : g ∈ r.asIdeal.inertia Gal(M/L)) :
    -VariableOrbitSymbolRestriction.sum D a (lower E L M g) = 0 := by
  have hg' : lower E L M g ∈ r.asIdeal.inertia Gal(M/E) :=
    Ideal.mem_inertia.mpr (fun x => Ideal.mem_inertia.mp hg x)
  rw [neg_eq_zero,VariableOrbitSymbolRestriction.sum]
  exact Finset.sum_eq_zero fun i _ => by rw [zero r (D i) (arg i) h2 h7 h43 hg',mul_zero]

theorem weighted {I : Type*} [Fintype I] {α β γ : I → M}
    (D : ∀ i, Data 43 Gal(M/E) ξ (α i) (β i) (γ i)) (a : I → ZMod 43)
    (arg : ∀ i, Argument (α i ^ 43))
    {w : Lˣ} (h : Represents ξ (fun g => -VariableOrbitSymbolRestriction.sum D a
      (lower E L M g)) w)
    (u : HeightOneSpectrum (𝓞 L)) (h2 : (2:𝓞 L) ∉ u.asIdeal) (h7 : (7:𝓞 L) ∉ u.asIdeal)
    (h43 : (43:𝓞 L) ∉ u.asIdeal) : (43:ℤ) ∣ WithZero.log (u.valuation L (w:L)) := by
  let : u.asIdeal.IsPrime := u.isPrime
  obtain ⟨⟨P,hP,hOver⟩⟩ := u.asIdeal.nonempty_primesOver (S:=𝓞 M)
  let r : HeightOneSpectrum (𝓞 M) := ⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot P⟩
  have : r.asIdeal.LiesOver u.asIdeal := hOver
  rw [Ideal.mem_of_liesOver r.asIdeal u.asIdeal,map_ofNat] at h2 h7 h43
  exact VariableOrbitSymbolAway.downstairs h u r.asIdeal (supported D a arg r h2 h7 h43)

#print axioms argument
#print axioms zero
#print axioms supported
#print axioms Proofs.Beal.VariableR301SymbolUnits.weighted

end
end Proofs.Beal.VariableR301SymbolUnits
