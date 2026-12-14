module

public import Proofs.Beal.VariableSplitSymbolParameters
public import Proofs.Beal.VariableSplitSymbolExtension
import Mathlib.Tactic

/-! # Compatible five-term tuples in algebraically closed fields -/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolTuple
open VariableSplitSymbolProduct VariableSplitSymbolCochain
open VariableSplitSymbolSwap VariableSplitSymbolDisk VariableSplitSymbolParameters
noncomputable section
set_option maxHeartbeats 900000

variable {q : ℕ} [NeZero q] {L : Type*} [Field L] [IsAlgClosed L]
    {Γ : Type*} [Group Γ] [MulSemiringAction Γ L] {ξ : L}

private theorem data (prim : IsPrimitiveRoot ξ q) (fix : ∀ g : Γ, g • ξ = ξ)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (pair : b^q = 1-a^q) (inv : ∀ g : Γ, g • (a^q) = a^q) :
    ∃ c : L, Data q Γ ξ a b c := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (G q ξ a / G q ξ 1) (NeZero.pos q)
  exact ⟨c,prim,fix,ha,hb,pair,inv,hc⟩

theorem tuple (prim : IsPrimitiveRoot ξ q) (fix : ∀ g : Γ, g • ξ = ξ)
    {X Y : L} (fx : ∀ g : Γ, g • X = X) (fy : ∀ g : Γ, g • Y = Y)
    (nX : X ≠ 0) (nY : Y ≠ 0) (nA : 1-X ≠ 0) (nB : 1-Y ≠ 0) (nT : X-Y ≠ 0) :
    ∃ d : Five q Γ ξ, d.x^q = X ∧ d.y^q = Y := by
  obtain ⟨x,px⟩ := IsAlgClosed.exists_pow_nat_eq X (NeZero.pos q)
  obtain ⟨y,py⟩ := IsAlgClosed.exists_pow_nat_eq Y (NeZero.pos q)
  obtain ⟨a,pa⟩ := IsAlgClosed.exists_pow_nat_eq (1-X) (NeZero.pos q)
  obtain ⟨b,pb⟩ := IsAlgClosed.exists_pow_nat_eq (1-Y) (NeZero.pos q)
  obtain ⟨t,pt⟩ := IsAlgClosed.exists_pow_nat_eq (X-Y) (NeZero.pos q)
  subst X Y
  have nz {u v : L} (h : u^q = v) (n : v ≠ 0) : u ≠ 0 :=
    fun e => n (by rw [←h,e,zero_pow (NeZero.ne q)])
  have nx := nz rfl nX
  have ny := nz rfl nY
  have na := nz pa nA
  have nb := nz pb nB
  have nt := nz pt nT
  have fa : ∀ g : Γ, g • (a^q) = a^q := fun g => by rw [pa,smul_sub,smul_one,fx]
  have fb : ∀ g : Γ, g • (b^q) = b^q := fun g => by rw [pb,smul_sub,smul_one,fy]
  have fd {u v : L} (fu : ∀ g : Γ, g • (u^q) = u^q)
      (fv : ∀ g : Γ, g • (v^q) = v^q) (g : Γ) : g • ((u/v)^q) = (u/v)^q := by
    rw [div_pow,div_eq_mul_inv,smul_mul',smul_inv'',fu,fv]
  have fm {u v : L} (fu : ∀ g : Γ, g • (u^q) = u^q)
      (fv : ∀ g : Γ, g • (v^q) = v^q) (g : Γ) : g • ((u*v)^q) = (u*v)^q := by
    rw [mul_pow,smul_mul',fu,fv]
  have hr : (t/x)^q = 1-(y/x)^q := by
    rw [div_pow,div_pow,pt,sub_div,div_self nX]
  have hz : (t/b)^q = 1-(a/b)^q := by
    have e : t^q = b^q-a^q := by rw [pt,pa,pb]; ring
    rw [div_pow,div_pow,e,sub_div,div_self (pow_ne_zero _ nb)]
  have hs : (t/(x*b))^q = 1-((y*a)/(x*b))^q := by
    have e : t^q = (x*b)^q-(y*a)^q := by rw [mul_pow,mul_pow,pt,pa,pb]; ring
    rw [div_pow,div_pow,e,sub_div,div_self (pow_ne_zero _ (mul_ne_zero nx nb))]
  obtain ⟨cx,dx⟩ := data prim fix nx na pa fx
  obtain ⟨cy,dy⟩ := data prim fix ny nb pb fy
  obtain ⟨cr,dr⟩ := data prim fix (div_ne_zero ny nx) (div_ne_zero nt nx) hr (fd fy fx)
  obtain ⟨cs,ds⟩ := data prim fix (div_ne_zero (mul_ne_zero ny na) (mul_ne_zero nx nb))
    (div_ne_zero nt (mul_ne_zero nx nb)) hs (fd (fm fy fa) (fm fx fb))
  obtain ⟨cz,dz⟩ := data prim fix (div_ne_zero na nb) (div_ne_zero nt nb) hz (fd fa fb)
  exact ⟨⟨x,y,a,b,t,cx,cy,cr,cs,cz,dx,dy,dr,ds,dz⟩,rfl,rfl⟩

variable {k : Type*} [Field k] {ζ : k}

theorem generic (Ω : Type*) [Field Ω] [Algebra (K k) Ω] [IsAlgClosure (K k) Ω]
    (prim : IsPrimitiveRoot ζ q) :
    ∃ d : Five q Gal(Ω/K k) (algebraMap (K k) Ω (ground k ζ)),
      d.x^q = algebraMap (K k) Ω (coord k 0) ∧
      d.y^q = algebraMap (K k) Ω (coord k 1) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (K k)
  let f := (algebraMap (K k) Ω).comp (algebraMap (MvPolynomial I k) (K k))
  have hf : Function.Injective f := (algebraMap (K k) Ω).injective.comp
    (IsFractionRing.injective (MvPolynomial I k) (K k))
  have nf (i : I) : f (MvPolynomial.X i) ≠ 0 :=
    (map_ne_zero_iff f hf).mpr (MvPolynomial.X_ne_zero i)
  have na (i : I) : 1-f (MvPolynomial.X i) ≠ 0 := by
    rw [←map_one f,sub_ne_zero]
    intro e
    have h := congrArg (MvPolynomial.eval (fun _ : I => (0:k))) (hf e)
    simp at h
  have nt : f (MvPolynomial.X 0) - f (MvPolynomial.X 1) ≠ 0 :=
    sub_ne_zero.mpr fun e => zero_ne_one (MvPolynomial.X_injective (hf e))
  exact tuple ((prim.map_of_injective (ground k).injective).map_of_injective
      (algebraMap (K k) Ω).injective)
    (fun g => g.commutes _) (fun g => g.commutes _) (fun g => g.commutes _)
    (nf _) (nf _) (na _) (na _) nt

#print axioms tuple
#print axioms generic
end
end Proofs.Beal.VariableSplitSymbolTuple
