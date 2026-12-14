module

public import Proofs.Beal.VariableSplitFiltrationCancel
public import Proofs.Beal.VariableSplitSymbolCorrected
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic

/-! # Applying the deep cutoff to the actual corrected symbol

The remaining hypotheses specify the local field, reduction of the
chosen characters and the two deep jet formulas. The Kummer comparison
and signed cancellation on those inputs are proved below.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitFiltrationClosed
open Polynomial VariableSplitSymbolProduct VariableSplitSymbolCochain
  VariableSplitSymbolTorsionLift VariableSplitSymbolCorrected
  VariableSplitFiltrationInertia VariableSplitFiltrationCoordinates
  VariableSplitFiltrationTop VariableSplitFiltrationLog VariableSplitFiltrationCancel
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable {p l : ℕ} [Fact p.Prime] {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {P : Place K p} {u : VariableSplitSymbolCorrected.Inputs p K Ω}
  {v : AddValuation Ω (WithTop ℚ)} {x : K} {α β γ : Ω}

/-- Local-field data and the first logarithmic digit of the test. -/
structure Local (P : Place K p) (u : VariableSplitSymbolCorrected.Inputs p K Ω)
    (v : AddValuation Ω (WithTop ℚ)) (l : ℕ) where
  large : 3<p
  lp : 0<l
  lt : l<p-1
  res : Residue p (v.comap (algebraMap K Ω))
  compat : ∀ x, v (algebraMap K Ω x)=WithTop.map (fun n : ℤ => (n:ℚ)) (P.v x)
  iso : ∀ g : Gal(Ω/K), Isometric v g
  ram : P.π^(p-1)= -(p:K)
  root : v (u.ξ-1)=1
  delta : 2≤v (u.ξ-1-algebraMap K Ω P.π)
  principal : ∀ (b : K) (T : (ZMod p)[X]), v (algebraMap K Ω b)=0 →
    res.r b=image p T → T.coeff 0=1 → red (u.L b)=(logarithm T).coeff l
  torsion : ∀ (b : K), Close v (algebraMap K Ω b) → u.R b=0

/-- For A=π^(p+i)a, reduce the leading unit a to c·U, with U(0)=1.
The last two equations are respectively the complementary logarithmic
digit and the base primitive after subtracting the non-torsion wedge. -/
def Jets (b : Local P u v l) : Prop :=
  ∀ (i : ℕ), 0 < i → ∀ a : K, UnitAt P a →
    let x := P.π^(p+i)*a
    ∃ (c : ZMod p) (U : (ZMod p)[X]) (j : ZMod p),
      let Y := C c*X^i*U
      U.coeff 0=1 ∧ b.res.r (x/P.π^p)=image p Y ∧ u.R x=(logarithm U).coeff 1 ∧
      u.L (1-x)=up (Y.coeff (l-1)) ∧ u.D x=up j ∧ 2*j=twice_base (logarithm U) Y i l

namespace Local

theorem uniform (b : Local P u v l) : v (algebraMap K Ω P.π)=1 := by
  rw [b.compat,P.uniform]
  change WithTop.map (fun n : ℤ => (n:ℚ)) ((1:ℤ):WithTop ℤ)=1
  simp

theorem depth (b : Local P u v l) (i : ℕ) (a : K) (ha : UnitAt P a) :
    v (algebraMap K Ω (P.π^i*a))=(i:WithTop ℚ) := by
  rw [map_mul,map_pow,v.map_mul,VariableSplitFiltrationEstimate.uniform_pow b.uniform,b.compat,
    show P.v a=0 from ha]
  change _+WithTop.map (fun n : ℤ => (n:ℚ)) ((0:ℤ):WithTop ℤ)=_
  simp

theorem test [IsAlgClosed Ω] (b : Local P u v l) :
    Test b.res (algebraMap K Ω) u.ξ u.g l := by
  intro x T hx hr hT
  obtain ⟨D₀,e⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω x) (NeZero.pos p)
  have z : x≠0 := fun h => unit_ne (show v (algebraMap K Ω x)=0 from hx)
    (by rw [h,map_zero])
  exact ⟨D₀,e,by rw [←b.principal x T hx hr hT];exact u.act z e⟩

theorem fixed (b : Local P u v l) (d : Data p Gal(Ω/K) u.ξ α β γ) (hb : Close v β)
    (g : Gal(Ω/K)) : g β=β := by
  have q : Close v (g • β) := by
    rw [Close,show g • β-1=g • (β-1) by rw [smul_sub,smul_one],b.iso g]
    exact hb
  have t := q.div hb
  rw [d.n_spec,mul_div_cancel_right₀ _ d.b] at t
  have eq : d.n g=0 := separate d.prim b.root (by
    rw [ZMod.val_zero,pow_zero,div_one];exact t)
  change g • β=β
  rw [d.n_spec,eq,ZMod.val_zero,pow_zero,one_mul]

theorem lifted [IsGalois K Ω] (b : Local P u v l)
    (d : Data p Gal(Ω/K) u.ξ α β γ) (hb : Close v β) : u.r β=0 := by
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed β).mpr (b.fixed d hb)
  have h : y≠0 := fun q => d.b (by rw [←hy,q,map_zero])
  have t := b.torsion y (by rw [hy];exact hb)
  rw [←hy,u.lift.base h,t,up_zero]

end Local

variable [IsAlgClosed Ω] [IsGalois K Ω]

omit [IsGalois K Ω] in
theorem choose (b : Local P u v l) (nx : x≠0) (ny : 1-x≠0)
    (depth : (p:WithTop ℚ)+1 ≤ v (algebraMap K Ω x)) :
    ∃ (α β γ : Ω), Data p Gal(Ω/K) u.ξ α β γ ∧
      α^p=algebraMap K Ω x ∧ Close v β := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω x) (NeZero.pos p)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (1-a^p) (NeZero.pos p)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (G p u.ξ a/G p u.ξ 1) (NeZero.pos p)
  have na : a≠0 := fun e => nx ((algebraMap K Ω).map_eq_zero_iff.mp
    (by change algebraMap K Ω x=0;rw [←ha,e,zero_pow (NeZero.ne p)]))
  have nz : z≠0 := fun e => ny ((algebraMap K Ω).map_eq_zero_iff.mp
    (by change algebraMap K Ω (1-x)=0;rw [map_sub,map_one,←ha,←hz,e,zero_pow (NeZero.ne p)]))
  have d : Data p Gal(Ω/K) u.ξ a z c :=
    ⟨u.prim.map_of_injective (algebraMap K Ω).injective,fun g => g.commutes _,na,nz,hz,
      fun g => by rw [ha];exact g.commutes x,hc⟩
  obtain ⟨s,hs,_⟩ := VariableSplitFiltrationComplement.near d b.root (by rwa [ha])
  exact ⟨a,u.ξ^s.val*z,c,⟨d.prim,d.fix,na,mul_ne_zero (pow_ne_zero _
    (d.prim.ne_zero (NeZero.ne p))) nz,by rw [twist d.prim,d.pair],d.invariant,hc⟩,ha,hs⟩

variable [Infinite Ω]

theorem vanish (b : Local P u v l) (jets : Jets b) {f : K → ZMod p}
    (model : u.Models f) (i : ℕ) (hi : 0 < i) (a : K) (ha : UnitAt P a) :
    f (P.π^(p+i)*a)=0 := by
  let x := P.π^(p+i)*a
  have nx : x≠0 := mul_ne_zero (pow_ne_zero _ P.uniform_ne) ha.ne
  have ny : 1-x≠0 := (((P.power (p+i)).byInt ha.int).shift (by omega)).ne
  have depth : (p:WithTop ℚ)+1 ≤ v (algebraMap K Ω x) := by
    rw [b.depth _ _ ha]
    norm_cast
    omega
  obtain ⟨α,β,γ,d,hα,hβ⟩ := choose b nx ny depth
  obtain ⟨c,U,j,hu,r,t,lB,jD,base⟩ := jets i hi a ha
  let Y : (ZMod p)[X] := C c*X^i*U
  have y : Y.coeff 0=0 := by
    rw [show Y=C c*X^i*U from rfl,mul_coeff_zero,coeff_C_mul_X_pow,ite_eq_right (by omega),zero_mul]
  have ram : (algebraMap K Ω P.π)^(p-1)= -(p:Ω) := by
    rw [←map_pow,b.ram,map_neg,map_natCast]
  have h : (p:WithTop ℚ)+1≤v (α^p) := by rwa [hα]
  have pfix : u.g • algebraMap K Ω P.π=algebraMap K Ω P.π := u.g.commutes _
  have m : algebraMap K Ω (x/P.π^p)=α^p/(algebraMap K Ω P.π)^p := by
    rw [map_div₀,map_pow,hα]
  have lp : l<p := by have := b.lt;omega
  obtain ⟨c0,n0⟩ := evaluate d b.large b.uniform ram b.root b.delta h hβ pfix (b.iso u.g)
    (fun _ => rfl) m r y b.test lp
  have z := base_cancel (by have := b.large;omega : 2 < p) hu
    (show Y=C c*X^i*U from rfl) hi b.lp lp base
  have r0 := b.lifted d hβ
  have goal : up (f x)=up 0 := by
    rw [model.2.2 d hα,VariableSplitSymbolCorrected.Inputs.value,
      VariableSplitSymbolSwap.C,VariableSplitCocycle.alternating,c0,n0,mul_zero,zero_div,add_zero,
      VariableSplitSymbolCorrected.Inputs.det,r0,mul_zero,jD,lB,up_mul,
      u.lift.reduce nx hα,t,zero_sub,sub_neg_eq_add,←up_add,←up_add]
    rw [mul_comm (Y.coeff (l-1)),z]
  exact up_injective goal

theorem cutoff (b : Local P u v l) (jets : Jets b) {f : K → ZMod p} (model : u.Models f) :
    Cut P f p := by
  intro x h
  by_cases z : x=0
  · rw [z,model.1]
  have fin := P.v.ne_top_iff.mpr z
  let j := (P.v x).untop fin
  have e : (j:WithTop ℤ)=P.v x := WithTop.coe_untop _ _
  unfold Near at h
  rw [←e] at h
  norm_cast at h
  let i := j.toNat-p
  have hi : 0 < i := by unfold i;omega
  have t : P.v x=((p+i:ℕ):WithTop ℤ) := by rw [←e];norm_cast;unfold i;omega
  have a : UnitAt P (x/P.π^(p+i)) := by
    rw [UnitAt,div_eq_mul_inv,P.v.map_mul,P.v.map_inv,t]
    rw [show P.v (P.π^(p+i))=((p+i:ℕ):WithTop ℤ) by simp [P.v.map_pow,P.uniform]]
    let m : ℤ := (p+i:ℕ)
    rw [←WithTop.coe_natCast]
    change (m:WithTop ℤ)+((-m:ℤ):WithTop ℤ)=0
    rw [←WithTop.coe_add,add_neg_cancel,WithTop.coe_zero]
  simpa only [mul_div_cancel₀ _ (pow_ne_zero _ P.uniform_ne)] using vanish b jets model i hi _ a

#print axioms Local.lifted
#print axioms vanish
#print axioms cutoff
end
end Proofs.Beal.VariableSplitFiltrationClosed
