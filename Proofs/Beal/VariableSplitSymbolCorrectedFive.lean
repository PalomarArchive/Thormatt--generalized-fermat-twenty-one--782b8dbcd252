module

public import Proofs.Beal.VariableSplitSymbolCorrected
public import Proofs.Beal.VariableSplitSymbolUniversal
public import Proofs.Beal.VariableSplitFiltration
import Mathlib.Tactic

/-! # The corrected local function satisfies the raw five-term relation

One compatible tuple deals with all five terms. The cochains sum to
zero by universal vanishing. The lifted determinant cancels over
Z/q² before division. The analytic input is confined to the first
digit and the raw five-term relation for the base function D.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolCorrectedFive
open VariableSplitSymbolCochain VariableSplitSymbolSwap
open VariableSplitSymbolTorsionLift VariableSplitSymbolCorrected
open VariableSplitFiltrationStep VariableSplitFiltration
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {q : ℕ} [Fact q.Prime] {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  (u : Inputs q K Ω) {x y : K}

theorem det_five (hx : x ≠ 0) (hc : 1-x ≠ 0) (hy : y ≠ 0)
    (hd : 1-y ≠ 0) (ne : x ≠ y)
    (d : Five q Gal(Ω/K) u.ξ)
    (dx : d.x^q = algebraMap K Ω x) (dy : d.y^q = algebraMap K Ω y) :
    u.det x d.x d.a - u.det y d.y d.b +
    u.det (y/x) (d.y/d.x) (d.t/d.x) -
    u.det (y*(1-x)/(x*(1-y))) (d.y*d.a/(d.x*d.b)) (d.t/(d.x*d.b)) +
    u.det ((1-x)/(1-y)) (d.a/d.b) (d.t/d.b) = 0 := by
  have X : Rad q K d.x := ⟨_,hx,dx⟩
  have Y : Rad q K d.y := ⟨_,hy,dy⟩
  have A : Rad q K d.a := ⟨_,hc,(u.roots d.X dx).2.2⟩
  have B : Rad q K d.b := ⟨_,hd,(u.roots d.Y dy).2.2⟩
  have nt := sub_ne_zero.mpr ne
  have T : Rad q K d.t :=
    ⟨_,nt,by rw [VariableSplitSymbolFiveChange.fifth,dx,dy,map_sub]⟩
  have l : Character u.L := u.linear
  have m := mul_ne_zero hx hd
  unfold Inputs.det
  rw [show 1-y/x = (x-y)/x by field_simp,
    show 1-y*(1-x)/(x*(1-y)) = (x-y)/(x*(1-y)) by field_simp; ring,
    show 1-(1-x)/(1-y) = (x-y)/(1-y) by field_simp; ring,
    u.lift.div Y X,u.lift.div T X,u.lift.div (Y.mul A) (X.mul B),
    u.lift.div T (X.mul B),u.lift.div A B,u.lift.div T B,u.lift.mul Y A,u.lift.mul X B,
    Character.div l hy hx,Character.div l nt hx,Character.div l (mul_ne_zero hy hc) m,
    Character.div l nt m,Character.div l hc hd,Character.div l nt hd,l hy hc,l hx hd]
  ring

/-- Raw relation at the doubled precision. -/
def Raw (D : K → ZMod (q^2)) : Prop :=
  ∀ {x y : K}, x ≠ 0 → 1-x ≠ 0 → y ≠ 0 → 1-y ≠ 0 → x ≠ y →
    D x - D y + D (y/x) - D (y*(1-x)/(x*(1-y))) + D ((1-x)/(1-y)) = 0

variable [NeZero (2 : ZMod q)] [CharZero Ω] [IsAlgClosed Ω]

theorem relation (odd : Odd q) (hD : Raw u.D) {f : K → ZMod q}
    (model : u.Models f) : Relation f := by
  intro x y hx hc hy hd ne
  let i := algebraMap K Ω
  have nz {x : K} (nx : x ≠ 0) : i x ≠ 0 := (map_ne_zero_iff i i.injective).mpr nx
  obtain ⟨d,dx,dy⟩ := VariableSplitSymbolTuple.tuple
    (u.prim.map_of_injective i.injective) (Γ:=Gal(Ω/K))
    (fun g => g.commutes _) (fun g => g.commutes _) (fun g => g.commutes _)
    (nz hx) (nz hy) (by rw [←map_one i,←map_sub]; exact nz hc)
    (by rw [←map_one i,←map_sub]; exact nz hd)
    (by rw [←map_sub]; exact nz (sub_ne_zero.mpr ne))
  have da : d.a^q = i (1-x) := (u.roots d.X dx).2.2
  have db : d.b^q = i (1-y) := (u.roots d.Y dy).2.2
  have dr : (d.y/d.x)^q = i (y/x) := by rw [div_pow,dx,dy,map_div₀]
  have ds : ((d.y*d.a)/(d.x*d.b))^q = i (y*(1-x)/(x*(1-y))) := by
    rw [div_pow,mul_pow,mul_pow,dx,dy,da,db,map_div₀,map_mul,map_mul]
  have dz : (d.a/d.b)^q = i ((1-x)/(1-y)) := by rw [div_pow,da,db,map_div₀]
  have van := congrArg up (VariableSplitSymbolUniversal.vanish odd d u.g)
  rw [Five.χ,up_add,up_sub,up_add,up_sub,up_zero] at van
  apply up_injective
  rw [up_add,up_sub,up_add,up_sub,up_zero,model.2.2 d.X dx,model.2.2 d.Y dy,
    model.2.2 d.R dr,model.2.2 d.S ds,model.2.2 d.Z dz]
  unfold Inputs.value
  linear_combination van + hD hx hc hy hd ne - det_five u hx hc hy hd ne d dx dy

theorem corrected (odd : Odd q) (hD : Raw u.D) :
    ∃ f : K → ZMod q, u.Models f ∧ Relation f := by
  obtain ⟨f,hf⟩ := u.model
  exact ⟨f,hf,relation u odd hD hf⟩

#print axioms det_five
#print axioms relation
#print axioms corrected
end
end Proofs.Beal.VariableSplitSymbolCorrectedFive
