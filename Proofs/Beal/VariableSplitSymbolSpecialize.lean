module

public import Proofs.Beal.VariableSplitSymbolDisk
public import Proofs.Beal.VariableSplitSymbolFiveChange
import Mathlib.Tactic

/-! # Lift five compatible symbols from a point to a formal disk

Each of the five basic roots and the five weighted products has a lift
with its prescribed value. For automorphisms respecting evaluation,
the identities defining the three digits specialize at the origin.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolSpecialize
open VariableSplitSymbolProduct VariableSplitSymbolCochain
open VariableSplitSymbolSwap VariableSplitSymbolDisk
open VariableSplitCocycle (alternating)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

variable {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
  {Γ Δ : Type*} [Group Γ] [Group Δ] [MulSemiringAction Γ L]
  [MulSemiringAction Δ (F L)] {ξ α β γ : L}

def Compatible (L : Type*) [Field L] [MulSemiringAction Γ L]
    [MulSemiringAction Δ (F L)] (t : Δ) (g : Γ) : Prop :=
  ∀ {a : F L} {x : L}, Reads a x → Reads (t • a) (g • x)

theorem specialize {a b c : F L} (d : Data q Γ ξ α β γ)
    (e : Data q Δ (const L ξ) a b c) (ha : Reads a α) (hb : Reads b β)
    (hc : Reads c γ) {t : Δ} {g : Γ} (hg : Compatible L t g) :
    C e t = C d g := by
  have h := Reads.const_read ξ
  have hm : e.m t = d.m g := by
    apply unique d.prim
    apply mul_right_cancel₀ d.a
    rw [←d.m_spec]
    exact (((h.pow (e.m t).val).mul ha).unique (by rw [←e.m_spec]; exact hg ha))
  have hn : e.n t = d.n g := by
    apply unique d.prim
    apply mul_right_cancel₀ d.b
    rw [←d.n_spec]
    exact (((h.pow (e.n t).val).mul hb).unique (by rw [←e.n_spec]; exact hg hb))
  have he : e.c t = d.c g := by
    apply unique d.prim
    apply mul_right_cancel₀ (normalized_ne d.prim d.pair d.b (d.m g).val)
    apply mul_right_cancel₀ d.gamma_ne
    rw [←d.c_action]
    apply (((h.pow (e.c t).val).mul (h.normalized_value ha hb d.b (d.m g).val)).mul hc).unique
    rw [←hm,←e.c_action]
    exact hg hc
  rw [C,C,alternating,alternating,he,hm,hn]

variable [CharZero L]

private theorem lift_data {a b : F L} (d : Data q Γ ξ α β γ)
    (fix : ∀ t : Δ, t • const L ξ = const L ξ)
    (ha : Reads a α) (hb : Reads b β)
    (pair : b^q = 1-a^q) (inv : ∀ t : Δ, t • (a^q) = a^q) :
    ∃ c : F L, Data q Δ (const L ξ) a b c ∧ Reads c γ := by
  have h := Reads.const_read ξ
  have e := (h.weighted ha q).div (h.weighted Reads.one q) (G_one_ne d.prim)
  rw [←d.root] at e
  obtain ⟨c,hc,r⟩ := e.root d.gamma_ne
  exact ⟨c,⟨d.prim.map_of_injective (const L).injective,fix,ha.nz d.a,hb.nz d.b,pair,inv,hc⟩,r⟩

omit [Fact q.Prime] [CharZero L] in
private theorem fixed_div {a b : F L} (ha : ∀ t : Δ, t • (a^q) = a^q)
    (hb : ∀ t : Δ, t • (b^q) = b^q) (t : Δ) : t • ((a/b)^q) = (a/b)^q := by
  let f := MulSemiringAction.toRingHom Δ (F L) t
  change f _ = _
  rw [div_pow,map_div₀,show f (a^q) = a^q from ha t,show f (b^q) = b^q from hb t]

/-- The two arguments may vary independently, with their five original
root choices prescribed at the origin. -/
theorem lift_five (d : Five q Γ ξ) {X Y : F L}
    (fix : ∀ t : Δ, t • const L ξ = const L ξ)
    (fx : ∀ t : Δ, t • X = X) (fy : ∀ t : Δ, t • Y = Y)
    (rx : Reads X (d.x^q)) (ry : Reads Y (d.y^q)) :
    ∃ e : Five q Δ (const L ξ), e.x^q = X ∧ e.y^q = Y ∧
      ∀ (t : Δ) (g : Γ), Compatible L t g → e.χ t = d.χ g := by
  have ra := Reads.one.sub rx
  have rb := Reads.one.sub ry
  have rt := rx.sub ry
  rw [←d.X.pair] at ra
  rw [←d.Y.pair] at rb
  rw [←VariableSplitSymbolFiveChange.fifth d] at rt
  have nt : d.t ≠ 0 := by
    intro h
    exact d.R.b (by rw [h,zero_div])
  obtain ⟨x,px,hx⟩ := rx.root d.X.a
  obtain ⟨y,py,hy⟩ := ry.root d.Y.a
  obtain ⟨a,pa,ha⟩ := ra.root d.X.b
  obtain ⟨b,pb,hb⟩ := rb.root d.Y.b
  obtain ⟨u,pu,hu⟩ := rt.root nt
  subst X Y
  have fa : ∀ t : Δ, t • (a^q) = a^q := fun t => by rw [pa,smul_sub,smul_one,fx]
  have fb : ∀ t : Δ, t • (b^q) = b^q := fun t => by rw [pb,smul_sub,smul_one,fy]
  have nx := pow_ne_zero q (hx.nz d.X.a)
  have nb := pow_ne_zero q (hb.nz d.Y.b)
  have hR : (u/x)^q = 1-(y/x)^q := by
    rw [div_pow,div_pow,pu,sub_div,div_self nx]
  have hZ : (u/b)^q = 1-(a/b)^q := by
    have e : u^q = b^q-a^q := by rw [pu,pa,pb]; ring
    rw [div_pow,div_pow,e,sub_div,div_self nb]
  have hS : (u/(x*b))^q = 1-((y*a)/(x*b))^q := by
    have e : u^q = (x*b)^q-(y*a)^q := by rw [mul_pow,mul_pow,pu,pa,pb]; ring
    rw [div_pow,div_pow,e,sub_div,div_self (by rw [mul_pow]; exact mul_ne_zero nx nb)]
  have fS : ∀ t : Δ, t • (((y*a)/(x*b))^q) = ((y*a)/(x*b))^q := by
    apply fixed_div
    · intro t
      rw [mul_pow,smul_mul',fy,fa]
    · intro t
      rw [mul_pow,smul_mul',fx,fb]
  have r₁ := hy.div hx d.X.a
  have r₂ := hu.div hx d.X.a
  have s₁ := (hy.mul ha).div (hx.mul hb) (mul_ne_zero d.X.a d.Y.b)
  have s₂ := hu.div (hx.mul hb) (mul_ne_zero d.X.a d.Y.b)
  have z₁ := ha.div hb d.Y.b
  have z₂ := hu.div hb d.Y.b
  obtain ⟨cx,dx,hcx⟩ := lift_data d.X fix hx ha pa fx
  obtain ⟨cy,dy,hcy⟩ := lift_data d.Y fix hy hb pb fy
  obtain ⟨cr,dr,hcr⟩ := lift_data d.R fix r₁ r₂ hR (fixed_div fy fx)
  obtain ⟨cs,ds,hcs⟩ := lift_data d.S fix s₁ s₂ hS fS
  obtain ⟨cz,dz,hcz⟩ := lift_data d.Z fix z₁ z₂ hZ (fixed_div fa fb)
  refine ⟨⟨x,y,a,b,u,cx,cy,cr,cs,cz,dx,dy,dr,ds,dz⟩,rfl,rfl,?_⟩
  intro t g hg
  change C dx t - C dy t + C dr t - C ds t + C dz t = _
  rw [Five.χ,specialize d.X dx hx ha hcx hg,specialize d.Y dy hy hb hcy hg,
    specialize d.R dr r₁ r₂ hcr hg,specialize d.S ds s₁ s₂ hcs hg,
    specialize d.Z dz z₁ z₂ hcz hg]

#print axioms specialize
#print axioms lift_five
end
end Proofs.Beal.VariableSplitSymbolSpecialize
