module

public import Proofs.Beal.VariableR301Cyclic
public import Proofs.Beal.VariableR301Eigen
public import Proofs.Beal.VariableOrbitInvisible
import Mathlib.Tactic

/-! # Constancy under every reduction of the two centered units

Every seventh root is fixed by the 43rd-power map, so reduces to a scalar.
The complete character action transports the certified identity at 4 to
all six scalar roots, up to a 43rd power. Such powers are themselves
constant in the truncated ring.
-/

@[expose] public section
namespace Proofs.Beal.VariableR301Flat
open Polynomial VariableR301Centered VariableOrbitUnits VariableOrbitLocalKernel
open VariableOrbitLocalMap (Flat B)
open VariableOrbitInvisible (constants)
open scoped VariableR301Local
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

private abbrev f := algebraMap (ZMod 43) (B 43)

private theorem inj : Function.Injective f := by
  apply AdjoinRoot.of.injective_of_degree_ne_zero
  rw [degree_eq_natDegree (cyclotomic_ne_zero 43 _),natDegree_cyclotomic]
  exact_mod_cast (Nat.totient_pos.mpr (by decide : 0<43)).ne'

private theorem cancel {a b : B 43} (unit : IsUnit b)
    (hb : ∃ v : ZMod 43, b=f v) (h : ∃ u : ZMod 43, a*b=f u) :
    ∃ v : ZMod 43, a=f v := by
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨u,h⟩ := h
  have nz : v ≠ 0 := by
    intro e
    apply zero_ne_one (α:=ZMod 43)
    apply inj
    rw [map_zero,map_one]
    rw [e,map_zero] at unit
    exact (isUnit_iff_dvd_one.mp unit |> zero_dvd_iff.mp).symm
  exact ⟨u/v,unit.mul_left_inj.mp (by rw [h,←map_mul,div_mul_cancel₀ _ nz])⟩

private theorem root (φ : O 301 →+* B 43) :
    ∃ r : Fin 6, φ z=(f 4)^(r.val+1) := by
  obtain ⟨c,hc⟩ := constants (φ z)
  have eq : z^43=z := by rw [show 43=7*6+1 by decide,pow_succ,pow_mul,
    hz.pow_eq_one,one_pow,one_mul]
  rw [←map_pow,eq] at hc
  have hr : c^7=1 := by
    apply inj
    rw [map_pow,←hc,←map_pow,hz.pow_eq_one,map_one,map_one]
  have hs : ∑ i ∈ Finset.range 7, c^i = 0 := by
    apply inj
    rw [map_sum,map_zero]
    simp_rw [map_pow,←hc,←map_pow φ,←map_sum φ,hz.geom_sum_eq_zero (by decide),map_zero]
  have ne : c ≠ 1 := by
    intro e
    rw [e] at hs
    exact (by decide : (∑ i ∈ Finset.range 7, (1:ZMod 43)^i) ≠ 0) hs
  obtain ⟨r,h⟩ := (show ∀ c : ZMod 43, c^7=1 → c ≠ 1 →
    ∃ r : Fin 6, c = 4^(r.val+1) by decide +kernel) c hr ne
  exact ⟨r,by rw [hc,h,map_pow]⟩

variable {m : ℕ}

private theorem least (hm : Good m) (φ : O 301 →+* B 43) :
    ∃ u : ZMod 43, φ (word m z w) = f u := by
  obtain ⟨r,hr⟩ := root φ
  have hy : (φ w)^43=1 := by rw [←map_pow,hw.pow_eq_one,map_one]
  have hx : (f 4)^7=1 := by rw [←map_pow,show (4:ZMod 43)^7=1 by decide,map_one]
  obtain ⟨d,hd⟩ := VariableR301Eigen.reindex hm hx hy r 0
  rw [VariableR301Cyclic.vanish f hm hy,←hr,show (0:Fin 42).val+1=1 by decide,pow_one] at hd
  have he : IsUnit ((f 42)^VariableR301Eigen.eigen m r 0) :=
    ((isUnit_iff_ne_zero.mpr (show (42:ZMod 43)≠0 by decide)).map f).pow _
  rw [hd] at he
  rw [map_word]
  apply cancel (isUnit_of_mul_isUnit_right he) (constants d)
  exact ⟨42^VariableR301Eigen.eigen m r 0,by rw [map_pow f,hd]⟩

theorem flat (hm : Good m) : Flat 43 (t m : O 301) := by
  intro φ
  have h := least hm φ
  rw [word_eq,map_mul,map_pow] at h
  exact cancel (((product_unit (carry m)).map φ).pow 43) (constants _) h

theorem relative (hm : Good m) (j : E 301 ≃+* E 301) :
    Flat 43 (rel j (t m) : O 301) := by
  intro φ
  have e : φ (rel j (t m) : O 301) * φ (act j (t m) : O 301) = φ (t m : O 301) := by
    rw [←map_mul,←Units.val_mul]
    exact congrArg (fun u : U 301 => φ (u:O 301)) (div_mul_cancel _ (act j (t m)))
  apply cancel ((act j (t m)).isUnit.map φ)
    (flat hm (φ.comp (NumberField.RingOfIntegers.mapRingEquiv j).toRingHom))
  rw [e]
  exact flat hm φ

#print axioms flat
#print axioms relative
end
end Proofs.Beal.VariableR301Flat
