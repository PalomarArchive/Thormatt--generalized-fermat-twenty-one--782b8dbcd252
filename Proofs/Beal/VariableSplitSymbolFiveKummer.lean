module

public import Proofs.Beal.VariableSplitSymbolFiveLaw
public import Proofs.Beal.VariableSplitSymbolFiniteCharacter
import Mathlib.Tactic

/-! # The five-term character is a Kummer character

Ten roots suffice for the continuous character on the full Galois group.
No independence of the five basic radicals is required.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolFiveKummer
open VariableSplitSymbolSwap VariableSplitSymbolFiveLaw
noncomputable section
set_option maxHeartbeats 1600000

variable {q : ℕ} [Fact q.Prime] [NeZero (2 : ZMod q)]
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] {ζ : K}

theorem realize (prim : IsPrimitiveRoot ζ q)
    (d : Five q Gal(L/K) (algebraMap K L ζ)) :
    ∃ (H : K) (z : L), z ≠ 0 ∧ z^q = algebraMap K L H ∧
      ∀ g : Gal(L/K), g z = (algebraMap K L ζ)^(d.χ g).val * z := by
  classical
  let s : Set L := {d.x,d.y,d.a,d.b,d.t,d.γX,d.γY,d.γR,d.γS,d.γZ}
  let : Finite s := by unfold s; infer_instance
  apply VariableSplitSymbolFiniteCharacter.realize prim (law d) s
  intro g t h
  have x := h d.x (by simp [s])
  have y := h d.y (by simp [s])
  have a := h d.a (by simp [s])
  have b := h d.b (by simp [s])
  have e := h d.t (by simp [s])
  have eq (u : L) : g • u = g u := rfl
  have eq' (u : L) : t • u = t u := rfl
  have r := same d.R g t (by rw [eq,eq',map_div₀,map_div₀,x,y])
    (by rw [eq,eq',map_div₀,map_div₀,x,e]) (h d.γR (by simp [s]))
  have v := same d.S g t (by simp only [eq,eq',map_div₀,map_mul,x,y,a,b])
    (by simp only [eq,eq',map_div₀,map_mul,x,b,e]) (h d.γS (by simp [s]))
  have z := same d.Z g t (by rw [eq,eq',map_div₀,map_div₀,a,b])
    (by rw [eq,eq',map_div₀,map_div₀,e,b]) (h d.γZ (by simp [s]))
  rw [Five.χ,Five.χ,same d.X g t x a (h d.γX (by simp [s])),
    same d.Y g t y b (h d.γY (by simp [s])),r,v,z]

#print axioms realize
end
end Proofs.Beal.VariableSplitSymbolFiveKummer
