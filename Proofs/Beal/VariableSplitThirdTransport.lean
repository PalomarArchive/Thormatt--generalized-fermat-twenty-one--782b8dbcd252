module

public import Proofs.Beal.VariableSplitGraphCoprime
public import Proofs.Beal.VariableSplitThirdCoprime
import Mathlib.Tactic

/-! # Both graph triples are pairwise coprime at every primitive root -/

@[expose] public section
namespace Proofs.Beal.VariableSplitThirdTransport
open Polynomial VariableSplitThirdPair VariableSplitThirdData VariableSplitGraphCoprime
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {k : Type*} [Field k]

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩

variable {w : k} [CharZero k]

def Pairwise (w : k) (u l : k[X]) : Prop :=
  let r := C (w^14)*rescale w⁻¹ u
  IsCoprime u r ∧ IsCoprime u l ∧ IsCoprime r l

theorem lift (hw : IsPrimitiveRoot w 29) {u l : k[X]} {f g : F[X]}
    (a : Model w u f) (b : Model w l g)
    (h : IsCoprime f (rotated 4 f) ∧ IsCoprime f g ∧ IsCoprime (rotated 4 f) g) :
    Pairwise w u l := by
  have r := a.turn hw
  exact ⟨a.coprime hw r h.1,a.coprime hw b h.2.1,r.coprime hw b h.2.2⟩

theorem second (hw : IsPrimitiveRoot w 29) : Pairwise w (poly w u₂) X :=
  lift hw (Model.table u₂ 14 (by decide) (by decide)) (Model.var w)
    VariableSplitThirdCoprime.second

theorem third (hw : IsPrimitiveRoot w 29) : Pairwise w (poly w u₃) (poly w u₂) :=
  lift hw (Model.table u₃ 14 (by decide) (by decide))
    (Model.table u₂ 14 (by decide) (by decide)) VariableSplitThirdCoprime.third

#print axioms second
#print axioms third

end
end Proofs.Beal.VariableSplitThirdTransport
