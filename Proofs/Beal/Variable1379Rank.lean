module

public import Proofs.Beal.VariableLocalRank
import Mathlib.Tactic

/-! # The three odd layers at conductor 1379

Use signed functions on the nonzero classes modulo 197. Multiplicative
translation recovers every row of an inverse from its first row. The
certificates therefore contain two short vectors for each layer.
-/

@[expose] public section
namespace Proofs.Beal.Variable1379Rank
open VariableLocalRank
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private abbrev H := Half 197
private abbrev R := Fin 197
private abbrev F := ZMod 7
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem half_sum (f : R → F) (h0 : f 0 = 0) (he : ∀ x, f (-x) = f x) :
    (∑ x, f x) = 2 * ∑ k : H, f (index k) := by
  change (∑ x : Fin (196+1), f x) = _
  rw [Fin.sum_univ_succ,h0,zero_add,two_mul]
  change (∑ x : Fin (98+98), f x.succ) = _
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rfl
  · apply Fintype.sum_equiv Fin.revPerm
    intro i
    have test : ∀ j : Fin 98, (Fin.natAdd 98 j).succ = -index (Fin.revPerm j : H) :=
      by decide +kernel
    rw [test,he]

private def target (a : R) : F :=
  if a = 1 then 2 else if a = -1 then -2 else 0

private def inv : H → R := inverses 714488142489038809245272801994336225306428750169786773981769830403023436626472915099194667621089002747627872305671707191850650928298535422015740193011223706325739958880624142894056431986664993222540294909829872323955898852088

private theorem inv_eq : ∀ i : H, index i * inv i = 1 := by decide +kernel

private theorem target_eq : ∀ i j : H,
    target (index i * inv j) = 2 * if i = j then 1 else 0 := by decide +kernel

private theorem layer (m : ℕ) (d v : R → F)
    (diff : ∀ r : R, d r - d (r - Fin.ofNat 197 7) = numerator 7 m r)
    (zero : d 0 = 0) (neg : ∀ r, d (-r) = -d r ∧ v (-r) = -v r)
    (check : ∀ a : R, ∑ x, v x * d (x*a) = target a) :
    Nonempty (Layer 197 7 m) := by
  refine ⟨⟨d, inv, fun i k => v (index k * inv i), diff, inv_eq, ?_⟩⟩
  intro i j
  simp only [entry,zero,sub_zero]
  apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
  let f : R → F := fun x => v (x * inv i) * d (x * inv j)
  have h0 : f 0 = 0 := by simp [f,zero]
  have he (x : R) : f (-x) = f x := by
    simp only [f, neg_mul, (neg _).1, (neg _).2, mul_neg, neg_neg]
  rw [←half_sum f h0 he, ←target_eq, ←check]
  let perm : R ≃ R := ⟨fun x => x * inv i, fun x => x * index i,
    fun x => by dsimp only; rw [mul_assoc, mul_comm (inv i), inv_eq, mul_one],
    fun x => by dsimp only; rw [mul_assoc, inv_eq, mul_one]⟩
  apply Fintype.sum_equiv perm
  intro x
  change v (x * inv i) * d (x * inv j) = v (x * inv i) * d (x * inv i * (index i * inv j))
  rw [← mul_assoc, mul_assoc x, mul_comm (inv i), inv_eq, mul_one]

theorem layers197 (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 7) :
    Nonempty (Layer 197 7 m) := by
  have : m = 1 ∨ m = 3 ∨ m = 5 := by obtain ⟨i,hi⟩ := hm; omega
  rcases this with rfl|rfl|rfl
  · apply layer 1 (digits 7 28821350954821491026127228830087080509545701581879716784719487479483853889936878378749008527783819918012861427778994530485580196546136659340275074254048744311843603600)
      (digits 7 19211513878673635507374094895758270060688279250880748350891527155770515655777034376828927539893741603923369783849920938819123417500362420011426527047155562506652258945) <;> decide +kernel
  · apply layer 3 (digits 7 3474009233674323987620949181193522093927309373123458680975092137502985121745277434365929443936157457885797191082484488974490096179508139577710101973718241686746480000)
      (digits 7 25661285948465912861153820534678727396153815796999608642162490962134939879754288168666571880043513281788314500855118634604654290028239556340194475985858428395173673426) <;> decide +kernel
  · apply layer 5 (digits 7 3212680777887479317507373302488815357309493862070589550346518042383357584228916266168850572332601732695581999395085655774020990437049616839327133108829585894191222400)
      (digits 7 27438013015914677447338703750928425690472927038383205427125679484726028759114794216676854141187344604450232799677559758300471584277003198522091881206800472616880826352) <;> decide +kernel

#print axioms layers197
end
end Proofs.Beal.Variable1379Rank
