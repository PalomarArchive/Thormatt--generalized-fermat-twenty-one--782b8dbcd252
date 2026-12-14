module

public import Proofs.Beal.VariableSplitSymbolJetPole
import Mathlib.Tactic

/-! # The first digit of the alternating primitive

We use the full sum of (m−i) times the i,m−i determinant. Pairing
i and m−i gives (m−2i) times that determinant once. Keeping the
full sum makes the convolution and the five-term correction direct.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSymbolJetWedge
open VariableSplitSymbolJets VariableSplitSymbolJetBound VariableSplitSymbolJetLog
  VariableSplitSymbolJetPole VariableSplitSymbolJetSymbol VariableSplitSymbolVariation
  VariableSplitSymbolJetProject PowerSeries
noncomputable section
set_option maxHeartbeats 1200000

variable {p h m N : ℕ} [Fact p.Prime] {f g a b : S} {s t : ZMod p} {x y : ℚ}
  {A : Type*} [CommRing A]

def det (u v : ℕ → A) (i j : ℕ) : A := u i * v j - v i * u j

def core (m : ℕ) (u v : ℕ → A) : A :=
  ∑ k ∈ Finset.Ico 2 (m-1), (↑(m-k:ℕ)) * det u v k (m-k)

def conv (m : ℕ) (u v : ℕ → A) : A :=
  ∑ i ∈ Finset.range (m+1), u i * (v (m-i) * (↑(m-i:ℕ)))

theorem split (m : ℕ) (u v : ℕ → A) (hm : 3≤m) (hu : u 0=0) (hv : v 0=0) :
    conv m u v - conv m v u =
      core m u v + ((m:A)-2)*det u v 1 (m-1) := by
  let w (k : ℕ) := (↑(m-k:ℕ):A) * det u v k (m-k)
  have t : conv m u v - conv m v u = ∑ k ∈ Finset.Ico 1 m, w k := by
    rw [conv,conv,←Finset.sum_sub_distrib]
    trans ∑ k ∈ Finset.range (m+1), w k
    · apply Finset.sum_congr rfl
      intro k _
      unfold w det
      ring
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_Ico,Finset.mem_range] at *
      omega
    intro k hk h
    simp only [Finset.mem_Ico,Finset.mem_range] at *
    rcases (by omega : k=0 ∨ k=m) with rfl|rfl
    · simp [w,det,hu,hv]
    · simp [w]
  have e : Finset.Ico 1 m = insert 1 (insert (m-1) (Finset.Ico 2 (m-1))) := by
    ext k
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  rw [t,e,Finset.sum_insert (by simp;omega),Finset.sum_insert (by simp)]
  change w 1 + (w (m-1) + core m u v) = _
  unfold w
  rw [Nat.cast_sub (by omega : 1≤m),show m-(m-1)=1 by omega,Nat.cast_one]
  unfold det
  ring

theorem read_div {i : ℕ} (h : ¬p∣i) (r : Reads p (x*i) (s*i)) :
    Reads p x s := by
  have hx := recover h r.choose
  refine ⟨hx,mul_right_cancel₀ (show (i:ZMod p) ≠ 0 by rwa [Ne,ZMod.natCast_eq_zero_iff]) ?_⟩
  exact (Reads.mul (s:=VariableSplitFiltrationLReduction.res hx) ⟨hx,rfl⟩ (Reads.nat p i)).uniq r

private theorem project (j : Window p h m N) (f : S)
    (a : Reads p (coeff m f) s) (b : Reads p (p*coeff (m+h) f) (t*↑(m-1:ℕ)))
    (c : At p (-1) (coeff (m+2*h) f)) :
    Reads p (m*J p h m (integral f)) (s-m*t) := by
  have := j.low
  have := j.high
  have := j.ram
  have hc (i : ℕ) (d : ¬p∣i) : coeff i (integral f) * i = coeff i f := by
    rw [integral,coeff_mk,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr
      (show i≠0 from fun e => d (e.symm ▸ dvd_zero p)))]
  have main : Reads p (m*coeff m (integral f)) s := by
    rw [mul_comm,hc m j.units.1];exact a
  have mid : Reads p (p*coeff (m+h) (integral f)) t := by
    apply read_div j.units.2.1
    rw [mul_assoc,hc _ j.units.2.1,show (↑(m+h:ℕ):ZMod p)=↑(m-1:ℕ) by
      rw [show m+h=m-1+p by omega,Nat.cast_add,ZMod.natCast_self,add_zero]]
    exact b
  have deep : At p (-1) (coeff (m+2*h) (integral f)) :=
    recover j.units.2.2 (by rw [hc _ j.units.2.2];exact c)
  apply (main.sub ((Reads.nat p m).mul mid)).eq
  rw [J,mul_add,mul_sub,add_sub_cancel_left,sq]
  exact (At.nat m).mul ((At.prime.mul At.prime).mul deep)

private theorem lowB (j : Window p h m N) (x y : Entry p h N) :
    Reads p (coeff m (B x.v y.v x.f y.f))
      (conv m (low p x.f) (low p y.f) - conv m (low p y.f) (low p x.f)
       + 2*(y.v*low p x.f m) - 2*(x.v*low p y.f m)) := by
  rw [B,map_sub,map_add,map_sub,mul_assoc,mul_assoc 2,coeff_ofNat_mul,coeff_ofNat_mul,
    coeff_intCast_mul,coeff_intCast_mul]
  have two : Reads p 2 2 := by simpa using Reads.nat p 2
  exact (((low_product j x.logs y.logs).sub (low_product j y.logs x.logs)).add
    (two.mul ((Reads.int p y.v).mul (small j x.logs le_rfl)))).sub
    (two.mul ((Reads.int p x.v).mul (small j y.logs le_rfl)))

private theorem middleB (j : Window p h m N) (x y : Entry p h N) :
    Reads p (p * coeff (m+h) (B x.v y.v x.f y.f))
      (det (low p x.f) (low p y.f) 1 (m-1) * (↑(m-1:ℕ))) := by
  have z (v : ℤ) (s : Entry p h N) : At p 1 (p * coeff (m+h) (2*(v:S)*s.f)) := by
    rw [mul_assoc,coeff_ofNat_mul,coeff_intCast_mul]
    have two : At p 0 2 := by simpa using At.nat (p:=p) 2
    exact At.prime.mul (two.mul ((At.int v).mul (regular j s.logs
      (by have := j.cutoff;omega) j.units.2.1)))
  rw [B,map_sub,map_add,map_sub,mul_sub,mul_add,mul_sub,det,sub_mul,
    mul_assoc (low p x.f 1),mul_assoc (low p y.f 1)]
  apply ((middle_product j x.logs y.logs).sub (middle_product j y.logs x.logs)).eq
  rw [sub_right_comm,add_sub_cancel_left]
  exact (z _ _).sub (z _ _)

private theorem highB (j : Window p h m N) (x y : Entry p h N) :
    At p (-1) (coeff (m+2*h) (B x.v y.v x.f y.f)) := by
  have b (z : Entry p h N) :=
    (j.log_bounds z.logs.derivative ((z.logs.zero j).mono (by decide))).1
  have s : Bound p 0 N (-1) (B x.v y.v x.f y.f) :=
    ((((b x).mul y.logs.derivative).sub ((b y).mul x.logs.derivative)).add
      ((Bound.integer y.v).twice.mul (b x))).sub ((Bound.integer x.v).twice.mul (b y))
  exact s.plain _ j.cutoff.ge

theorem first (j : Window p h m N) (x y : Entry p h N) :
    2*m*VariableSplitSymbolTorsionLift.red (VariableSplitSymbolJetResidue.eval j x y) =
      core m (low p x.f) (low p y.f) +
      2*(det (low p x.f) (low p y.f) (m-1) 1 +
        (y.v*low p x.f m - x.v*low p y.f m)) := by
  have r := project j _ (lowB j x y) (middleB j x y) (highB j x y)
  have t : Reads p (symbol m x y)
      (VariableSplitSymbolTorsionLift.red (VariableSplitSymbolJetResidue.eval j x y)) :=
    ⟨integral_symbol j x y,rfl⟩
  have two : Reads p 2 2 := by simpa using Reads.nat p 2
  rw [((two.mul (Reads.nat p m)).mul t).uniq (by
    rw [symbol,digit,mul_comm (2:ℚ),mul_assoc,mul_div_cancel₀ _ (by norm_num)]
    exact r)]
  rw [split m _ _ j.low (small_zero j x.logs) (small_zero j y.logs)]
  unfold det
  ring

#print axioms first
end
end Proofs.Beal.VariableSplitSymbolJetWedge
