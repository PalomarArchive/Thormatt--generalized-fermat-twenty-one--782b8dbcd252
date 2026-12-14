module

public import Proofs.Beal.FortyOneMoving
public import Proofs.Beal.FortyOneLinearLift
import Mathlib.Tactic

/-! # Simultaneous Hensel lifting of the three moving points

The polynomial D has three blocks of 7^m copies each. Moving their
parameters at digit r changes the error at digit r+m. The three missing
powers determine the required motions. Ordinary polynomial corrections
then absorb every other coefficient.
-/

@[expose] public section
namespace Proofs.Beal.FortyOneCusp
open Polynomial FortyOneFields FortyOneWitt FortyOneLimits FortyOneGaps
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {G A S D P Q V : W[X]} {n m r : ℕ}

theorem fixed_root (hg : 7 ∣ G-1) (fg : frob G = G) (m : ℕ) :
    ∃ S, Root G S (m+1) ∧ frob S = S := by
  induction m with
  | zero =>
    refine ⟨1,⟨by simp,?_⟩,map_one _⟩
    rw [pow_one,one_pow,← neg_sub]; exact dvd_neg.mpr hg
  | succ m ih =>
    obtain ⟨S,hS,fS⟩ := ih
    exact ⟨_,(hS.improve (by omega)).1,by simp only [refineRoot,map_sub,map_mul,map_ofNat,
      map_pow,fS,fg]⟩

theorem Fits.plus {a : ℕ} (hp : Fits n a P) (hq : Fits n a Q) (r : ℕ) :
    Fits n a (P+7^r*Q) := by
  apply hp.add
  simpa only [map_pow,map_ofNat] using hq.scale (7^r)

theorem gaps_of_error (hn : 6 ≤ n) (hr : 1 ≤ r) {E : W[X]}
    (h : D*V = P+S*Q+7^r*E) (shape : Shape n P Q)
    (unit : 7 ∣ V-1) (s : 7 ∣ S-1) : Gaps n (red D) := by
  have e := congrArg red h
  simp only [map_mul,map_add,map_pow,red_seven,zero_pow (show r≠0 by omega),
    zero_mul,add_zero,unit_reduction unit,unit_reduction s,one_mul,mul_one] at e
  rw [e,← map_add]
  have vanish (i : ℕ) (hi : i = n-1 ∨ i = n-3 ∨ i = n-5) : (red (P+Q)).coeff i = 0 := by
    have z : (P+Q).coeff i = 0 := by
      by_contra nz
      exact (shape.gaps hn i nz).2 hi
    simp only [red,coe_mapRingHom,coeff_map,z,map_zero]
  exact ⟨vanish _ (by omega),vanish _ (by omega),vanish _ (by omega)⟩

private theorem next_error {U Z E B C' : W[X]}
    (hr : 1 ≤ r) (unit : 7 ∣ V-1) (s : 7 ∣ S-1)
    (h : D*V = P+S*Q+7^r*E)
    (cancel : red E = red (D*U+Z+B+C')) :
    (7:W[X])^(r+1) ∣ (D-7^r*Z)*(V-7^r*U)-((P+7^r*B)+S*(Q+7^r*C')) := by
  let t := E-(D*U+Z*V+B+S*C')+7^r*Z*U
  have zero : red t=0 := by
    simp only [t,map_add,map_sub,map_mul,map_pow,red_seven,zero_pow (show r≠0 by omega),
      zero_mul,add_zero,unit_reduction unit,unit_reduction s,one_mul,mul_one]
    simpa only [map_add,map_mul,sub_eq_zero] using cancel
  have dv : (7:W[X]) ∣ t := (poly_seven_dvd_iff _).mpr zero
  rw [pow_succ,show (D-7^r*Z)*(V-7^r*U)-((P+7^r*B)+S*(Q+7^r*C')) = 7^r*t by
    dsimp only [t]; linear_combination h]
  exact mul_dvd_mul dvd_rfl dv

structure Stage (G A : W[X]) (n m r : ℕ) where
  a : W
  b : W
  c : W
  fa : integerFrob a = a
  fb : integerFrob b = b
  fc : integerFrob c = c
  ra : residue a = 1
  rb : residue b = 2
  rc : residue c = 3
  P : W[X]
  Q : W[X]
  V : W[X]
  S : W[X]
  fP : frob P = P
  fQ : frob Q = Q
  fV : frob V = V
  fS : frob S = S
  shape : Shape n P Q
  unit : (7:W[X]) ∣ V-1
  root : Root G S (r+m)
  congr : (7:W[X])^(r+m) ∣ motion m A a b c*V - (P+S*Q)

def Near (p : Stage G A n m r) (q : Stage G A n m (r+1)) : Prop :=
  7^r ∣ q.a-p.a ∧ 7^r ∣ q.b-p.b ∧ 7^r ∣ q.c-p.c ∧
  7^(r+m) ∣ q.P-p.P ∧ 7^(r+m) ∣ q.Q-p.Q

theorem Stage.start (hg : 7 ∣ G-1) (fg : frob G = G) (fA : frob A = A)
    (p : Marked G (motion m A 1 2 3) n m 0) : Nonempty (Stage G A n m 1) := by
  obtain ⟨S,hs,fs⟩ := fixed_root hg fg m
  obtain ⟨P,Q,V,shape,unit,z,hz⟩ := p.unmark hs
  have dv : (7:W[X]) ∣ tracePoly V-1 := by
    apply (poly_seven_dvd_iff _).mpr
    change red (tracePoly V-1) = 0
    rw [map_sub,red_trace_congr (Q:=1) ((unit_reduction unit).trans (map_one red).symm),
      red_trace (map_one _),map_one,sub_self]
  refine ⟨⟨1,2,3,map_one _,map_ofNat _ _,map_ofNat _ _,map_one _,map_ofNat _ _,map_ofNat _ _,
    tracePoly P,tracePoly Q,tracePoly V,S,trace_fixed _,trace_fixed _,trace_fixed _,fs,
    ⟨shape.1.trace,shape.2.trace⟩,dv,by rw [Nat.add_comm]; exact hs,?_⟩⟩
  have fd : frob (motion m A 1 2 3) = motion m A 1 2 3 := by
    simp only [motion,block,map_mul,map_pow,map_sub,frob_X,map_ofNat,map_one,fA]
  have h := congrArg frob hz
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,fd,fs] at h
  rw [Nat.add_comm]
  refine ⟨tracePoly z,?_⟩
  unfold tracePoly
  linear_combination 4*hz + 4*h

theorem Stage.red_motion (p : Stage G A n m r) :
    red (motion m A p.a p.b p.c) = red (motion m A 1 2 3) := by
  simp only [motion,block,map_mul,map_pow,red_X_sub,p.ra,p.rb,p.rc]
  simp only [map_ofNat,map_one]

private theorem digit (hr : 1 ≤ r) {x : W} (y : W) :
    residue (x+7^r*y) = residue x := by
  rw [map_add,map_mul,map_pow,map_ofNat,show (7:K)=0 from CharP.cast_eq_zero K 7,
    zero_pow (show r≠0 by omega),zero_mul,add_zero]

theorem Stage.next (fg : frob G = G) (fA : frob A = A)
    (hn : 6 ≤ n) (hr : 1 ≤ r)
    (mon : (red (motion m A 1 2 3)).Monic) (deg : (red (motion m A 1 2 3)).natDegree=n)
    (p : Stage G A n m r) : ∃ q : Stage G A n m (r+1), Near p q := by
  have hpos : 1 ≤ r+m := by omega
  let D := motion m A p.a p.b p.c
  let S := refineRoot G p.S
  have fs : frob S = S := by
    simp only [S,refineRoot,map_sub,map_mul,map_ofNat,map_pow,fg,p.fS]
  have fd : frob D = D := by
    simp only [D,motion,block,map_mul,map_pow,map_sub,frob_X,frob_C,p.fa,p.fb,p.fc,fA]
  obtain ⟨hs,sd⟩ := p.root.improve hpos
  have div : (7:W[X])^(r+m) ∣ D*p.V-(p.P+S*p.Q) := by
    rw [show D*p.V-(p.P+S*p.Q) = (D*p.V-(p.P+p.S*p.Q))-(S-p.S)*p.Q by ring]
    exact dvd_sub p.congr (dvd_mul_of_dvd_left sd _)
  obtain ⟨E,he⟩ := div
  have eq : D*p.V=p.P+S*p.Q+7^(r+m)*E := by linear_combination he
  have ef : frob E = E := by
    have h := congrArg frob he
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,fd,fs,p.fP,p.fQ,p.fV] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (7:W[X])≠0)) (h.symm.trans he)
  have gaps := gaps_of_error hn hpos eq p.shape p.unit hs.unit
  obtain ⟨h₁,h₂,h₃⟩ := pieces m A p.a p.b p.c
  have h₁' := congrArg red h₁
  have h₂' := congrArg red h₂
  have h₃' := congrArg red h₃
  simp only [map_mul,red_X_sub,p.ra,p.rb,p.rc] at h₁' h₂' h₃'
  rw [← p.red_motion] at mon deg
  obtain ⟨x,y,z,U,B,C',fx,fy,fz,fu,fb,fc,sh,hcancel⟩ :=
    linear_lift hn mon deg gaps h₁' h₂' h₃' fd
      (by simp only [part1,rest,block,map_mul,map_pow,map_sub,frob_X,frob_C,p.fa,p.fb,p.fc,fA])
      (by simp only [part2,rest,block,map_mul,map_pow,map_sub,frob_X,frob_C,p.fa,p.fb,p.fc,fA])
      (by simp only [part3,rest,block,map_mul,map_pow,map_sub,frob_X,frob_C,p.fa,p.fb,p.fc,fA]) ef
  obtain ⟨Z,hm,hZ⟩ := move_three m r hr A p.a p.b p.c x y z
  have cancel : red E = red (D*U+Z+B+C') := by
    rw [hcancel]
    simp only [map_add,hZ,D]; ring
  have vu : (7:W[X]) ∣ p.V-7^(r+m)*U-1 := by
    rw [sub_right_comm]
    exact dvd_sub p.unit (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : r+m≠0)) _)
  refine ⟨⟨p.a+7^r*x,p.b+7^r*y,p.c+7^r*z,?_,?_,?_,
    (digit hr _).trans p.ra,(digit hr _).trans p.rb,(digit hr _).trans p.rc,
    p.P+7^(r+m)*B,p.Q+7^(r+m)*C',p.V-7^(r+m)*U,S,?_,?_,?_,fs,
    ⟨p.shape.1.plus sh.1 _,p.shape.2.plus sh.2 _⟩,vu,?_,?_⟩,?_⟩
  · rw [map_add,map_mul,map_pow,map_ofNat,p.fa,fx]
  · rw [map_add,map_mul,map_pow,map_ofNat,p.fb,fy]
  · rw [map_add,map_mul,map_pow,map_ofNat,p.fc,fz]
  · rw [map_add,map_mul,map_pow,map_ofNat,p.fP,fb]
  · rw [map_add,map_mul,map_pow,map_ofNat,p.fQ,fc]
  · rw [map_sub,map_mul,map_pow,map_ofNat,p.fV,fu]
  · rw [Nat.succ_add]; exact hs
  · rw [Nat.succ_add,hm]
    exact next_error hpos p.unit hs.unit eq cancel
  · simp only [Near,add_sub_cancel_left]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

private theorem stages (hg : 7 ∣ G-1) (fg : frob G = G) (fA : frob A = A)
    (hn : 6 ≤ n) (mon : (red (motion m A 1 2 3)).Monic)
    (deg : (red (motion m A 1 2 3)).natDegree=n)
    (p : Marked G (motion m A 1 2 3) n m 0) :
    ∃ f : (i : ℕ) → Stage G A n m (i+1), ∀ i, Near (f i) (f (i+1)) := by
  let advance (i : ℕ) (s : Stage G A n m (i+1)) :=
    Stage.next fg fA hn (by omega : 1 ≤ i+1) mon deg s
  let f : (i : ℕ) → Stage G A n m (i+1) := fun i =>
    Nat.rec (motive := fun j => Stage G A n m (j+1))
      (Classical.choice (Stage.start hg fg fA p)) (fun j s => (advance j s).choose) i
  exact ⟨f,fun i => (advance i (f i)).choose_spec⟩

private theorem fit_limit {a : ℕ} {f : ℕ → W[X]} (hf : ∀ i, Fits n a (f i))
    (ff : ∀ i, frob (f i) = f i)
    (step : ∀ i, (7:W[X])^(i+1+m) ∣ f (i+1) - f i) :
    ∃ z, Fits n a z ∧ frob z = z ∧ ∀ i, (7:W[X])^(i+1) ∣ z - f i := by
  obtain ⟨z,_,l⟩ := exists_poly_limit n f (fun i => (hf i).degree)
    (fun i => (pow_dvd_pow _ (Nat.le_add_right _ m)).trans (step i))
  refine ⟨z,?_,poly_limit_fixed ff l,l⟩
  intro j hj
  by_contra h
  exact hj (poly_limit_coeff_zero (fun i => by_contra fun e => h (hf i j e)) l)

private theorem point_limit {f : ℕ → W} {u : K} (ff : ∀ i, integerFrob (f i) = f i)
    (res : ∀ i, residue (f i) = u)
    (step : ∀ i, (7:W)^(i+1) ∣ f (i+1) - f i) :
    ∃ z, integerFrob z = z ∧ residue z = u ∧ ∀ i, (7:W)^(i+1) ∣ z - f i := by
  obtain ⟨z,l⟩ := exists_limit f step
  refine ⟨z,limit_fixed ff l,?_,l⟩
  have h := l 0
  rw [pow_one] at h
  exact (sub_eq_zero.mp ((map_sub residue z (f 0)).symm.trans ((residue_zero _).mpr h))).trans (res 0)

private theorem use_limit (p : Stage G A n m r) (hr : 1 ≤ r) {a b c : W}
    (ha : 7^r ∣ a-p.a) (hb : 7^r ∣ b-p.b) (hc : 7^r ∣ c-p.c)
    (hp : 7^r ∣ P-p.P) (hq : 7^r ∣ Q-p.Q) :
    (7:W[X])^r ∣ motion m A a b c*p.V-(P+p.S*Q) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,hz⟩ := hc
  rw [show a = p.a+7^r*x by linear_combination hx,show b = p.b+7^r*y by linear_combination hy,
    show c = p.c+7^r*z by linear_combination hz]
  obtain ⟨E,eq,_⟩ := move_three m r hr A p.a p.b p.c x y z
  rw [eq]
  have h := dvd_sub (dvd_sub ((pow_dvd_pow _ (Nat.le_add_right r m)).trans p.congr)
    (dvd_mul_of_dvd_left ((pow_dvd_pow (7:W[X]) (Nat.le_add_right r m)).trans
      (dvd_mul_right _ E)) p.V)) (dvd_add hp (dvd_mul_of_dvd_right hq p.S))
  convert h using 1
  ring

/-- Every vanishing vector of marks lifts to a simultaneous factorization
to all precisions, with the same three parameters and bounded polynomials.
Only the approximating square root and the auxiliary unit depend on precision. -/
theorem motion_limit (hg : 7 ∣ G-1) (fg : frob G = G) (fA : frob A = A)
    (hn : 6 ≤ n) (mon : (red (motion m A 1 2 3)).Monic)
    (deg : (red (motion m A 1 2 3)).natDegree=n)
    (p : Marked G (motion m A 1 2 3) n m 0) :
    ∃ (a b c : W) (P Q : W[X]), integerFrob a = a ∧ integerFrob b = b ∧ integerFrob c = c ∧
      residue a = 1 ∧ residue b = 2 ∧ residue c = 3 ∧
      Shape n P Q ∧ frob P=P ∧ frob Q=Q ∧ ∀ i : ℕ,
      ∃ S V, Root G S (i+1) ∧ (7:W[X]) ∣ V-1 ∧
        (7:W[X])^(i+1) ∣ motion m A a b c*V-(P+S*Q) := by
  obtain ⟨f,step⟩ := stages hg fg fA hn mon deg p
  obtain ⟨a,fa,ra,la⟩ := point_limit (f:=fun i => (f i).a)
    (fun i => (f i).fa) (fun i => (f i).ra) (fun i => (step i).1)
  obtain ⟨b,fb,rb,lb⟩ := point_limit (f:=fun i => (f i).b)
    (fun i => (f i).fb) (fun i => (f i).rb) (fun i => (step i).2.1)
  obtain ⟨c,fc,rc,lc⟩ := point_limit (f:=fun i => (f i).c)
    (fun i => (f i).fc) (fun i => (f i).rc) (fun i => (step i).2.2.1)
  obtain ⟨P,sp,fp,lp⟩ := fit_limit (m:=m) (f:=fun i => (f i).P)
    (fun i => (f i).shape.1) (fun i => (f i).fP) (fun i => (step i).2.2.2.1)
  obtain ⟨Q,sq,fq,lq⟩ := fit_limit (m:=m) (f:=fun i => (f i).Q)
    (fun i => (f i).shape.2) (fun i => (f i).fQ) (fun i => (step i).2.2.2.2)
  exact ⟨a,b,c,P,Q,fa,fb,fc,ra,rb,rc,⟨sp,sq⟩,fp,fq,fun i =>
    ⟨(f i).S,(f i).V,(f i).root.reduce _ (by omega),(f i).unit,
      use_limit (f i) (by omega) (la i) (lb i) (lc i) (lp i) (lq i)⟩⟩

#print axioms motion_limit

#print axioms Stage.start
#print axioms Stage.next

end
end Proofs.Beal.FortyOneCusp
