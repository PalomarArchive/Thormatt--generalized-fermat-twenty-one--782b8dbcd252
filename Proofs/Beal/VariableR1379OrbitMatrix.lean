module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # A cyclic certificate for the real circular units of conductor 1379

At 44129 the 197th-power character takes its values in the group generated
by 38^7. The logarithms of the 588 corrected units form a cyclic matrix.
One vector, rotated through the orbit, recovers each coefficient minus the
average of all coefficients. The kernel consists exactly of the constant vectors.
The literal generator is in `attempts/beal/rescue/reverse1379/units/search.py`.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379OrbitMatrix

set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500
private instance : Fact (Nat.Prime 44129) := ⟨by norm_num⟩

def exponent (i : ZMod 588) : ℕ := ((199 : ZMod 1379)^i.val).val

/-- Evaluate the corrected real unit at the split root 38. -/
def residue (i : ZMod 588) : ZMod 44129 :=
  let x := (38 : ZMod 44129) ^ exponent i
  (1-x)*(1+x^7)*(1+x^197+x^394)*((1-x⁻¹)*(1+(x⁻¹)^7)*(1+(x⁻¹)^197+(x⁻¹)^394))

def mu : ZMod 44129 := (38 : ZMod 44129)^7

-- Two short tables encode the logarithm. All 197 inputs are checked below.
def shift (i : ℕ) : ℕ :=
  533557586852182829745054926515474413401865333224253460331717278976416228356282968378723249361626734170103054821642174555208515150904820109114324230521616790552859001700939403689009823491807062025376007496275618678981953253412348566308435440053943273724026131088425336704995451392599108415159238393164220470082501801912270857215515373156934882498639155080773905463249170483859706623751825070625629889168165395772803543796417050353697902297388381326050
    / 197^i % 197

def decode (x : ZMod 44129) : ZMod 197 :=
  let slot := (x.val / 197 + shift (x.val % 197)) % 251
  ((1331793138742684211783062384894028647978271836244420196896538202912144117922846458030565494153971997081076078699449670580329771492153021402669502975855992812833612106382784905266971978320001584220034086849578152102015241415917306883277339480317327545924003675056084198780008614535043810580464003705220638490307782412502545675709286764527014598552757566576473442239444802880278515802077940826514699888543401439156143771239935054628069890629881556319183670744190456572631631819464014379378365542517094213019932357429690
      / 197^slot % 197 : ℕ) : ZMod 197)

/-- Discrete logarithm of the 224th power, on nonzero residues. -/
def log197 (x : ZMod 44129) : ZMod 197 := decode (x^224)

theorem log_spec {x : ZMod 44129} (hx : x ≠ 0) :
    ((38 : ZMod 44129)^7)^(log197 x).val = x^224 := by
  have root : IsPrimitiveRoot mu 197 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  have hp : (x^224)^197 = 1 := by rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hx
  obtain ⟨i,hi,h⟩ := root.eq_pow_of_pow_eq_one hp
  change mu ^ (decode (x^224)).val = _
  rw [← h]
  exact (show ∀ k : Fin 197, mu ^ (decode (mu^k.val)).val = mu^k.val by decide +kernel) ⟨i,hi⟩

theorem log_mul {x y : ZMod 44129} (hx : x ≠ 0) (hy : y ≠ 0) :
    log197 (x*y) = log197 x + log197 y := by
  have root : IsPrimitiveRoot mu 197 := isPrimitiveRoot_of_mem_nthRootsFinset
    (by decide) ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr (by decide)) (by decide)
  apply ZMod.val_injective 197
  apply root.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [ZMod.val_add,←pow_eq_pow_mod _ root.pow_eq_one,pow_add]
  unfold mu
  rw [log_spec (mul_ne_zero hx hy),log_spec hx,log_spec hy,mul_pow]

theorem log_pow {x : ZMod 44129} (hx : x ≠ 0) (n : ℕ) :
    log197 (x^n) = (n : ZMod 197) * log197 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; decide
  | succ n ih => rw [pow_succ, log_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem log_prod {ι : Type*} [Fintype ι] (f : ι → ZMod 44129) (hf : ∀ i, f i ≠ 0) :
    log197 (∏ i, f i) = ∑ i, log197 (f i) := by
  classical
  suffices ∀ s : Finset ι, log197 (∏ i ∈ s, f i) = ∑ i ∈ s, log197 (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; decide
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      log_mul (hf _) (Finset.prod_ne_zero_iff.mpr (fun k _ => hf k)), ih]

-- Base-197 digits indexed from the least significant digit.
private def row (i : ZMod 588) : ZMod 197 :=
  ((76021934587896807066849815582065053708735958389899634838245463437547562270672691935019769682684363076311488611492404319222687303744189239053500935485969332264838666625366199106344269749497745895103644759595132068568478533986803970758633239550183226534760288105214757782265981509560412621215733939391576129699716718785612150637443354284736596500529468757196110977274194288477120044723500716471275956616748822592739300522934057061415817848194663663935215571036488791414804108146410233294941245581090471103345472087965576161783544602848004240083498250364775847890758340845962941518781697330043945474225338884379324272513197248698033148745770089103232097720657251134836144256190702962333681640654660267081271506126332931047580379300639509236933653899044738467037055000545031850220445799530506363030261385841581605355279263499796577705799343520267422014698687014943239341460763368195634437013303340739461588672891730561551347507330884891179151344439083058865119987649780698323649511503333019843336416875941687352838740112430384168035143340999374917107993016659404928147013940096109789945904958738701337365415212984050230287128241482556678204167169563427706594378359148511951742799748396801776553727192649476570134152781691674072625258756563538101040217132383021704945397899064476691303076149056733856465644082489104437938988514397367765487823675698534767
      / 197^i.val % 197 : ℕ) : ZMod 197)

private def dual (i : ZMod 588) : ZMod 197 :=
  ((325385029738328603857767611533015682579645545789347274436880802474651344876291257378484620179085875180808495065656116328221711765464392340350426450368915560457738513848665060717362909856814567855189906775577932784878253851667199909554666635920656501722432231287661180676334658784815110582929860874016444526533613500266138024758143149043599293459614727440160729062920125430086006529508868166545372573398019398195697952181430004271743790067908958531815767765177045460562130401752708331392767073984343820045316967416129873315646731975049669154346869542312952902287330878288212557510217293770106179883593911248719931136780529787115888644995062586684187770463163440539128096149135004639871850592160053961813186144500032398594418094287208979579099905049112566863637850830194814041535659599654768407253579789496268426980340191394244905157125848060626082515203164256637767663313743202524584057049716318869456561364388485526436673634470018584955248426203380061841613853839623006609337656080699931593300829404956402987761359221002981389465000521560274248193117477990845888700479214619646218348155692677595823955143874815786646585271340530288505672615686687123099096217765589501814864709321442551045303600340129608309318525603997593642015943328130805554130073644167286991021324064659399932461702348905460842775548762716681526949900038664830381236495627315083
      / 197^i.val % 197 : ℕ) : ZMod 197)

private theorem row_spec : ∀ i, log197 (residue i) = row i := by decide +kernel

-- Separate the 345,744 products to limit the size of each kernel reduction.
private abbrev dualEq (d : ZMod 588) : Prop :=
  ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 131

private abbrev block (k : ℕ) : Prop :=
  ∀ j : Fin 7, dualEq ((k*7 + j.val : ℕ) : ZMod 588)

private theorem block0 : block 0 := by decide +kernel
private theorem block1 : block 1 := by decide +kernel
private theorem block2 : block 2 := by decide +kernel
private theorem block3 : block 3 := by decide +kernel
private theorem block4 : block 4 := by decide +kernel
private theorem block5 : block 5 := by decide +kernel
private theorem block6 : block 6 := by decide +kernel
private theorem block7 : block 7 := by decide +kernel
private theorem block8 : block 8 := by decide +kernel
private theorem block9 : block 9 := by decide +kernel
private theorem block10 : block 10 := by decide +kernel
private theorem block11 : block 11 := by decide +kernel
private theorem block12 : block 12 := by decide +kernel
private theorem block13 : block 13 := by decide +kernel
private theorem block14 : block 14 := by decide +kernel
private theorem block15 : block 15 := by decide +kernel
private theorem block16 : block 16 := by decide +kernel
private theorem block17 : block 17 := by decide +kernel
private theorem block18 : block 18 := by decide +kernel
private theorem block19 : block 19 := by decide +kernel
private theorem block20 : block 20 := by decide +kernel
private theorem block21 : block 21 := by decide +kernel
private theorem block22 : block 22 := by decide +kernel
private theorem block23 : block 23 := by decide +kernel
private theorem block24 : block 24 := by decide +kernel
private theorem block25 : block 25 := by decide +kernel
private theorem block26 : block 26 := by decide +kernel
private theorem block27 : block 27 := by decide +kernel
private theorem block28 : block 28 := by decide +kernel
private theorem block29 : block 29 := by decide +kernel
private theorem block30 : block 30 := by decide +kernel
private theorem block31 : block 31 := by decide +kernel
private theorem block32 : block 32 := by decide +kernel
private theorem block33 : block 33 := by decide +kernel
private theorem block34 : block 34 := by decide +kernel
private theorem block35 : block 35 := by decide +kernel
private theorem block36 : block 36 := by decide +kernel
private theorem block37 : block 37 := by decide +kernel
private theorem block38 : block 38 := by decide +kernel
private theorem block39 : block 39 := by decide +kernel
private theorem block40 : block 40 := by decide +kernel
private theorem block41 : block 41 := by decide +kernel
private theorem block42 : block 42 := by decide +kernel
private theorem block43 : block 43 := by decide +kernel
private theorem block44 : block 44 := by decide +kernel
private theorem block45 : block 45 := by decide +kernel
private theorem block46 : block 46 := by decide +kernel
private theorem block47 : block 47 := by decide +kernel
private theorem block48 : block 48 := by decide +kernel
private theorem block49 : block 49 := by decide +kernel
private theorem block50 : block 50 := by decide +kernel
private theorem block51 : block 51 := by decide +kernel
private theorem block52 : block 52 := by decide +kernel
private theorem block53 : block 53 := by decide +kernel
private theorem block54 : block 54 := by decide +kernel
private theorem block55 : block 55 := by decide +kernel
private theorem block56 : block 56 := by decide +kernel
private theorem block57 : block 57 := by decide +kernel
private theorem block58 : block 58 := by decide +kernel
private theorem block59 : block 59 := by decide +kernel
private theorem block60 : block 60 := by decide +kernel
private theorem block61 : block 61 := by decide +kernel
private theorem block62 : block 62 := by decide +kernel
private theorem block63 : block 63 := by decide +kernel
private theorem block64 : block 64 := by decide +kernel
private theorem block65 : block 65 := by decide +kernel
private theorem block66 : block 66 := by decide +kernel
private theorem block67 : block 67 := by decide +kernel
private theorem block68 : block 68 := by decide +kernel
private theorem block69 : block 69 := by decide +kernel
private theorem block70 : block 70 := by decide +kernel
private theorem block71 : block 71 := by decide +kernel
private theorem block72 : block 72 := by decide +kernel
private theorem block73 : block 73 := by decide +kernel
private theorem block74 : block 74 := by decide +kernel
private theorem block75 : block 75 := by decide +kernel
private theorem block76 : block 76 := by decide +kernel
private theorem block77 : block 77 := by decide +kernel
private theorem block78 : block 78 := by decide +kernel
private theorem block79 : block 79 := by decide +kernel
private theorem block80 : block 80 := by decide +kernel
private theorem block81 : block 81 := by decide +kernel
private theorem block82 : block 82 := by decide +kernel
private theorem block83 : block 83 := by decide +kernel

private theorem dual_spec (d : ZMod 588) :
    ∑ j, row (d+j) * dual j = (if d = 0 then 1 else 0) - 131 := by
  have all (i : Fin 84) : block i.val := by
    fin_cases i
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
    · exact block16
    · exact block17
    · exact block18
    · exact block19
    · exact block20
    · exact block21
    · exact block22
    · exact block23
    · exact block24
    · exact block25
    · exact block26
    · exact block27
    · exact block28
    · exact block29
    · exact block30
    · exact block31
    · exact block32
    · exact block33
    · exact block34
    · exact block35
    · exact block36
    · exact block37
    · exact block38
    · exact block39
    · exact block40
    · exact block41
    · exact block42
    · exact block43
    · exact block44
    · exact block45
    · exact block46
    · exact block47
    · exact block48
    · exact block49
    · exact block50
    · exact block51
    · exact block52
    · exact block53
    · exact block54
    · exact block55
    · exact block56
    · exact block57
    · exact block58
    · exact block59
    · exact block60
    · exact block61
    · exact block62
    · exact block63
    · exact block64
    · exact block65
    · exact block66
    · exact block67
    · exact block68
    · exact block69
    · exact block70
    · exact block71
    · exact block72
    · exact block73
    · exact block74
    · exact block75
    · exact block76
    · exact block77
    · exact block78
    · exact block79
    · exact block80
    · exact block81
    · exact block82
    · exact block83

  have lt := d.val_lt
  have eq := all ⟨d.val / 7, by omega⟩ ⟨d.val % 7, by omega⟩
  change dualEq ((d.val / 7 * 7 + d.val % 7 : ℕ) : ZMod 588) at eq
  rw [show d.val / 7 * 7 + d.val % 7 = d.val by omega, ZMod.natCast_zmod_val] at eq
  exact eq

private theorem shifted (i k : ZMod 588) :
    ∑ j, row (i+j) * dual (j+k) = (if i = k then 1 else 0) - 131 := by
  have eq := dual_spec (i-k)
  simp only [sub_eq_zero] at eq
  rw [← eq]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change row (i+j) * dual (j+k) = row (i-k+(j+k)) * dual (j+k)
  rw [show i-k+(j+k) = i+j by abel]

/-- Summing against a translated dual vector recovers one coordinate modulo
the constant vector. Thus the 588 logarithms have at least rank 587. -/
theorem constant_of_kernel (e : ZMod 588 → ZMod 197)
    (h : ∀ j, ∑ i, e i * log197 (residue (i+j)) = 0) : ∀ i, e i = e 0 := by
  simp_rw [row_spec] at h
  have recover (k : ZMod 588) : e k = (∑ i, e i) * 131 := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i, e i * ((if i = k then 1 else 0) - 131) := by
        simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ i, e i * (∑ j, row (i+j) * dual (j+k)) := by simp_rw [shifted]
      _ = ∑ j, (∑ i, e i * row (i+j)) * dual (j+k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [h]
  exact fun i => (recover i).trans (recover 0).symm

theorem kernel_iff (e : ZMod 588 → ZMod 197) :
    (∀ j, ∑ i, e i * log197 (residue (i+j)) = 0) ↔ ∀ i, e i = e 0 := by
  refine ⟨constant_of_kernel e, ?_⟩
  intro h j
  have hz : ∑ i, row i = 0 := by decide +kernel
  calc
    _ = ∑ i, e 0 * row (i+j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h i, row_spec]
    _ = e 0 * ∑ i, row i := by
      rw [← Finset.mul_sum]
      exact congrArg (e 0 * ·) (Fintype.sum_equiv (Equiv.addRight j) _ _ (fun _ => rfl))
    _ = 0 := by rw [hz, mul_zero]

#print axioms log_spec
#print axioms log_prod
#print axioms constant_of_kernel
#print axioms kernel_iff

end Proofs.Beal.VariableR1379OrbitMatrix
