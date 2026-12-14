module

public import Proofs.Beal.VariableSplitResidue
public import Proofs.Beal.VariableFoldedMatrix
public import Proofs.Beal.VariableAwaySlope
public import Proofs.Beal.VariableSeventeen
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Local split certificates for (7,7,197)

Evaluating the normalized cross polynomial at three seventh roots
modulo 197² restricts the slope to 0 or ±1. All 98 odd layers have
explicit inverse matrices. At each of the three disks the shift is
invertible and the resultant is nonzero at some primitive root.
-/

@[expose] public section
namespace Proofs.Beal.VariableR1379Split
open VariableCusp VariableLocalRank Polynomial
open VariableSeventeen (digits inverses matrix)

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 197) := ⟨by decide⟩
scoped instance : Fact (Odd 197) := ⟨by decide⟩

theorem order : orderOf (197 : ZMod 7) = 1 := by
  rw [orderOf_eq_one_iff]
  decide

private abbrev L := ZMod (197^2)

-- For t ≡ a mod 197 the two 197th powers in each root test depend only
-- on a. Rearrange the result as coeff r a * t = target r a.
private def u (r a : L) : L := (((1+a*r).val^197 : ℕ) : L)
private def v (r a : L) : L := (((a+r).val^197 : ℕ) : L)
private def coeff (r a : L) : L := u r a - r*v r a
private def target (r a : L) : L := v r a - r*u r a

open VariableSlope (red)

private theorem necessary {t a : L} (ha : red 197 t = red 197 a)
    (hd : cyclotomic 7 L ∣ VariableSlope.crossDifference 197 1 t)
    (r : L) (hr : ∑ i ∈ Finset.range 7, r^i = 0) (hf : r^197 = r) :
    coeff r a * t = target r a := by
  have h : eval r (VariableSlope.crossDifference 197 1 t) = 0 := by
    obtain ⟨g,hg⟩ := hd
    rw [hg,eval_mul,cyclotomic_prime]
    simp only [eval_finsetSum,eval_pow,eval_X,hr,zero_mul]
  have h₁ : (1+t*r)^197 = u r a := by
    rw [u,Nat.cast_pow,ZMod.natCast_zmod_val]
    apply VariableSlope.pow_eq (q:=197)
    rw [map_add,map_mul,ha,map_add,map_mul]
  have h₂ : (t+r)^197 = v r a := by
    rw [v,Nat.cast_pow,ZMod.natCast_zmod_val]
    apply VariableSlope.pow_eq (q:=197)
    rw [map_add,ha,map_add]
  simp only [VariableSlope.crossDifference,eval_sub,eval_mul,eval_add,eval_pow,eval_C,eval_X,
    hf,one_mul,h₁,h₂] at h
  unfold coeff target
  linear_combination h

private abbrev Valid (a : L) : Prop :=
  coeff 7522 a * target 35771 a = coeff 35771 a * target 7522 a →
  coeff 7522 a * target 6665 a = coeff 6665 a * target 7522 a →
  red 197 (coeff 7522 a) ≠ 0 ∧
    (target 7522 a = 0 ∨ target 7522 a = coeff 7522 a ∨ coeff 7522 a + target 7522 a = 0)

private theorem residues : ∀ i : Fin 197, Valid (i.val : L) := by decide +kernel

theorem slope : VariableAwaySlope.Sound 7 197 := by
  refine VariableAwaySlope.sound (p:=7) (q:=197) ?_ (by decide)
  intro t hd _
  let a : L := ((red 197 t).val : L)
  have ha : red 197 t = red 197 a := by simp only [a,map_natCast,ZMod.natCast_zmod_val]
  have h₁ := necessary ha hd 7522 (by decide +kernel) (by decide)
  have h₂ := necessary ha hd 35771 (by decide +kernel) (by decide)
  have h₃ := necessary ha hd 6665 (by decide +kernel) (by decide)
  have check : Valid a := residues ⟨(red 197 t).val,(red 197 t).val_lt⟩
  obtain ⟨hu, ht⟩ := check (by rw [← h₁,← h₂,mul_left_comm]) (by rw [← h₁,← h₃,mul_left_comm])
  have unit := VariableSlope.unit hu
  rw [← h₁] at ht
  rcases ht with h|h|h
  · exact .inl (unit.mul_right_inj.mp (by rw [h,mul_zero]))
  · exact .inr (.inl (unit.mul_right_inj.mp (by rw [h,mul_one])))
  · exact .inr (.inr (unit.mul_right_inj.mp (by rw [mul_add,mul_one,h,mul_zero])))

theorem scalar : VariableSlope.ScalarTests 7 197 :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def real : VariableFoldedMatrix.Certificate 7 197 where
  d := digits 1909548748823191128444934833341612468399038768441179801 1909548748823191128444934833341612468399038768441179800
    38879900935186554450643296617097165454531560554087996420074923401254290038345348572510886562470978030939159709914389374749025810020010843853298548708901275216082081903465370851045889021054850570340383160444605966079856717143796180294331068460967942111117363461117403164737723085096906528856313479115564937723118802605450726792
  inv := inverses 39
  dual := matrix 1228016602
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel
  dual_eq := by decide +kernel

theorem layers (m : ℕ) (hm : Odd m) (bnd : m+2 ≤ 197) :
    Nonempty (Layer 7 197 m) := by
  obtain ⟨j,rfl⟩ := hm
  have hj : j ≤ 97 := by omega
  interval_cases j
  · apply packed 7 197 1 3365531417107163 274 445751097752022822931 <;> decide +kernel
  · apply packed 7 197 3 4876289661773799 274 420942697134046929752 <;> decide +kernel
  · apply packed 7 197 5 11020773225335443 274 394716366182325366257 <;> decide +kernel
  · apply packed 7 197 7 6131901896029003 274 272976714364598128044 <;> decide +kernel
  · apply packed 7 197 9 5807066676087491 274 439887441411323020393 <;> decide +kernel
  · apply packed 7 197 11 3853442857579395 274 75118686511547026888 <;> decide +kernel
  · apply packed 7 197 13 9839392254964303 274 151628395679306192344 <;> decide +kernel
  · apply packed 7 197 15 1386531469750255 274 75936955816117824435 <;> decide +kernel
  · apply packed 7 197 17 10837571725117931 274 47846782911389122701 <;> decide +kernel
  · apply packed 7 197 19 9906910102380119 274 81671773567958459660 <;> decide +kernel
  · apply packed 7 197 21 4994463870973503 274 159079475751520390342 <;> decide +kernel
  · apply packed 7 197 23 7560248389951211 274 321741347851081809102 <;> decide +kernel
  · apply packed 7 197 25 10011954180278711 274 93840181088649756034 <;> decide +kernel
  · apply packed 7 197 27 10477766772394967 274 39304069933658196919 <;> decide +kernel
  · apply packed 7 197 29 4321687564862447 274 235211481719560635457 <;> decide +kernel
  · apply packed 7 197 31 583246530585295 274 251897819153915781469 <;> decide +kernel
  · apply packed 7 197 33 2168947853827163 274 60101905201368651193 <;> decide +kernel
  · apply packed 7 197 35 8297968056214287 274 278686974674624354548 <;> decide +kernel
  · apply packed 7 197 37 3688205764386167 274 115197962253411463612 <;> decide +kernel
  · apply packed 7 197 39 5357015637629071 274 50784574195002918011 <;> decide +kernel
  · apply packed 7 197 41 8309232525601731 274 206606189162468464346 <;> decide +kernel
  · apply packed 7 197 43 10405131441703743 274 124055222376943830035 <;> decide +kernel
  · apply packed 7 197 45 5719678300381195 274 240200057530027215570 <;> decide +kernel
  · apply packed 7 197 47 9106727127620923 274 439834507585546146579 <;> decide +kernel
  · apply packed 7 197 49 8777433776584651 274 301618901830601762262 <;> decide +kernel
  · apply packed 7 197 51 1735588956066339 274 41565296704588078210 <;> decide +kernel
  · apply packed 7 197 53 5828693483901319 274 270313226360229985190 <;> decide +kernel
  · apply packed 7 197 55 4292069087926427 274 425309463459171750019 <;> decide +kernel
  · apply packed 7 197 57 1051963278410495 274 393184578706223108786 <;> decide +kernel
  · apply packed 7 197 59 8231981714394231 274 315887032514963398705 <;> decide +kernel
  · apply packed 7 197 61 2510812383022135 274 420036655290103434399 <;> decide +kernel
  · apply packed 7 197 63 3762870107991571 274 62967022887473724380 <;> decide +kernel
  · apply packed 7 197 65 5935994353273071 274 255729961045691011216 <;> decide +kernel
  · apply packed 7 197 67 5693256185310179 274 336225325635778793421 <;> decide +kernel
  · apply packed 7 197 69 11418483542510635 274 88725880358022400606 <;> decide +kernel
  · apply packed 7 197 71 2387766443416735 274 242783528088490843961 <;> decide +kernel
  · apply packed 7 197 73 8206277400341639 274 5099378035582326102 <;> decide +kernel
  · apply packed 7 197 75 6365633884609331 274 191627066490890217715 <;> decide +kernel
  · apply packed 7 197 77 10368135685387763 274 365805808731072432258 <;> decide +kernel
  · apply packed 7 197 79 451384735435175 274 400385560149175687411 <;> decide +kernel
  · apply packed 7 197 81 822037568854995 274 14746590123363834364 <;> decide +kernel
  · apply packed 7 197 83 10281511556379675 274 378546323370591621883 <;> decide +kernel
  · apply packed 7 197 85 1928307621816243 274 5339430382309764261 <;> decide +kernel
  · apply packed 7 197 87 11090153745323887 274 295195534589605696766 <;> decide +kernel
  · apply packed 7 197 89 10082502056824543 274 254346047245622760532 <;> decide +kernel
  · apply packed 7 197 91 9796791997506251 274 324810973895370338973 <;> decide +kernel
  · apply packed 7 197 93 4821326516699059 274 29460221778330250299 <;> decide +kernel
  · apply packed 7 197 95 6831849578978203 274 378107285021818789396 <;> decide +kernel
  · apply packed 7 197 97 2342927384047995 274 185796838901284086633 <;> decide +kernel
  · apply packed 7 197 99 237367431823286 274 117460657735281087128 <;> decide +kernel
  · apply packed 7 197 101 2530616977615863 274 339833982833630302917 <;> decide +kernel
  · apply packed 7 197 103 2578078476027855 274 86880602909787465610 <;> decide +kernel
  · apply packed 7 197 105 5915908034407087 274 21353785975810073211 <;> decide +kernel
  · apply packed 7 197 107 2446110280221891 274 188310220496791226412 <;> decide +kernel
  · apply packed 7 197 109 4489433204016155 274 225171467490196231171 <;> decide +kernel
  · apply packed 7 197 111 5645923564912039 274 409988298482894949880 <;> decide +kernel
  · apply packed 7 197 113 11293443062939103 274 424616272841948241208 <;> decide +kernel
  · apply packed 7 197 115 2906405276189775 274 303094583066803441194 <;> decide +kernel
  · apply packed 7 197 117 5678892763754927 274 72702242214681207989 <;> decide +kernel
  · apply packed 7 197 119 1898289039613823 274 433043424376216776282 <;> decide +kernel
  · apply packed 7 197 121 1223531672368043 274 31055341555168895018 <;> decide +kernel
  · apply packed 7 197 123 6140235236831559 274 410059033381963212266 <;> decide +kernel
  · apply packed 7 197 125 10284059063122351 274 415680522728884060646 <;> decide +kernel
  · apply packed 7 197 127 9912667457425771 274 290891924615100069004 <;> decide +kernel
  · apply packed 7 197 129 383730525146531 274 356960768579260433952 <;> decide +kernel
  · apply packed 7 197 131 1245257388372175 274 433352214178139058991 <;> decide +kernel
  · apply packed 7 197 133 1640423203397471 274 79424117984319647814 <;> decide +kernel
  · apply packed 7 197 135 2011654462724931 274 242124118413280200345 <;> decide +kernel
  · apply packed 7 197 137 992874675317535 274 276251084051512922980 <;> decide +kernel
  · apply packed 7 197 139 5593746186984147 274 296319832516527430049 <;> decide +kernel
  · apply packed 7 197 141 1728667241449515 274 189216321089172311454 <;> decide +kernel
  · apply packed 7 197 143 3501174016860663 274 183337918297234071367 <;> decide +kernel
  · apply packed 7 197 145 9488386674361871 274 1672023557057082955 <;> decide +kernel
  · apply packed 7 197 147 700311832065387 274 15002916084005329181 <;> decide +kernel
  · apply packed 7 197 149 1217161418428091 274 74326032116164127765 <;> decide +kernel
  · apply packed 7 197 151 3801500758321199 274 80309832275453685163 <;> decide +kernel
  · apply packed 7 197 153 6671040647017575 274 352094510279574427192 <;> decide +kernel
  · apply packed 7 197 155 5938723177681815 274 85575942825935063432 <;> decide +kernel
  · apply packed 7 197 157 9070793840989947 274 121003632402701679082 <;> decide +kernel
  · apply packed 7 197 159 8112103672891347 274 322981030382749738416 <;> decide +kernel
  · apply packed 7 197 161 10916279109620615 274 91514857992099247214 <;> decide +kernel
  · apply packed 7 197 163 2311171995048843 274 17545966527595768730 <;> decide +kernel
  · apply packed 7 197 165 7585317320106319 274 240926970643536975872 <;> decide +kernel
  · apply packed 7 197 167 6499990739281959 274 239234678280609570302 <;> decide +kernel
  · apply packed 7 197 169 3767287772165851 274 264056121645133800049 <;> decide +kernel
  · apply packed 7 197 171 2447499413759263 274 9754195664453924466 <;> decide +kernel
  · apply packed 7 197 173 10706184967496175 274 277060188306122647828 <;> decide +kernel
  · apply packed 7 197 175 6312716228266395 274 41560479332705723712 <;> decide +kernel
  · apply packed 7 197 177 8198309707109175 274 11383037934574189086 <;> decide +kernel
  · apply packed 7 197 179 8018252129104451 274 89864395703542551432 <;> decide +kernel
  · apply packed 7 197 181 624790327582515 274 113712058495372097579 <;> decide +kernel
  · apply packed 7 197 183 3634414471348139 274 1181226351259170434 <;> decide +kernel
  · apply packed 7 197 185 3202053592816935 274 242943739231621905134 <;> decide +kernel
  · apply packed 7 197 187 6886373657965735 274 25285743839668518599 <;> decide +kernel
  · apply packed 7 197 189 663893018454291 274 5331910582298284069 <;> decide +kernel
  · apply packed 7 197 191 2067046192041687 274 5761020148416746310 <;> decide +kernel
  · apply packed 7 197 193 5317587766146295 274 115761021820659602023 <;> decide +kernel
  · apply packed 7 197 195 5261954787084327 274 73650407875183361575 <;> decide +kernel

def data : Branch → VariableAwayResidue.Cert
  | .axis =>
    ⟨[25709,12609,29846,16450,34968,21572],
     [25709,12609,29846,16450,34968,21572],
     [133,0,19,52,52,19],
     [113,0,56,84,84,56],
     [52,0,105,63,63,105]⟩
  | .unramified =>
    ⟨[6679,13358,26210,253,13105,25957],
     [6679,13358,26210,253,13105,25957],
     [8,0,80,10,10,80],
     [113,0,56,84,84,56],
     [118,0,51,112,112,51]⟩
  | .ramified =>
    ⟨[36108,33407,11202,27806,5601,22205],
     [36108,33407,11202,27806,5601,22205],
     [182,0,80,10,10,80],
     [113,0,56,84,84,56],
     [126,0,134,38,38,134]⟩

theorem lift (br : Branch) : (data br).liftCheck 7 197 br := by
  cases br <;> decide +kernel

theorem residue (br : Branch) : VariableSomeResidue.check (data br) 7 197 br := by
  cases br <;> decide +kernel

theorem shift (br : Branch) : VariableSplitResidue.shiftCheck (data br) 7 197 := by
  cases br <;> decide +kernel

#print axioms order
#print axioms slope
#print axioms scalar
#print axioms real
#print axioms layers
#print axioms lift
#print axioms residue
#print axioms shift

end Proofs.Beal.VariableR1379Split
