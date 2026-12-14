module

public import Proofs.Beal.VariableR301Centered
import Mathlib.Tactic

/-! # Shared unit rows for both exceptional weights -/

@[expose] public section
namespace Proofs.Beal.VariableR301CubicData
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

abbrev Seed := ℕ × ℕ × ℕ × ℕ
abbrev Row := ℕ × ℕ × ℕ × ℕ

/-- The two free coefficients use the same ordered pair of indices. -/
def seeds : List Seed :=
  [(1,0,952,325),
   (2,0,1811,754),
   (3,0,1112,902),
   (4,0,64,1381),
   (5,0,1193,1120),
   (1,1,1804,1132),
   (2,1,945,30),
   (3,1,574,1666),
   (1,2,71,1498),
   (2,2,1240,892),
   (3,2,220,158),
   (4,2,805,676),
   (5,2,1358,1407),
   (1,3,1389,337),
   (2,3,739,265),
   (3,3,1197,1844),
   (4,3,1266,372),
   (5,3,1084,1389),
   (1,4,70,1704),
   (2,4,1162,47),
   (3,4,839,1173),
   (4,4,827,1104),
   (5,4,767,1306),
   (1,5,559,1622),
   (2,5,1478,353),
   (3,5,1822,493),
   (4,5,1031,564),
   (5,5,905,864),
   (1,6,1446,330),
   (2,6,503,1313),
   (3,6,271,310),
   (4,6,1505,733),
   (5,6,114,238),
   (1,7,1738,374),
   (2,7,1050,1700),
   (3,7,1072,739),
   (4,7,170,1676),
   (5,7,678,1055),
   (1,8,355,1727),
   (2,8,1669,424),
   (3,8,248,103),
   (4,8,226,403),
   (5,8,739,262),
   (1,9,1324,499),
   (2,9,1646,4),
   (3,9,436,1020),
   (4,9,1331,1024),
   (5,9,1688,465),
   (1,10,1581,1661),
   (2,10,1212,241),
   (3,10,666,32),
   (4,10,1292,553),
   (5,10,1036,1385),
   (1,11,783,262),
   (2,11,692,439),
   (3,11,1706,365),
   (1,12,615,1019),
   (2,12,1,1772),
   (3,12,170,124),
   (4,12,1264,551),
   (5,12,736,194),
   (1,13,759,1005),
   (2,13,1746,1075),
   (3,13,1820,1663),
   (1,14,1042,987)]

def scale (m i c : ℕ) (r : Seed) : Row :=
  (i,i*r.1%7,r.2.1, c*(if m=7 then r.2.2.1 else r.2.2.2)%1849)

def rows (m : ℕ) : List Row :=
  seeds.flatMap fun r => [scale m 1 1 r, scale m 2 1425 r, scale m 4 423 r]

def good (r : Row) : Prop :=
  ¬(7 ∣ r.1) ∧ ¬(7 ∣ r.2.1) ∧ ¬(7 ∣ r.1 + r.2.1) ∧ r.2.2.1 < 42

instance (r : Row) : Decidable (good r) := by unfold good; infer_instance

theorem valid {m : ℕ} (hm : VariableR301Centered.Good m) :
    (rows m).length = 195 ∧ ∀ r ∈ rows m, good r := by
  rcases hm with rfl|rfl <;> decide +kernel

theorem teich : (6^43:ℕ)%1849=1425 ∧ 1425^2%1849=423 ∧ 1425^3%1849=1 := by
  decide +kernel

#print axioms valid
#print axioms teich

end
end Proofs.Beal.VariableR301CubicData
