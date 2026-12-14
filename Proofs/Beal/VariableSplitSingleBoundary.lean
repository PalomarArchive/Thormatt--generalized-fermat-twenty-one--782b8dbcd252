module

public import Proofs.Beal.VariableSplitUnitTable
import Mathlib.Tactic

/-! # Free exterior coordinates of the (7,7,29) unit certificate

Each term consists of an odd index, an even index and the second
exponent divided by the first, up to sign. The first exponent
contributes its nineteenth power. This module checks the entire
normalized array. The passage to cyclotomic units is separate.
-/

@[expose] public section
namespace Proofs.Beal.VariableSplitSingleBoundary
open VariableSplitUnitTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

abbrev Row := ℕ × ℕ × ℕ × ℕ
abbrev Atom := ℕ × ℕ

def rows : List Row :=
[ (1, 1, 0, 14),
  (1, 2, 0, 17),
  (1, 3, 0, 27),
  (1, 4, 0, 12),
  (1, 5, 0, 20),
  (2, 1, 0, 28),
  (2, 2, 0, 10),
  (2, 4, 0, 6),
  (2, 6, 0, 24),
  (3, 1, 0, 18),
  (3, 2, 0, 22),
  (3, 3, 0, 7),
  (3, 5, 0, 16),
  (3, 6, 0, 8),
  (1, 1, 1, 28),
  (1, 2, 1, 6),
  (1, 3, 1, 25),
  (1, 4, 1, 18),
  (1, 5, 1, 14),
  (2, 2, 1, 20),
  (2, 3, 1, 20),
  (2, 4, 1, 3),
  (3, 3, 1, 22),
  (1, 1, 2, 14),
  (1, 2, 2, 9),
  (1, 3, 2, 14),
  (1, 4, 2, 10),
  (1, 5, 2, 12),
  (2, 1, 2, 1),
  (2, 2, 2, 0),
  (2, 3, 2, 7),
  (2, 4, 2, 11),
  (2, 6, 2, 18),
  (3, 1, 2, 26),
  (3, 2, 2, 21),
  (3, 3, 2, 4),
  (3, 5, 2, 16),
  (3, 6, 2, 24),
  (1, 1, 3, 9),
  (1, 2, 3, 21),
  (1, 3, 3, 21),
  (1, 4, 3, 6),
  (1, 5, 3, 8),
  (2, 1, 3, 16),
  (2, 2, 3, 9),
  (2, 3, 3, 26),
  (2, 4, 3, 9),
  (2, 6, 3, 1),
  (3, 1, 3, 27),
  (3, 2, 3, 20),
  (3, 3, 3, 19),
  (3, 5, 3, 8),
  (3, 6, 3, 26),
  (1, 1, 4, 3),
  (1, 2, 4, 4),
  (1, 3, 4, 11),
  (1, 4, 4, 14),
  (1, 5, 4, 6),
  (2, 1, 4, 14),
  (2, 2, 4, 24),
  (2, 3, 4, 10),
  (2, 4, 4, 24),
  (2, 6, 4, 23),
  (3, 1, 4, 1),
  (3, 2, 4, 15),
  (3, 3, 4, 0),
  (3, 5, 4, 8),
  (3, 6, 4, 1),
  (1, 1, 5, 2),
  (1, 2, 5, 21),
  (1, 3, 5, 27),
  (1, 4, 5, 14),
  (1, 5, 5, 26),
  (2, 1, 5, 11),
  (2, 2, 5, 5),
  (2, 3, 5, 12),
  (2, 4, 5, 9),
  (2, 6, 5, 18),
  (3, 1, 5, 26),
  (3, 2, 5, 3),
  (3, 3, 5, 16),
  (3, 5, 5, 14),
  (3, 6, 5, 25),
  (1, 1, 6, 16),
  (1, 2, 6, 12),
  (1, 3, 6, 19),
  (1, 4, 6, 5),
  (1, 5, 6, 11),
  (2, 1, 6, 20),
  (2, 2, 6, 9),
  (2, 3, 6, 0),
  (2, 4, 6, 2),
  (2, 6, 6, 4),
  (3, 1, 6, 13),
  (3, 2, 6, 13),
  (3, 3, 6, 20),
  (3, 5, 6, 1),
  (3, 6, 6, 17),
  (1, 1, 7, 1),
  (1, 2, 7, 2),
  (1, 3, 7, 4),
  (1, 4, 7, 12),
  (1, 5, 7, 22),
  (2, 1, 7, 25),
  (2, 2, 7, 13),
  (2, 3, 7, 1),
  (2, 4, 7, 21),
  (2, 6, 7, 27),
  (3, 1, 7, 17),
  (3, 2, 7, 19),
  (3, 3, 7, 6),
  (3, 5, 7, 9),
  (3, 6, 7, 27),
  (1, 1, 8, 22),
  (1, 2, 8, 0),
  (1, 3, 8, 2),
  (1, 4, 8, 26),
  (1, 5, 8, 8),
  (2, 1, 8, 5),
  (2, 2, 8, 22),
  (2, 3, 8, 27),
  (2, 4, 8, 12),
  (2, 6, 8, 22),
  (3, 1, 8, 16),
  (3, 2, 8, 26),
  (3, 3, 8, 27),
  (3, 5, 8, 0),
  (3, 6, 8, 26),
  (1, 1, 9, 15),
  (1, 2, 9, 21) ]

private def quotient : List Entry :=
[ (232, 6),
  (233, 4),
  (234, 7),
  (235, 7),
  (236, 6),
  (237, 10),
  (238, 10),
  (239, 6),
  (240, 7),
  (241, 6),
  (242, 9),
  (243, 6),
  (244, 8),
  (245, 7),
  (246, 6),
  (261, 6),
  (262, 5),
  (263, 9),
  (264, 7),
  (265, 8),
  (266, 11),
  (267, 10),
  (268, 8),
  (269, 6),
  (270, 6),
  (271, 8),
  (272, 9),
  (273, 8),
  (274, 5),
  (275, 8),
  (290, 4),
  (291, 4),
  (292, 6),
  (293, 7),
  (294, 6),
  (295, 9),
  (296, 14),
  (297, 8),
  (298, 8),
  (299, 5),
  (300, 11),
  (301, 8),
  (302, 9),
  (303, 6),
  (304, 9),
  (435, 4),
  (436, 4),
  (437, 5),
  (438, 8),
  (439, 7),
  (440, 12),
  (441, 14),
  (442, 7),
  (443, 9),
  (444, 5),
  (445, 6),
  (446, 7),
  (447, 10),
  (448, 6),
  (449, 7),
  (464, 5),
  (465, 2),
  (466, 4),
  (467, 7),
  (468, 6),
  (469, 8),
  (470, 9),
  (471, 7),
  (472, 7),
  (473, 5),
  (474, 6),
  (475, 6),
  (476, 10),
  (477, 5),
  (478, 7),
  (493, 5),
  (494, 4),
  (495, 6),
  (496, 5),
  (497, 7),
  (498, 12),
  (499, 9),
  (500, 10),
  (501, 8),
  (502, 6),
  (503, 6),
  (504, 6),
  (505, 8),
  (506, 5),
  (507, 6),
  (638, 4),
  (639, 5),
  (640, 8),
  (641, 7),
  (642, 8),
  (643, 11),
  (644, 12),
  (645, 8),
  (646, 4),
  (647, 6),
  (648, 6),
  (649, 7),
  (650, 9),
  (651, 5),
  (652, 7),
  (667, 6),
  (668, 3),
  (669, 6),
  (670, 7),
  (671, 10),
  (672, 12),
  (673, 12),
  (674, 6),
  (675, 7),
  (676, 7),
  (677, 9),
  (678, 6),
  (679, 8),
  (680, 8),
  (681, 9),
  (696, 6),
  (697, 4),
  (698, 5),
  (699, 7),
  (700, 6),
  (701, 9),
  (702, 8),
  (703, 6),
  (704, 6),
  (705, 4),
  (706, 7),
  (707, 4),
  (708, 8),
  (709, 5),
  (710, 6) ]

def small (n k : ℕ) := min (k%n) (n-k%n)

def idx (i j k : ℕ) := (i*7+j)*29+k

def entry (c : ℕ) (x y : Atom) : Entry :=
  let a := x.2%29
  (idx (small 7 x.1) (small 7 y.1) (small 29 (y.2 * a^27)),
   c * (if x.1%7 ≤ 3 then 1 else 28) * a^19 % 29)

def edge (c : ℕ) (x y : Atom) : List Entry :=
  [entry c x y,entry (28*c) y x]

def terms (r : Row) : List Entry :=
  let (i,j,b,c) := r
  let x := (i,1)
  let y := (j,b)
  let y' := (2*j,2*b)
  let z := (i+j,b+1)
  let z' := (2*(i+j),2*(b+1))
  edge c x y' ++ edge (28*c) x y ++
    edge c y' z' ++ edge (28*c) y' z ++ edge (28*c) y z' ++ edge c y z ++
    edge c z' x ++ edge (28*c) z x

def column (i c : ℕ) : List Entry :=
  [(idx i 1 0,c*23%29),(idx i 2 0,c*2%29),(idx i 3 0,c*4%29)]

def target : List Entry := column 1 2 ++ column 2 2 ++ column 3 27

def total : List Entry := rows.flatMap terms ++ target

def good (r : Row) : Prop :=
  ¬(7 ∣ r.1) ∧ ¬(7 ∣ r.2.1) ∧ ¬(7 ∣ r.1 + r.2.1) ∧ r.2.2.1 < 28

instance (r : Row) : Decidable (good r) := by unfold good; infer_instance

theorem valid : rows.length = 130 ∧ ∀ r ∈ rows, good r := by decide +kernel

private theorem packed : code total = code (times29 quotient) := by decide +kernel

theorem relation (f : ℕ → ZMod 29) : eval f (rows.flatMap terms) + eval f target = 0 := by
  rw [←append]
  exact checked 725 total quotient (by decide +kernel) (by decide +kernel) packed
    (by decide +kernel) (by decide +kernel) f

#print axioms valid
#print axioms relation
end Proofs.Beal.VariableSplitSingleBoundary
