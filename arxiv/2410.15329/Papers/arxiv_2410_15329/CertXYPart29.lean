module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15329.CertXYPart28

/-!
# Auxiliary Certificate Subtrees (Part 29) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1087 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨2, 0, (-1)⟩),
    (1, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1088 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨4, 0, (-2)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1090 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨4, (-2), 0⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1091 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨3, (-1), (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1092 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, (-3), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1093 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 1, (-1)⟩), (1, .pos ⟨5, (-3), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1094 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1095 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨6, 0, (-2)⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1097 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-3)⟩), (3, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1098 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1099 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-2), 0⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1101 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-3), 1⟩), (1, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1102 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, 1, (-3)⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1103 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 0, 0⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1104 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1105 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-2), 0⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1106 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1107 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1108 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, (-4), 2⟩), (3, .pos ⟨1, 0, 0⟩), (2, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1109 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-5), 3⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1110 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨2, (-3), 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1112 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-7), 5⟩), (5, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1113 : List (ℕ × LinAtom) :=
  [(6, .pos ⟨1, 1, (-1)⟩), (1, .nonneg ⟨0, (-8), 6⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1114 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-6), 4⟩), (4, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1115 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨4, (-2), 0⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1116 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 1, (-1)⟩), (1, .nonneg ⟨5, (-3), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1118 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨4, (-4), 2⟩), (2, .pos ⟨1, 1, (-1)⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1122 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), (-1), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1125 : List (ℕ × LinAtom) :=
  [(6, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-7), (-1), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1126 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-2)⟩), (2, .pos ⟨1, 0, 0⟩), (2, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1127 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1128 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1129 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-1)⟩), (1, .nonneg ⟨(-4), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1130 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-3)⟩), (5, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩),
    (3, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1131 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1132 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-1)⟩), (1, .nonneg ⟨(-6), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1133 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨10, 0, (-3)⟩), (3, .nonneg ⟨(-7), 1, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1134 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-6), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1135 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨1, 1, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .nonneg ⟨(-5), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1136 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, 0, (-3)⟩), (3, .pos ⟨0, (-1), 1⟩),
    (3, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1137 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-1)⟩), (1, .nonneg ⟨(-4), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1138 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, (-3), 0⟩), (5, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1139 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-1)⟩), (1, .nonneg ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1140 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨(-4), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1141 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1142 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-1)⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1143 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1144 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨1, 1, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1145 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨4, (-3), 0⟩), (5, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1146 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-4), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1147 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1148 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-9), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1149 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (1, .nonneg ⟨(-6), (-1), 2⟩), (2, .pos ⟨1, 1, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1150 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨8, 0, (-2)⟩), (2, .nonneg ⟨(-4), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1151 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-4), 0, 1⟩), (1, .nonneg ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1152 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨10, (-2), 0⟩), (4, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1153 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨8, 0, (-2)⟩), (2, .nonneg ⟨(-7), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1154 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-7), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩), (1, .pos ⟨8, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1155 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-7), 1, 0⟩), (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨10, 0, (-2)⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1156 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-7), 1, 0⟩), (7, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1157 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-7), 1, 0⟩), (7, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1158 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-7), 1, 0⟩), (7, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-9), 7⟩),
    (7, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1159 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-7), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨8, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1160 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-7), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (1, .nonneg ⟨5, (-5), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1161 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨10, (-2), 0⟩), (2, .nonneg ⟨(-7), 1, 0⟩), (4, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1162 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-7), 1, 0⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨9, (-3), 1⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1163 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (1, .nonneg ⟨(-7), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1164 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1165 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨6, 0, (-1)⟩), (1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1166 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨6, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1167 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, 0, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1168 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨4, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1169 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨7, 0, (-1)⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n87_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk1128, xy_fk88, xy_fk34, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk1129, xy_fk87, xy_fk74, xy_fk242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk1129, xy_fk87, xy_fk74, xy_fk1130
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1087, xy_fk1131, xy_fk9, xy_fk1087, xy_fk327
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1087, xy_fk1131, xy_fk9, xy_fk1087, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1087, xy_fk1132, xy_fk0, xy_fk1088, xy_fk242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1087, xy_fk1132, xy_fk0, xy_fk1088, xy_fk1133
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk1091
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1092, xy_fk93, xy_fk1093
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1092, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk372, xy_fk37, xy_fk1134, xy_fk1090, xy_fk37, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk372, xy_fk37, xy_fk1135, xy_fk372, xy_fk28, xy_fk242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk372, xy_fk37, xy_fk1135, xy_fk372, xy_fk28, xy_fk1136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk1094, xy_fk1137, xy_fk40, xy_fk1094, xy_fk1138
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk1094, xy_fk1137, xy_fk40, xy_fk1094, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk1094, xy_fk1139, xy_fk33, xy_fk1095, xy_fk242
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk1091
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk35, xy_fk800, xy_fk1097, xy_fk1098
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk1091
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1101
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk1102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1101
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1103, xy_fk291, xy_fk1104
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk1105], xy_eP 0 [xy_fk772], xy_eN (-1),
        xy_eP 0 [xy_fk1092], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk1092], xy_eP 0 [xy_fk1106], xy_eP 0 [xy_fk1107],
        xy_eP 0 [xy_fk1108], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk1109], xy_eP 0 [xy_fk1109], xy_eP 0 [xy_fk1092],
        xy_eP 0 [xy_fk1106], xy_eP 0 [xy_fk1110], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk1106], xy_eN (-1), xy_eP 0 [xy_fk1112],
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk1097], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk1113],
        xy_eP 0 [xy_fk1114], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk1115], xy_eP 0 [xy_fk1115],
        xy_eP 0 [xy_fk1101], xy_eP 0 [xy_fk1101], xy_eN (-1),
        xy_eP 0 [xy_fk1116], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1116], xy_eN (-1), xy_eP 0 [xy_fk1107],
        xy_eP 0 [xy_fk1118], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk152], xy_eP 0 [xy_fk152], xy_eP 0 [xy_fk1140],
        xy_eP 0 [xy_fk1140], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk340],
        xy_eP 0 [xy_fk1009], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1141], xy_eP 0 [xy_fk1141], xy_eP 0 [xy_fk1142],
        xy_eP 0 [xy_fk1142], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1116], xy_eP 0 [xy_fk1143],
        xy_eP 0 [xy_fk1143], xy_eP 0 [xy_fk1144], xy_eP 0 [xy_fk1144],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1145], xy_eP 0 [xy_fk1081],
        xy_eP 0 [xy_fk1082], xy_eP 0 [xy_fk1082], xy_eP 0 [xy_fk1146],
        xy_eP 0 [xy_fk1146], xy_eP 0 [xy_fk1147], xy_eP 0 [xy_fk1147],
        xy_eN (-1), xy_eP 0 [xy_fk1148], xy_eN (-1), xy_eP 0 [xy_fk1149],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk1102], xy_eP 0 [xy_fk1102],
        xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n87_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk1128, xy_fk88, xy_fk34, xy_fk242
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1087, xy_fk86, xy_fk42, xy_fk1088, xy_fk1150
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk1091
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1092, xy_fk93, xy_fk1093
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1092, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk86, xy_fk42, xy_fk1088, xy_fk1150
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk1091
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk35, xy_fk800, xy_fk1097, xy_fk1098
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk1091
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1101
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk1102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1101
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1103, xy_fk291, xy_fk1104
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk1105], xy_eP 0 [xy_fk772], xy_eN (-1),
        xy_eP 0 [xy_fk1092], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk1092], xy_eP 0 [xy_fk1106], xy_eP 0 [xy_fk1107],
        xy_eP 0 [xy_fk1108], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk1109], xy_eP 0 [xy_fk1109], xy_eP 0 [xy_fk1092],
        xy_eP 0 [xy_fk1106], xy_eP 0 [xy_fk1110], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk1106], xy_eN (-1), xy_eP 0 [xy_fk1112],
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk1097], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk1113],
        xy_eP 0 [xy_fk1114], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk1115], xy_eP 0 [xy_fk1115],
        xy_eP 0 [xy_fk1101], xy_eP 0 [xy_fk1101], xy_eN (-1),
        xy_eP 0 [xy_fk1116], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1116], xy_eN (-1), xy_eP 0 [xy_fk1107],
        xy_eP 0 [xy_fk1118], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk152], xy_eP 0 [xy_fk152], xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk1129], xy_eP 0 [xy_fk1129],
        xy_eP 0 [xy_fk340], xy_eP 0 [xy_fk1009], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1122], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1151],
        xy_eN (-1), xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1116], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk901], xy_eP 0 [xy_fk1151], xy_eN (-1),
        xy_eP 0 [xy_fk1145], xy_eP 0 [xy_fk1081], xy_eP 0 [xy_fk1082],
        xy_eP 0 [xy_fk1082], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1125], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1151],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1102], xy_eP 0 [xy_fk1102],
        xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n87 : BndCert :=
  (.branch (.pos ⟨4, 0, (-1)⟩)
  xy_n87_leaf1
  xy_n87_leaf2)

/-- Defining equation for `xy_n87`. -/
lemma xy_n87_def : xy_n87 =
  (.branch (.pos ⟨4, 0, (-1)⟩)
  xy_n87_leaf1
  xy_n87_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n88_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk86, xy_fk88, xy_fk13, xy_fk1152
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1087, xy_fk86, xy_fk42, xy_fk1088, xy_fk1153
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk1090, xy_fk6, xy_fk1154
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk1091
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1092, xy_fk93, xy_fk1093
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1092, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk372, xy_fk37, xy_fk86, xy_fk1090, xy_fk6, xy_fk1154
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk1094, xy_fk86, xy_fk901, xy_fk1095, xy_fk1155
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk86, xy_fk42, xy_fk1088, xy_fk1153
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk1091
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk35, xy_fk800, xy_fk1097, xy_fk1098
          ],
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk1099, xy_fk41, xy_fk1156
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk1091
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1101
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk1102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1101
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1103, xy_fk291, xy_fk1104
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk1105], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk1157],
        xy_eP 0 [xy_fk1092], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk1092], xy_eP 0 [xy_fk1106], xy_eP 0 [xy_fk1107],
        xy_eP 0 [xy_fk1108], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk1109], xy_eP 0 [xy_fk1109], xy_eP 0 [xy_fk1092],
        xy_eP 0 [xy_fk1106], xy_eP 0 [xy_fk1110], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk1106], xy_eP 0 [xy_fk1158], xy_eP 0 [xy_fk1112],
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk1097], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk1113],
        xy_eP 0 [xy_fk1114], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk1115], xy_eP 0 [xy_fk1115],
        xy_eP 0 [xy_fk1101], xy_eP 0 [xy_fk1101], xy_eP 0 [xy_fk1159],
        xy_eP 0 [xy_fk1116], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1116], xy_eP 0 [xy_fk1160], xy_eP 0 [xy_fk1107],
        xy_eP 0 [xy_fk1118], xy_eP 0 [xy_fk1128], xy_eP 0 [xy_fk1128],
        xy_eP 0 [xy_fk1161], xy_eP 0 [xy_fk1162], xy_eP 0 [xy_fk152],
        xy_eP 0 [xy_fk152], xy_eN (-1), xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk1163], xy_eP 0 [xy_fk1163], xy_eP 0 [xy_fk1164],
        xy_eP 0 [xy_fk1164], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1122], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk1165], xy_eP 0 [xy_fk1165],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1166], xy_eP 0 [xy_fk1166], xy_eP 0 [xy_fk1159],
        xy_eP 0 [xy_fk1116], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk901], xy_eP 0 [xy_fk1167], xy_eP 0 [xy_fk1167],
        xy_eP 0 [xy_fk1168], xy_eP 0 [xy_fk1168], xy_eP 0 [xy_fk1082],
        xy_eP 0 [xy_fk1082], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1125], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1169],
        xy_eP 0 [xy_fk1169], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1102], xy_eP 0 [xy_fk1102],
        xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n88 : BndCert :=
  (.branch (.pos ⟨7, (-1), 0⟩)
  xy_n87
  xy_n88_leaf2)

/-- Defining equation for `xy_n88`. -/
lemma xy_n88_def : xy_n88 =
  (.branch (.pos ⟨7, (-1), 0⟩)
  xy_n87
  xy_n88_leaf2) := rfl

end Papers.arxiv_2410_15329
