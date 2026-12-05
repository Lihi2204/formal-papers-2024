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

public import Papers.arxiv_2410_15329.CertXYPart29

/-!
# Auxiliary Certificate Subtrees (Part 30) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1089 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨8, 0, (-2)⟩), (6, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-7), 1, 0⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1096 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨10, 0, (-2)⟩), (2, .pos ⟨(-7), 1, 0⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1100 : List (ℕ × LinAtom) :=
  [(7, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-7), 1, 0⟩), (1, .pos ⟨7, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1111 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-7), 1, 0⟩), (1, .nonneg ⟨0, (-9), 7⟩),
    (7, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1117 : List (ℕ × LinAtom) :=
  [
    (6, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-7), 1, 0⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (1, .nonneg ⟨5, (-5), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1119 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 1, 0⟩), (1, .pos ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1120 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨9, (-3), 1⟩), (2, .pos ⟨(-7), 1, 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1121 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1123 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨6, 0, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1124 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 1, 0⟩), (1, .pos ⟨5, 0, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1170 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-4), 0, 1⟩), (1, .pos ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1171 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩), (2, .nonneg ⟨(-5), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1172 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), 0, 1⟩),
    (1, .pos ⟨7, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1173 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩), (2, .nonneg ⟨(-4), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1174 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩), (2, .pos ⟨(-7), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1175 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-4), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1176 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩), (2, .pos ⟨(-5), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1177 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩), (2, .pos ⟨(-6), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1178 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨7, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1179 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨(-4), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1180 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨7, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1181 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-9), (-1), 3⟩), (3, .pos ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1182 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨7, (-1), (-1)⟩),
    (1, .nonneg ⟨(-6), (-1), 2⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1183 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1184 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1185 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1186 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1187 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-9), (-1), 3⟩), (2, .nonneg ⟨3, (-1), 0⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1188 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-6), (-1), 2⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (2, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n89_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk86, xy_fk88, xy_fk13, xy_fk154
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1087, xy_fk86, xy_fk42, xy_fk1088, xy_fk1089
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk1090, xy_fk6, xy_fk157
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
            xy_fk372, xy_fk37, xy_fk86, xy_fk1090, xy_fk6, xy_fk157
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk1094, xy_fk86, xy_fk901, xy_fk1095, xy_fk1096
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk86, xy_fk42, xy_fk1088, xy_fk1089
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
            xy_fk4, xy_fk41, xy_fk86, xy_fk1099, xy_fk41, xy_fk1100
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
        xy_eP 0 [xy_fk1105], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk165],
        xy_eP 0 [xy_fk1092], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk1092], xy_eP 0 [xy_fk1106], xy_eP 0 [xy_fk1107],
        xy_eP 0 [xy_fk1108], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk1109], xy_eP 0 [xy_fk1109], xy_eP 0 [xy_fk1092],
        xy_eP 0 [xy_fk1106], xy_eP 0 [xy_fk1110], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk1106], xy_eP 0 [xy_fk1111], xy_eP 0 [xy_fk1112],
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk1097], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk1113],
        xy_eP 0 [xy_fk1114], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk1115], xy_eP 0 [xy_fk1115],
        xy_eP 0 [xy_fk1101], xy_eP 0 [xy_fk1101], xy_eP 0 [xy_fk170],
        xy_eP 0 [xy_fk1116], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1116], xy_eP 0 [xy_fk1117], xy_eP 0 [xy_fk1107],
        xy_eP 0 [xy_fk1118], xy_eP 0 [xy_fk1119], xy_eP 0 [xy_fk1119],
        xy_eP 0 [xy_fk173], xy_eP 0 [xy_fk1120], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk1121],
        xy_eP 0 [xy_fk1121], xy_eP 0 [xy_fk175], xy_eP 0 [xy_fk175],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk1122], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1123], xy_eP 0 [xy_fk1123], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk176],
        xy_eP 0 [xy_fk176], xy_eP 0 [xy_fk170], xy_eP 0 [xy_fk1116],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk901],
        xy_eP 0 [xy_fk1124], xy_eP 0 [xy_fk1124], xy_eP 0 [xy_fk177],
        xy_eP 0 [xy_fk177], xy_eP 0 [xy_fk1082], xy_eP 0 [xy_fk1082],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1125], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk179], xy_eP 0 [xy_fk179], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1102], xy_eP 0 [xy_fk1102], xy_eP 0 [xy_fk1126],
        xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n89 : BndCert :=
  (.branch (.pos ⟨(-7), 1, 0⟩)
  xy_n89_leaf1
  xy_n88)

/-- Defining equation for `xy_n89`. -/
lemma xy_n89_def : xy_n89 =
  (.branch (.pos ⟨(-7), 1, 0⟩)
  xy_n89_leaf1
  xy_n88) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n90_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk1170, xy_fk87, xy_fk74, xy_fk1130
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1087, xy_fk1171, xy_fk9, xy_fk1087, xy_fk327
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk372, xy_fk37, xy_fk1172, xy_fk372, xy_fk28, xy_fk1136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk1094, xy_fk1173, xy_fk40, xy_fk1094, xy_fk1138
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_eP 0 [xy_fk1174], xy_eP 0 [xy_fk1174], xy_eP 0 [xy_fk1175],
        xy_eP 0 [xy_fk1175], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk340],
        xy_eP 0 [xy_fk1009], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1176], xy_eP 0 [xy_fk1176], xy_eP 0 [xy_fk605],
        xy_eP 0 [xy_fk605], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1116], xy_eP 0 [xy_fk1177],
        xy_eP 0 [xy_fk1177], xy_eP 0 [xy_fk1178], xy_eP 0 [xy_fk1178],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1145], xy_eP 0 [xy_fk1081],
        xy_eP 0 [xy_fk1082], xy_eP 0 [xy_fk1082], xy_eP 0 [xy_fk1179],
        xy_eP 0 [xy_fk1179], xy_eP 0 [xy_fk1180], xy_eP 0 [xy_fk1180],
        xy_eN (-1), xy_eP 0 [xy_fk1181], xy_eN (-1), xy_eP 0 [xy_fk1182],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk1102], xy_eP 0 [xy_fk1102],
        xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n90 : BndCert :=
  (.branch (.nonneg ⟨(-7), 1, 1⟩)
  xy_n89
  xy_n90_leaf2)

/-- Defining equation for `xy_n90`. -/
lemma xy_n90_def : xy_n90 =
  (.branch (.nonneg ⟨(-7), 1, 1⟩)
  xy_n89
  xy_n90_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n91_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk1087, xy_fk241, xy_fk9, xy_fk1087, xy_fk327
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk372, xy_fk37, xy_fk1183, xy_fk372, xy_fk28, xy_fk1136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk1094, xy_fk257, xy_fk40, xy_fk1094, xy_fk1138
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_eP 0 [xy_fk1118], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk340],
        xy_eP 0 [xy_fk1009], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk269], xy_eP 0 [xy_fk269], xy_eP 0 [xy_fk1184],
        xy_eP 0 [xy_fk1184], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72],
        xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk72], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48], xy_eP 0 [xy_fk48],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1116], xy_eP 0 [xy_fk271],
        xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk1185], xy_eP 0 [xy_fk1185],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1145], xy_eP 0 [xy_fk1081],
        xy_eP 0 [xy_fk1082], xy_eP 0 [xy_fk1082], xy_eP 0 [xy_fk274],
        xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk1186], xy_eP 0 [xy_fk1186],
        xy_eN (-1), xy_eP 0 [xy_fk1187], xy_eN (-1), xy_eP 0 [xy_fk1188],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk1102], xy_eP 0 [xy_fk1102],
        xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1126], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127],
        xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127], xy_eP 0 [xy_fk1127]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n91 : BndCert :=
  (.branch (.pos ⟨(-3), 1, 0⟩)
  xy_n90
  xy_n91_leaf2)

/-- Defining equation for `xy_n91`. -/
lemma xy_n91_def : xy_n91 =
  (.branch (.pos ⟨(-3), 1, 0⟩)
  xy_n90
  xy_n91_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n92 : BndCert :=
  (.branch (.pos ⟨3, (-1), 0⟩)
    xy_n86
    xy_n91)

/-- Defining equation for `xy_n92`. -/
lemma xy_n92_def : xy_n92 =
  (.branch (.pos ⟨3, (-1), 0⟩)
    xy_n86
    xy_n91) := rfl

end Papers.arxiv_2410_15329
