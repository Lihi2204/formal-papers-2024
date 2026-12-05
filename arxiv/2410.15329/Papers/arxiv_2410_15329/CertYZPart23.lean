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

public import Papers.arxiv_2410_15329.CertYZPart22

/-!
# Auxiliary Certificate Subtrees (Part 23) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1156 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-6), 2⟩), (2, .pos ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1157 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (3, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨0, 5, (-3)⟩),
    (9, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1158 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 11, (-5)⟩), (4, .pos ⟨(-3), 1, 0⟩), (5, .nonneg ⟨1, (-3), 1⟩),
    (7, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1159 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 5, (-3)⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1160 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-2), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1161 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1162 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, (-3), 1⟩), (2, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨3, 5, (-3)⟩),
    (2, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1163 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-5), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1164 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (8, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-9), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1165 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨5, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1166 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (3, .nonneg ⟨1, (-3), 1⟩), (9, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1167 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 11, (-5)⟩), (4, .pos ⟨(-3), 1, 0⟩), (5, .nonneg ⟨1, (-3), 1⟩),
    (7, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1168 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, 5, (-3)⟩), (3, .nonneg ⟨1, (-3), 1⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1169 : List (ℕ × LinAtom) :=
  [(4, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨0, 8, (-4)⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1170 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, (-3), 1⟩), (2, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨3, 5, (-3)⟩),
    (2, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1171 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨5, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1172 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1173 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨4, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1174 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨7, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1175 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1176 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨(-2), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1177 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-3), 1⟩), (5, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨(-3), 2, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1178 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1179 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (8, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-9), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1180 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-6), 2, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩),
    (8, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1181 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨8, 0, (-1)⟩), (3, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1182 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 2, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1183 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨(-5), 3, (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1184 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨(-6), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1185 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨(-3), 2, (-1)⟩), (2, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1186 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .nonneg ⟨(-5), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1187 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1188 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 9, (-7)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩),
    (7, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1189 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1190 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, (-1), 0⟩), (1, .nonneg ⟨(-5), 3, (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1191 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨(-3), 2, (-1)⟩), (2, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1192 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩), (1, .nonneg ⟨(-5), 5, (-3)⟩),
    (3, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1193 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1194 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1195 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨9, 1, (-3)⟩), (3, .pos ⟨(-7), 1, 1⟩), (4, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1196 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨9, 1, (-3)⟩), (3, .pos ⟨(-7), 1, 1⟩), (4, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1197 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-3)⟩), (3, .pos ⟨(-7), 1, 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1198 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨3, (-3), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1199 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩), (3, .pos ⟨(-1), (-1), 1⟩),
    (1, .pos ⟨(-5), 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1200 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨9, 1, (-3)⟩), (3, .pos ⟨(-1), (-1), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1201 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨9, 1, (-3)⟩), (3, .pos ⟨(-1), (-1), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1202 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1203 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨3, (-3), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1204 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), (-1), 1⟩),
    (3, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n93_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk1156, yz_fk1157, yz_fk48, yz_fk1158
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk740, yz_fk60, yz_fk49, yz_fk1159
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk740, yz_fk60, yz_fk49, yz_fk1160
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk1161
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk950, yz_fk760, yz_fk49, yz_fk1162
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk950, yz_fk760, yz_fk49, yz_fk947
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk1163
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk1164
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk962, yz_fk199, yz_fk1165
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk950, yz_fk760, yz_fk49, yz_fk1162
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk950, yz_fk760, yz_fk49, yz_fk947
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk1163
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1166], yz_eP 0 [yz_fk1166],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1167],
        yz_eP 0 [yz_fk1168], yz_eP 0 [yz_fk1169], yz_eP 0 [yz_fk1168],
        yz_eP 0 [yz_fk970], yz_eP 0 [yz_fk947], yz_eP 0 [yz_fk947],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk1170],
        yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1171], yz_eP 0 [yz_fk947],
        yz_eP 0 [yz_fk947], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1172], yz_eP 0 [yz_fk1173],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk1170], yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1171],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk1174], yz_eP 0 [yz_fk1174], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk978], yz_eP 0 [yz_fk1175], yz_eP 0 [yz_fk1176],
        yz_eP 0 [yz_fk1177], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk1176],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1161], yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eN (-1),
        yz_eP 0 [yz_fk1171], yz_eP 0 [yz_fk1175], yz_eP 0 [yz_fk1176],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk983], yz_eP 0 [yz_fk983],
        yz_eN (-1), yz_eP 0 [yz_fk1171], yz_eP 0 [yz_fk1178],
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk1171], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk778], yz_eP 0 [yz_fk1179], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1180], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk1181]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n93 : BndCert :=
  (.branch (.pos ⟨(-1), 3, (-1)⟩)
  yz_n92
  yz_n93_leaf2)

/-- Defining equation for `yz_n93`. -/
lemma yz_n93_def : yz_n93 =
  (.branch (.pos ⟨(-1), 3, (-1)⟩)
  yz_n92
  yz_n93_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n94 : BndCert :=
  (.branch (.pos ⟨3, 1, (-1)⟩)
    yz_n75
    yz_n93)

/-- Defining equation for `yz_n94`. -/
lemma yz_n94_def : yz_n94 =
  (.branch (.pos ⟨3, 1, (-1)⟩)
    yz_n75
    yz_n93) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n95_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk289
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk1183
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk316, yz_fk317, yz_fk47, yz_fk318, yz_fk1183
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk316, yz_fk11, yz_fk65, yz_fk318, yz_fk51
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1184, yz_fk794
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1184, yz_fk156
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk1183
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk296, yz_fk1185
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk296, yz_fk298
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk1186, yz_fk166
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk1186, yz_fk156
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk300, yz_fk1187, yz_fk156
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1188], yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk758], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1189],
        yz_eP 0 [yz_fk1189], yz_eP 0 [yz_fk124], yz_eP 0 [yz_fk305],
        yz_eP 0 [yz_fk1190], yz_eN (-1), yz_eP 0 [yz_fk1191], yz_eN (-1),
        yz_eP 0 [yz_fk185], yz_eP 0 [yz_fk185], yz_eP 0 [yz_fk117],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1192],
        yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1190],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk308],
        yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk309],
        yz_eP 0 [yz_fk1190], yz_eP 0 [yz_fk310], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1193],
        yz_eP 0 [yz_fk1193], yz_eP 0 [yz_fk1194], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n95_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk289
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk1183
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk316, yz_fk317, yz_fk47, yz_fk318, yz_fk1183
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk316, yz_fk11, yz_fk65, yz_fk318, yz_fk51
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1184, yz_fk794
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk1183
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk296, yz_fk1185
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk296, yz_fk298
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk1195
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1188],
        yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk758], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk1196], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1),
        yz_eP 0 [yz_fk156], yz_eP 0 [yz_fk1189], yz_eP 0 [yz_fk1189],
        yz_eP 0 [yz_fk124], yz_eP 0 [yz_fk305], yz_eP 0 [yz_fk1190],
        yz_eN (-1), yz_eP 0 [yz_fk1191], yz_eP 0 [yz_fk156], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk117], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1192], yz_eP 0 [yz_fk51],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1190], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk308],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk309], yz_eP 0 [yz_fk1190],
        yz_eP 0 [yz_fk310], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk1197], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk156], yz_eP 0 [yz_fk1193],
        yz_eP 0 [yz_fk1193], yz_eP 0 [yz_fk1194], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n95 : BndCert :=
  (.branch (.nonneg ⟨7, (-1), (-1)⟩)
  yz_n95_leaf1
  yz_n95_leaf2)

/-- Defining equation for `yz_n95`. -/
lemma yz_n95_def : yz_n95 =
  (.branch (.nonneg ⟨7, (-1), (-1)⟩)
  yz_n95_leaf1
  yz_n95_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n96_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk289
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk1198, yz_fk37, yz_fk49, yz_fk1199
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk1198, yz_fk37, yz_fk49, yz_fk1183
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk1183
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1184, yz_fk794
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk1183
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk296, yz_fk1185
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk296, yz_fk298
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk1200
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1188],
        yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk758], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk1201], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1),
        yz_eP 0 [yz_fk1202], yz_eP 0 [yz_fk1189], yz_eP 0 [yz_fk1189],
        yz_eP 0 [yz_fk124], yz_eP 0 [yz_fk305], yz_eP 0 [yz_fk1190],
        yz_eN (-1), yz_eP 0 [yz_fk1191], yz_eP 0 [yz_fk1202], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk117], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1192], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1203], yz_eP 0 [yz_fk1203], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1190],
        yz_eN (-1), yz_eP 0 [yz_fk316], yz_eP 0 [yz_fk316],
        yz_eP 0 [yz_fk316], yz_eP 0 [yz_fk316], yz_eP 0 [yz_fk316],
        yz_eP 0 [yz_fk316], yz_eP 0 [yz_fk316], yz_eP 0 [yz_fk316],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775],
        yz_eP 0 [yz_fk1204], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1202], yz_eP 0 [yz_fk1193], yz_eP 0 [yz_fk1193],
        yz_eP 0 [yz_fk1194], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n96 : BndCert :=
  (.branch (.pos ⟨3, (-1), 0⟩)
  yz_n95
  yz_n96_leaf2)

/-- Defining equation for `yz_n96`. -/
lemma yz_n96_def : yz_n96 =
  (.branch (.pos ⟨3, (-1), 0⟩)
  yz_n95
  yz_n96_leaf2) := rfl

end Papers.arxiv_2410_15329
