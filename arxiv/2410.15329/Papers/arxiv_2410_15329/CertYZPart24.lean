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

public import Papers.arxiv_2410_15329.CertYZPart23

/-!
# Auxiliary Certificate Subtrees (Part 24) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1205 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 5, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1206 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (2, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1207 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨3, 5, (-3)⟩), (2, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1208 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), 1, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1209 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨0, 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1210 : List (ℕ × LinAtom) :=
  [(7, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨(-10), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1211 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, 5, (-3)⟩),
    (2, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1212 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, 5, (-3)⟩), (3, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1213 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-1), 5, (-3)⟩),
    (2, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1214 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨13, 0, (-3)⟩), (3, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨(-2), 1, 0⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1215 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1216 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-3)⟩), (3, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨(-2), 1, 0⟩),
    (5, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1217 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1218 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1219 : List (ℕ × LinAtom) :=
  [(5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩), (1, .pos ⟨(-5), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1220 : List (ℕ × LinAtom) :=
  [(9, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-9), 3, (-1)⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1221 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩),
    (1, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1222 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩), (1, .nonneg ⟨6, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1223 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, 1, (-1)⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1224 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, 0, (-1)⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1225 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1226 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 5, (-3)⟩), (4, .pos ⟨(-2), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1227 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨4, 2, (-2)⟩), (2, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1228 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-1), 3, (-1)⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1229 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, 1, (-1)⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1230 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1231 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨6, 1, (-1)⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1232 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 3, (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1233 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩), (1, .nonneg ⟨4, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1234 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-3), 1⟩),
    (1, .pos ⟨7, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1235 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨3, 2, (-1)⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1236 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1237 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩),
    (1, .pos ⟨5, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1238 : List (ℕ × LinAtom) :=
  [(5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩), (1, .nonneg ⟨(-5), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1239 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-1)⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1240 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-2), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-3), 2, (-1)⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1241 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨0, (-3), 1⟩), (1, .nonneg ⟨9, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1242 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨6, 0, (-1)⟩), (3, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1243 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-3), 1⟩), (1, .pos ⟨0, (-1), 1⟩), (2, .nonneg ⟨0, 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1244 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (3, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1245 : List (ℕ × LinAtom) :=
  [(9, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-9), 3, (-1)⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1246 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-6), 2, (-1)⟩), (1, .pos ⟨(-2), 1, 0⟩), (8, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1247 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨8, 0, (-1)⟩), (3, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1248 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-3), 1⟩), (1, .pos ⟨0, (-1), 1⟩), (2, .pos ⟨0, 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1249 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-9), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1250 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-2), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-3), 2, (-1)⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1251 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-2), 1, 0⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, 1, (-2)⟩),
    (2, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1252 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨13, 0, (-3)⟩), (9, .pos ⟨(-2), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1253 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-1), (-3), 1⟩), (1, .nonneg ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1254 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-2), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, 5, (-3)⟩),
    (3, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1255 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 3, (-1)⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1256 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩), (1, .pos ⟨(-1), (-3), 1⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n97_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk740, yz_fk60, yz_fk49, yz_fk1205
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk1206
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk289
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk950, yz_fk760, yz_fk49, yz_fk1207
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk1208, yz_fk1209
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk950, yz_fk760, yz_fk49, yz_fk1207
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk1210
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_eP 0 [yz_fk1211], yz_eP 0 [yz_fk1211],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eN (-1),
        yz_eP 0 [yz_fk1212], yz_eN (-1), yz_eP 0 [yz_fk1212],
        yz_eP 0 [yz_fk970], yz_eP 0 [yz_fk1213], yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1),
        yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1213], yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eP 0 [yz_fk973],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk975], yz_eP 0 [yz_fk1214], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1215], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk124], yz_eP 0 [yz_fk978], yz_eP 0 [yz_fk1190],
        yz_eN (-1), yz_eP 0 [yz_fk1191], yz_eP 0 [yz_fk1215], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk117], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1206], yz_eP 0 [yz_fk51],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1190], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk308],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk309], yz_eP 0 [yz_fk1190],
        yz_eP 0 [yz_fk310], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk1216], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1215], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1194], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n97 : BndCert :=
  (.branch (.pos ⟨3, 1, (-1)⟩)
  yz_n96
  yz_n97_leaf2)

/-- Defining equation for `yz_n97`. -/
lemma yz_n97_def : yz_n97 =
  (.branch (.pos ⟨3, 1, (-1)⟩)
  yz_n96
  yz_n97_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n98 : BndCert :=
  (.branch (.pos ⟨(-3), 1, 0⟩)
    yz_n94
    yz_n97)

/-- Defining equation for `yz_n98`. -/
lemma yz_n98_def : yz_n98 =
  (.branch (.pos ⟨(-3), 1, 0⟩)
    yz_n94
    yz_n97) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n99_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk1217
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk1219
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk1220
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk1221, yz_fk199, yz_fk51
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk1222, yz_fk199, yz_fk1223
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk1219
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk1224, yz_fk199, yz_fk1225
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1226], yz_eP 0 [yz_fk1227],
        yz_eP 0 [yz_fk1225], yz_eP 0 [yz_fk1225], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1228], yz_eP 0 [yz_fk1229],
        yz_eP 0 [yz_fk1218], yz_eP 0 [yz_fk1218], yz_eP 0 [yz_fk1230],
        yz_eP 0 [yz_fk1230], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eN (-1), yz_eP 0 [yz_fk1231],
        yz_eP 0 [yz_fk1232], yz_eP 0 [yz_fk1233], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk1226],
        yz_eP 0 [yz_fk1227], yz_eP 0 [yz_fk1225], yz_eP 0 [yz_fk1225],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1228],
        yz_eP 0 [yz_fk1229], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk1225],
        yz_eP 0 [yz_fk1225], yz_eP 0 [yz_fk1234], yz_eP 0 [yz_fk1234],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1235], yz_eP 0 [yz_fk1236],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1237],
        yz_eP 0 [yz_fk1238], yz_eP 0 [yz_fk1239], yz_eP 0 [yz_fk1240],
        yz_eP 0 [yz_fk1236], yz_eP 0 [yz_fk1239], yz_eN (-1),
        yz_eP 0 [yz_fk1241], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1217], yz_eP 0 [yz_fk51], yz_eN (-1),
        yz_eP 0 [yz_fk1228], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk1228], yz_eP 0 [yz_fk1229], yz_eP 0 [yz_fk1238],
        yz_eP 0 [yz_fk1239], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1242],
        yz_eP 0 [yz_fk1242], yz_eP 0 [yz_fk1228], yz_eP 0 [yz_fk1229],
        yz_eP 0 [yz_fk1243], yz_eP 0 [yz_fk1236], yz_eP 0 [yz_fk1229],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1244], yz_eP 0 [yz_fk1245],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1246], yz_eP 0 [yz_fk1236],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk1247]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n99_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk1217
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk289
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk1219
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1182
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk1208, yz_fk1248
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk1222, yz_fk199, yz_fk1249
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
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
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk1219
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk296, yz_fk1250
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk296, yz_fk298
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk1224, yz_fk199, yz_fk1225
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk1224, yz_fk199, yz_fk1210
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1226], yz_eP 0 [yz_fk1227],
        yz_eP 0 [yz_fk1225], yz_eP 0 [yz_fk1225], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1228], yz_eN (-1),
        yz_eP 0 [yz_fk1218], yz_eP 0 [yz_fk1218], yz_eP 0 [yz_fk1230],
        yz_eP 0 [yz_fk1230], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1232],
        yz_eP 0 [yz_fk1233], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk1226], yz_eP 0 [yz_fk1227],
        yz_eP 0 [yz_fk1225], yz_eP 0 [yz_fk1225], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1228], yz_eN (-1),
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk1225], yz_eP 0 [yz_fk1225],
        yz_eP 0 [yz_fk1251], yz_eP 0 [yz_fk1252], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1236], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk124], yz_eP 0 [yz_fk1237], yz_eP 0 [yz_fk1238],
        yz_eP 0 [yz_fk1239], yz_eP 0 [yz_fk1240], yz_eP 0 [yz_fk1236],
        yz_eP 0 [yz_fk1239], yz_eN (-1), yz_eP 0 [yz_fk117],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1217],
        yz_eP 0 [yz_fk51], yz_eN (-1), yz_eP 0 [yz_fk1228],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk1228],
        yz_eN (-1), yz_eP 0 [yz_fk1238], yz_eP 0 [yz_fk1239], yz_eN (-1),
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk308],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk309], yz_eP 0 [yz_fk1238],
        yz_eP 0 [yz_fk310], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1242], yz_eP 0 [yz_fk1242], yz_eP 0 [yz_fk1228],
        yz_eN (-1), yz_eP 0 [yz_fk1243], yz_eP 0 [yz_fk1236], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk115], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n99 : BndCert :=
  (.branch (.pos ⟨(-3), 1, 0⟩)
  yz_n99_leaf1
  yz_n99_leaf2)

/-- Defining equation for `yz_n99`. -/
lemma yz_n99_def : yz_n99 =
  (.branch (.pos ⟨(-3), 1, 0⟩)
  yz_n99_leaf1
  yz_n99_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n100_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk1217
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1254
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1218
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk1219
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1254
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1218
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1218
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk1219
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk1224, yz_fk199, yz_fk1225
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740], yz_eP 0 [yz_fk740],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1226],
        yz_eP 0 [yz_fk1227], yz_eP 0 [yz_fk1225], yz_eP 0 [yz_fk1225],
        yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk1256], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1228], yz_eN (-1), yz_eP 0 [yz_fk1218],
        yz_eP 0 [yz_fk1218], yz_eP 0 [yz_fk1230], yz_eP 0 [yz_fk1230],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1232], yz_eP 0 [yz_fk1233],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk1226], yz_eP 0 [yz_fk1227], yz_eP 0 [yz_fk1225],
        yz_eP 0 [yz_fk1225], yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk1256],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1228], yz_eN (-1),
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk1225], yz_eP 0 [yz_fk1225],
        yz_eP 0 [yz_fk1251], yz_eP 0 [yz_fk1252], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1236], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1237], yz_eP 0 [yz_fk1238], yz_eP 0 [yz_fk1239],
        yz_eP 0 [yz_fk1240], yz_eP 0 [yz_fk1236], yz_eP 0 [yz_fk1239],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1217], yz_eP 0 [yz_fk51], yz_eN (-1),
        yz_eP 0 [yz_fk1228], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk1228], yz_eN (-1), yz_eP 0 [yz_fk1238],
        yz_eP 0 [yz_fk1239], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk309], yz_eP 0 [yz_fk1238], yz_eP 0 [yz_fk310],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1242],
        yz_eP 0 [yz_fk1242], yz_eP 0 [yz_fk1228], yz_eN (-1),
        yz_eP 0 [yz_fk1243], yz_eP 0 [yz_fk1236], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1244], yz_eP 0 [yz_fk1245],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1246], yz_eP 0 [yz_fk1236],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n100 : BndCert :=
  (.branch (.pos ⟨0, (-3), 1⟩)
  yz_n99
  yz_n100_leaf2)

/-- Defining equation for `yz_n100`. -/
lemma yz_n100_def : yz_n100 =
  (.branch (.pos ⟨0, (-3), 1⟩)
  yz_n99
  yz_n100_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n101 : BndCert :=
  (.branch (.pos ⟨0, 3, (-1)⟩)
    yz_n98
    yz_n100)

/-- Defining equation for `yz_n101`. -/
lemma yz_n101_def : yz_n101 =
  (.branch (.pos ⟨0, 3, (-1)⟩)
    yz_n98
    yz_n100) := rfl

end Papers.arxiv_2410_15329
