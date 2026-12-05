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

public import Papers.arxiv_2410_15329.CertYZPart25

/-!
# Auxiliary Certificate Subtrees (Part 26) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1314 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, 3, (-1)⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1315 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨0, 5, (-3)⟩), (1, .pos ⟨1, 0, 0⟩),
    (4, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1316 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 0, 1⟩), (3, .pos ⟨0, 11, (-5)⟩), (11, .nonneg ⟨1, (-3), 1⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1317 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-5), 5, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1318 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1319 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 0, 1⟩), (1, .pos ⟨0, 3, (-1)⟩), (3, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1320 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-7), 1, 1⟩), (2, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1321 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩),
    (3, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1322 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨0, 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1323 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 0, 1⟩), (3, .nonneg ⟨0, 11, (-5)⟩), (11, .nonneg ⟨1, (-3), 1⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1324 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 0, 1⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨3, 2, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1325 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨5, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1326 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-1), 4, (-2)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨0, 3, (-1)⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1327 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩), (3, .nonneg ⟨(-1), (-1), 1⟩),
    (1, .nonneg ⟨3, 2, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1328 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨4, (-1), (-2)⟩),
    (2, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1329 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩),
    (3, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1330 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-5), 5, (-1)⟩), (2, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1331 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-1), 0⟩),
    (1, .nonneg ⟨(-4), 4, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1332 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 0, 1⟩), (3, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1333 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), 0, 1⟩), (5, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1334 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩), (1, .nonneg ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1335 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 2, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1336 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨0, 9, (-7)⟩), (3, .pos ⟨1, 0, 0⟩),
    (9, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1337 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), 0, 1⟩), (5, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1338 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩), (1, .pos ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1339 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨7, (-3), (-1)⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1340 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨0, 5, (-3)⟩), (5, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1341 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 11, (-5)⟩), (5, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩),
    (6, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1342 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨(-1), 3, (-1)⟩), (2, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1343 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, 8, (-4)⟩),
    (4, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1344 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨1, 5, (-3)⟩),
    (2, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1345 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨2, (-1), 0⟩),
    (1, .pos ⟨(-2), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1346 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨0, 3, (-1)⟩), (1, .nonneg ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1347 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1348 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (2, .pos ⟨2, (-1), 0⟩),
    (1, .pos ⟨3, 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1349 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1350 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-5), 5, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1351 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-1), 0⟩),
    (1, .pos ⟨0, 2, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1352 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨6, 1, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1353 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (5, .pos ⟨1, 0, 0⟩), (2, .pos ⟨2, (-1), 0⟩),
    (1, .pos ⟨0, 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1354 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 11, (-5)⟩), (5, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩),
    (6, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1355 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, 5, (-3)⟩), (3, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1356 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 8, (-4)⟩),
    (4, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1357 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨3, 5, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1358 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨0, 3, (-1)⟩), (1, .pos ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1359 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨1, 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1360 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-3), (-1)⟩), (1, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1361 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨13, 0, (-3)⟩), (9, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1362 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨(-5), 5, (-1)⟩), (4, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1363 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨2, (-1), 0⟩),
    (1, .nonneg ⟨(-4), 4, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1364 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨0, 3, (-1)⟩), (1, .nonneg ⟨9, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1365 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨6, (-2), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1366 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-3)⟩), (3, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1367 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-1), 0⟩),
    (1, .nonneg ⟨0, 2, (-1)⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n104_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1156, yz_fk1315, yz_fk48, yz_fk1316
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1314, yz_fk60, yz_fk49, yz_fk1159
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1314, yz_fk60, yz_fk49, yz_fk1160
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk947
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk450, yz_fk1317
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk1318
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk373
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1319, yz_fk794
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1319, yz_fk1320
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk947
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk412, yz_fk13, yz_fk2, yz_fk450, yz_fk947
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk300, yz_fk1321, yz_fk1320
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1322], yz_eP 0 [yz_fk1322],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1323],
        yz_eP 0 [yz_fk1168], yz_eP 0 [yz_fk1169], yz_eP 0 [yz_fk1168],
        yz_eP 0 [yz_fk1324], yz_eP 0 [yz_fk947], yz_eP 0 [yz_fk947],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1325], yz_eP 0 [yz_fk1256],
        yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk947], yz_eP 0 [yz_fk947],
        yz_eP 0 [yz_fk1326], yz_eP 0 [yz_fk765], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk65], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1268], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1325], yz_eP 0 [yz_fk1256],
        yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1327], yz_eP 0 [yz_fk1328],
        yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1270], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1272], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1329],
        yz_eP 0 [yz_fk1329], yz_eP 0 [yz_fk1274], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1275], yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1330], yz_eP 0 [yz_fk65], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1331], yz_eP 0 [yz_fk1279], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk1280], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1178], yz_eN (-1), yz_eP 0 [yz_fk1332],
        yz_eP 0 [yz_fk1332], yz_eP 0 [yz_fk59], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n104_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk947, yz_fk40, yz_fk49, yz_fk1333
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk947, yz_fk40, yz_fk49, yz_fk1275
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk947, yz_fk40, yz_fk49, yz_fk1333
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk947, yz_fk40, yz_fk49, yz_fk1275
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk373
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1319, yz_fk794
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1319, yz_fk1320
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk412, yz_fk1334, yz_fk24, yz_fk412, yz_fk1335
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk300, yz_fk1321, yz_fk1320
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1336], yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk969], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1337],
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1256],
        yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1337], yz_eP 0 [yz_fk760],
        yz_eN (-1), yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk969],
        yz_eP 0 [yz_fk969], yz_eN (-1), yz_eP 0 [yz_fk65], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1268], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk1256],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1327], yz_eP 0 [yz_fk1328], yz_eP 0 [yz_fk1270],
        yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1338], yz_eP 0 [yz_fk1338],
        yz_eN (-1), yz_eP 0 [yz_fk1339], yz_eN (-1), yz_eP 0 [yz_fk1272],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1329],
        yz_eP 0 [yz_fk1329], yz_eP 0 [yz_fk1274], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1275], yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk65], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk1279], yz_eP 0 [yz_fk62], yz_eN (-1),
        yz_eP 0 [yz_fk1280], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1332],
        yz_eP 0 [yz_fk1332], yz_eP 0 [yz_fk59], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n104 : BndCert :=
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  yz_n104_leaf1
  yz_n104_leaf2)

/-- Defining equation for `yz_n104`. -/
lemma yz_n104_def : yz_n104 =
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  yz_n104_leaf1
  yz_n104_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n105_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1156, yz_fk1340, yz_fk48, yz_fk1341
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1156, yz_fk40, yz_fk1342, yz_fk1343
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1314, yz_fk60, yz_fk49, yz_fk1344
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1314,
            yz_fk40, yz_fk48, yz_fk1314, yz_fk60, yz_fk49, yz_fk1345
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk1346, yz_fk1, yz_fk58, yz_fk1275
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk1346, yz_fk1, yz_fk58, yz_fk368
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk1347, yz_fk58, yz_fk1258
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1348
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1349
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1349
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk450, yz_fk1350
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1349
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1349
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk1351
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk373
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1319, yz_fk794
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1348
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1253, yz_fk760, yz_fk49, yz_fk1349
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1349
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk412, yz_fk13, yz_fk2, yz_fk450, yz_fk1349
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk412, yz_fk71, yz_fk65, yz_fk450, yz_fk753
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk300, yz_fk1321, yz_fk1352
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1353],
        yz_eP 0 [yz_fk1353], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk1354], yz_eP 0 [yz_fk1355], yz_eP 0 [yz_fk1356],
        yz_eP 0 [yz_fk1355], yz_eP 0 [yz_fk970], yz_eP 0 [yz_fk1349],
        yz_eP 0 [yz_fk1349], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255], yz_eP 0 [yz_fk1255],
        yz_eP 0 [yz_fk1357], yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk1256],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1342], yz_eN (-1),
        yz_eP 0 [yz_fk1349], yz_eP 0 [yz_fk1349], yz_eP 0 [yz_fk974],
        yz_eP 0 [yz_fk974], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1358],
        yz_eP 0 [yz_fk1358], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1268],
        yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk1357], yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1256], yz_eP 0 [yz_fk1256],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1342], yz_eN (-1),
        yz_eP 0 [yz_fk1359], yz_eP 0 [yz_fk1359], yz_eP 0 [yz_fk1270],
        yz_eP 0 [yz_fk1270], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1360], yz_eP 0 [yz_fk1342], yz_eP 0 [yz_fk1272],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk975],
        yz_eP 0 [yz_fk1361], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1329], yz_eP 0 [yz_fk1329], yz_eP 0 [yz_fk1274],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1275], yz_eP 0 [yz_fk51],
        yz_eN (-1), yz_eP 0 [yz_fk1342], yz_eP 0 [yz_fk1362],
        yz_eP 0 [yz_fk65], yz_eP 0 [yz_fk1342], yz_eN (-1),
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1363], yz_eP 0 [yz_fk1279], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1364], yz_eP 0 [yz_fk1280], yz_eP 0 [yz_fk1365],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775],
        yz_eP 0 [yz_fk1366], yz_eP 0 [yz_fk1342], yz_eN (-1),
        yz_eP 0 [yz_fk1367], yz_eN (-1), yz_eP 0 [yz_fk1332],
        yz_eP 0 [yz_fk1332], yz_eP 0 [yz_fk59], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n105 : BndCert :=
  (.branch (.pos ⟨3, 1, (-1)⟩)
  yz_n104
  yz_n105_leaf2)

/-- Defining equation for `yz_n105`. -/
lemma yz_n105_def : yz_n105 =
  (.branch (.pos ⟨3, 1, (-1)⟩)
  yz_n104
  yz_n105_leaf2) := rfl

end Papers.arxiv_2410_15329
