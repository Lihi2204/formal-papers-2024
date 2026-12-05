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

public import Papers.arxiv_2410_15329.CertYZPart27

/-!
# Auxiliary Certificate Subtrees (Part 28) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1397 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1398 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1399 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-1), 4, (-2)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1400 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (1, .nonneg ⟨(-1), (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1401 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-6), 2, 0⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1402 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (3, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1403 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-7), 7, (-1)⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1404 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨3, 0, (-1)⟩), (4, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-6), 4, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1405 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨(-4), 2, 0⟩), (2, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1406 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-5), 5, (-1)⟩),
    (2, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1407 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-8), 6, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1408 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨(-2), 2, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1409 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-6), 6, (-1)⟩), (1, .pos ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1410 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨3, 0, (-1)⟩), (5, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-7), 5, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1411 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1412 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-4), 4, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1413 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨(-6), 2, 0⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1414 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-8), 4, 0⟩), (4, .nonneg ⟨3, 0, (-1)⟩), (4, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1415 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), 1, 0⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1416 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 3, 0⟩), (3, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1417 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨(-6), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1418 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 1, 1⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1419 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1420 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1421 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 0, 2⟩), (2, .pos ⟨3, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1422 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1423 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 1, (-3)⟩), (2, .pos ⟨(-1), 1, 0⟩), (3, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1424 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1425 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨(-1), (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1426 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨(-3), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1427 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), 4, (-2)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1428 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1429 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-3), 2, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1430 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩),
    (2, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1431 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1432 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 1, (-3)⟩), (2, .pos ⟨(-1), 1, 0⟩), (3, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1433 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (4, .nonneg ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨8, 0, (-4)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1434 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1435 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1436 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (3, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1437 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-7), 7, (-1)⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1438 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-5), 5, (-1)⟩),
    (2, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1439 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-4), 2, 0⟩), (2, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1440 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨(-6), 6, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1441 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-4), 4, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1442 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1443 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1444 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 1, 0⟩), (1, .nonneg ⟨3, 0, (-1)⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1445 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (5, .pos ⟨(-1), (-1), 1⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1446 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 9, (-7)⟩), (2, .nonneg ⟨3, 0, (-1)⟩), (3, .pos ⟨1, 0, 0⟩),
    (9, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1447 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨(-1), 5, (-3)⟩), (5, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1448 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨(-5), 3, (-1)⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n111_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1397,
            yz_fk40, yz_fk48, yz_fk1397, yz_fk60, yz_fk49, yz_fk1159
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1397,
            yz_fk40, yz_fk48, yz_fk1397, yz_fk60, yz_fk49, yz_fk1160
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk40, yz_fk1398, yz_fk1399
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1400, yz_fk760, yz_fk49, yz_fk947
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
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1401
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk1402, yz_fk49, yz_fk1403
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk1402, yz_fk49, yz_fk1404
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk1405, yz_fk1406
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk1405, yz_fk1407
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1401
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk359, yz_fk25, yz_fk1408, yz_fk359, yz_fk1409
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk359, yz_fk25, yz_fk1408, yz_fk359, yz_fk1410
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk359, yz_fk25, yz_fk47, yz_fk1411, yz_fk1412
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk359, yz_fk11, yz_fk65, yz_fk1413, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk359, yz_fk11, yz_fk65, yz_fk1413, yz_fk1414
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
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1401
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk1415, yz_fk1318
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk1415, yz_fk1416
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1417, yz_fk794
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1417, yz_fk1418
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1400, yz_fk760, yz_fk49, yz_fk947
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
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1401
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk1419, yz_fk1420, yz_fk24, yz_fk1419, yz_fk1335
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk1419, yz_fk1420, yz_fk24, yz_fk1419, yz_fk947
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk1419, yz_fk13, yz_fk2, yz_fk1405, yz_fk947
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk319, yz_fk65, yz_fk24, yz_fk1421, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk319, yz_fk46, yz_fk1422, yz_fk1421, yz_fk1423
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1322], yz_eP 0 [yz_fk1322],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eN (-1),
        yz_eP 0 [yz_fk1168], yz_eP 0 [yz_fk1169], yz_eP 0 [yz_fk1168],
        yz_eN (-1), yz_eP 0 [yz_fk947], yz_eP 0 [yz_fk947],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424],
        yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424],
        yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424],
        yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1425], yz_eP 0 [yz_fk1425],
        yz_eP 0 [yz_fk1426], yz_eP 0 [yz_fk1426], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk947], yz_eP 0 [yz_fk947], yz_eP 0 [yz_fk1427],
        yz_eP 0 [yz_fk765], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk65], yz_eP 0 [yz_fk1428], yz_eP 0 [yz_fk1428],
        yz_eP 0 [yz_fk1429], yz_eP 0 [yz_fk1429], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1430], yz_eP 0 [yz_fk1430], yz_eP 0 [yz_fk1431],
        yz_eP 0 [yz_fk1431], yz_eN (-1), yz_eP 0 [yz_fk1432],
        yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1432],
        yz_eN (-1), yz_eP 0 [yz_fk1433], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1425], yz_eP 0 [yz_fk1425],
        yz_eP 0 [yz_fk1426], yz_eP 0 [yz_fk1426], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1327], yz_eP 0 [yz_fk1328], yz_eP 0 [yz_fk1270],
        yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1434], yz_eP 0 [yz_fk1434],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435],
        yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435],
        yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1436],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1437], yz_eN (-1),
        yz_eP 0 [yz_fk1438], yz_eP 0 [yz_fk65], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1439], yz_eP 0 [yz_fk1439], yz_eP 0 [yz_fk1440],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1441], yz_eP 0 [yz_fk1279],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk1442],
        yz_eP 0 [yz_fk1442], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk775], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1178], yz_eN (-1), yz_eP 0 [yz_fk1443],
        yz_eP 0 [yz_fk1443], yz_eP 0 [yz_fk1444], yz_eP 0 [yz_fk126],
        yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126],
        yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126],
        yz_eP 0 [yz_fk126]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n111_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1397,
            yz_fk40, yz_fk48, yz_fk947, yz_fk40, yz_fk49, yz_fk1445
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1397,
            yz_fk40, yz_fk48, yz_fk947, yz_fk40, yz_fk49, yz_fk1436
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk947, yz_fk40, yz_fk49, yz_fk1445
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk947, yz_fk40, yz_fk49, yz_fk1436
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1401
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1401
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk359, yz_fk11, yz_fk65, yz_fk1413, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk359, yz_fk11, yz_fk65, yz_fk1413, yz_fk1414
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1401
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk1415, yz_fk1416
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1417, yz_fk794
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1417, yz_fk1418
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1401
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk1419, yz_fk1420, yz_fk24, yz_fk1419, yz_fk1335
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk319, yz_fk65, yz_fk24, yz_fk1421, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk319, yz_fk46, yz_fk1422, yz_fk1421, yz_fk1423
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1446], yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk969], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1447],
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1424],
        yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424],
        yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424],
        yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1425],
        yz_eP 0 [yz_fk1425], yz_eP 0 [yz_fk1426], yz_eP 0 [yz_fk1426],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1447], yz_eP 0 [yz_fk760],
        yz_eN (-1), yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk969],
        yz_eP 0 [yz_fk969], yz_eN (-1), yz_eP 0 [yz_fk65],
        yz_eP 0 [yz_fk1428], yz_eP 0 [yz_fk1428], yz_eP 0 [yz_fk1402],
        yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1430], yz_eP 0 [yz_fk1430],
        yz_eP 0 [yz_fk1431], yz_eP 0 [yz_fk1431], yz_eN (-1),
        yz_eP 0 [yz_fk1432], yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1270],
        yz_eP 0 [yz_fk1432], yz_eN (-1), yz_eP 0 [yz_fk1433], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1425],
        yz_eP 0 [yz_fk1425], yz_eP 0 [yz_fk1426], yz_eP 0 [yz_fk1426],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1327], yz_eP 0 [yz_fk1328],
        yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1434],
        yz_eP 0 [yz_fk1434], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk1435],
        yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435],
        yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435],
        yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1436], yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk65], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1439], yz_eP 0 [yz_fk1439], yz_eN (-1),
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk1279],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk1448], yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1443],
        yz_eP 0 [yz_fk1443], yz_eP 0 [yz_fk1444], yz_eP 0 [yz_fk126],
        yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126],
        yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126],
        yz_eP 0 [yz_fk126]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n111 : BndCert :=
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  yz_n111_leaf1
  yz_n111_leaf2)

/-- Defining equation for `yz_n111`. -/
lemma yz_n111_def : yz_n111 =
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  yz_n111_leaf1
  yz_n111_leaf2) := rfl

end Papers.arxiv_2410_15329
