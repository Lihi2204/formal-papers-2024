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

public import Papers.arxiv_2410_15329.CertYZPart28

/-!
# Auxiliary Certificate Subtrees (Part 29) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1449 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨0, (-6), 2⟩), (6, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1450 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨0, 11, (-5)⟩), (11, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (4, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1451 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-7), 7, (-1)⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1452 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨3, 0, (-1)⟩), (4, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-6), 4, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1453 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-5), 5, (-1)⟩),
    (2, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1454 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-8), 6, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1455 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-6), 6, (-1)⟩), (1, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1456 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨3, 0, (-1)⟩), (5, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-7), 5, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1457 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1458 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨(-4), 4, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1459 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨0, 11, (-5)⟩), (11, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (4, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1460 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨3, 2, (-2)⟩), (6, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1461 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-3), 2, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1462 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, (-2), (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1463 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-7), 7, (-1)⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1464 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-5), 5, (-1)⟩),
    (2, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1465 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨(-6), 6, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1466 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-4), 4, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1467 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1468 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-3), (-1)⟩), (1, .pos ⟨(-1), 3, (-1)⟩), (2, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1469 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 2, (-1)⟩), (1, .pos ⟨7, (-1), 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1470 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨4, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1471 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨6, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1472 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1473 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (2, .nonneg ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨6, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1474 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨9, 1, (-3)⟩), (2, .pos ⟨(-3), 1, 0⟩), (3, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1475 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-5), 3⟩),
    (3, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1476 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, (-3), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1477 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1478 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1479 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-2), (-1), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1480 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨9, 1, (-3)⟩), (2, .pos ⟨(-3), 1, 0⟩), (3, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1481 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, 1, (-2)⟩),
    (2, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1482 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-5), 1, 0⟩), (1, .nonneg ⟨13, 0, (-3)⟩), (5, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1483 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1484 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1485 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨3, (-3), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1486 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨6, 0, (-1)⟩), (1, .pos ⟨(-5), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1487 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1488 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 2, (-1)⟩), (1, .pos ⟨7, (-1), 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1489 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-9), 3, (-1)⟩), (2, .nonneg ⟨5, (-1), 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1490 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1491 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨7, 0, (-3)⟩), (3, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1492 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-3)⟩), (3, .pos ⟨(-3), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1493 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨5, (-1), 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n112_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1397,
            yz_fk40, yz_fk48, yz_fk1449, yz_fk1315, yz_fk48, yz_fk1450
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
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
            yz_fk7, yz_fk49, yz_fk25, yz_fk1402, yz_fk49, yz_fk1451
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk1402, yz_fk49, yz_fk1452
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk1405, yz_fk1453
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk1405, yz_fk1454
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
            yz_fk47, yz_fk359, yz_fk25, yz_fk1408, yz_fk359, yz_fk1455
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk359, yz_fk25, yz_fk1408, yz_fk359, yz_fk1456
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk359, yz_fk25, yz_fk47, yz_fk1457, yz_fk1458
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1322], yz_eP 0 [yz_fk1322],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1459],
        yz_eP 0 [yz_fk1168], yz_eP 0 [yz_fk1169], yz_eP 0 [yz_fk1168],
        yz_eP 0 [yz_fk1460], yz_eP 0 [yz_fk947], yz_eP 0 [yz_fk947],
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
        yz_eP 0 [yz_fk1461], yz_eP 0 [yz_fk1461], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1425], yz_eP 0 [yz_fk1425],
        yz_eP 0 [yz_fk1426], yz_eP 0 [yz_fk1426], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1327], yz_eP 0 [yz_fk1328], yz_eP 0 [yz_fk1270],
        yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1434], yz_eP 0 [yz_fk1434],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1462],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk1435],
        yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435],
        yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk1435],
        yz_eP 0 [yz_fk1435], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1436], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1463],
        yz_eN (-1), yz_eP 0 [yz_fk1464], yz_eP 0 [yz_fk65], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1439], yz_eP 0 [yz_fk1439],
        yz_eP 0 [yz_fk1465], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1466],
        yz_eP 0 [yz_fk1279], yz_eP 0 [yz_fk62], yz_eN (-1),
        yz_eP 0 [yz_fk1467], yz_eP 0 [yz_fk1467], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1178], yz_eN (-1), yz_eP 0 [yz_fk1443],
        yz_eP 0 [yz_fk1443], yz_eP 0 [yz_fk1444], yz_eP 0 [yz_fk126],
        yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126],
        yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk126],
        yz_eP 0 [yz_fk126]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n112_leaf2 : BndCert :=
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1446],
        yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk969], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1447], yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424],
        yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424],
        yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424], yz_eP 0 [yz_fk1424],
        yz_eP 0 [yz_fk1424], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1425], yz_eP 0 [yz_fk1425], yz_eP 0 [yz_fk1426],
        yz_eP 0 [yz_fk1426], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1447],
        yz_eP 0 [yz_fk760], yz_eN (-1), yz_eP 0 [yz_fk765],
        yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk969], yz_eN (-1),
        yz_eP 0 [yz_fk65], yz_eP 0 [yz_fk1428], yz_eP 0 [yz_fk1428],
        yz_eP 0 [yz_fk1402], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1425], yz_eP 0 [yz_fk1425],
        yz_eP 0 [yz_fk1426], yz_eP 0 [yz_fk1426], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1327], yz_eP 0 [yz_fk1328], yz_eP 0 [yz_fk1270],
        yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1434], yz_eP 0 [yz_fk1434],
        yz_eN (-1), yz_eP 0 [yz_fk1468], yz_eN (-1), yz_eP 0 [yz_fk1462],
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
@[expose] def yz_n112 : BndCert :=
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  yz_n112_leaf1
  yz_n112_leaf2)

/-- Defining equation for `yz_n112`. -/
lemma yz_n112_def : yz_n112 =
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  yz_n112_leaf1
  yz_n112_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n113 : BndCert :=
  (.branch (.pos ⟨3, 0, (-1)⟩)
    yz_n111
    yz_n112)

/-- Defining equation for `yz_n113`. -/
lemma yz_n113_def : yz_n113 =
  (.branch (.pos ⟨3, 0, (-1)⟩)
    yz_n111
    yz_n112) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n114 : BndCert :=
  (.branch (.pos ⟨(-3), 0, 1⟩)
    yz_n110
    yz_n113)

/-- Defining equation for `yz_n114`. -/
lemma yz_n114_def : yz_n114 =
  (.branch (.pos ⟨(-3), 0, 1⟩)
    yz_n110
    yz_n113) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n115_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk1469
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk1470, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk1470, yz_fk199, yz_fk200
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk201, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk201, yz_fk53, yz_fk199, yz_fk810
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk1471, yz_fk199, yz_fk204
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk205, yz_fk199, yz_fk814
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk68, yz_fk58, yz_fk1472, yz_fk1473, yz_fk58, yz_fk1474
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk68, yz_fk58, yz_fk1472, yz_fk1473, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk68, yz_fk58, yz_fk208, yz_fk68, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk68, yz_fk58, yz_fk208, yz_fk68, yz_fk199, yz_fk209
          ],
        yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1475], yz_eP 0 [yz_fk1475],
        yz_eP 0 [yz_fk1476], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk1476],
        yz_eP 0 [yz_fk1476], yz_eP 0 [yz_fk1478], yz_eP 0 [yz_fk1478],
        yz_eP 0 [yz_fk1479], yz_eP 0 [yz_fk1479], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk1480],
        yz_eP 0 [yz_fk212], yz_eP 0 [yz_fk1481], yz_eP 0 [yz_fk1482],
        yz_eP 0 [yz_fk1483], yz_eP 0 [yz_fk1483], yz_eP 0 [yz_fk215],
        yz_eP 0 [yz_fk215], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk216], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1484], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1485], yz_eP 0 [yz_fk1485],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1486], yz_eP 0 [yz_fk1486], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk218], yz_eP 0 [yz_fk218],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1487], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1488], yz_eP 0 [yz_fk1484], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk220]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n115_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk1489
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk227
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk1469
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk1470, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk1470, yz_fk199, yz_fk200
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk68, yz_fk58, yz_fk1472, yz_fk1473, yz_fk58, yz_fk1474
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk68, yz_fk58, yz_fk1472, yz_fk1473, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1),
        yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk1475], yz_eP 0 [yz_fk1475], yz_eP 0 [yz_fk1476],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk1476],
        yz_eP 0 [yz_fk1476], yz_eP 0 [yz_fk1478], yz_eP 0 [yz_fk1478],
        yz_eP 0 [yz_fk1479], yz_eP 0 [yz_fk1479], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk1480],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1483],
        yz_eP 0 [yz_fk1483], yz_eN (-1), yz_eP 0 [yz_fk1484],
        yz_eP 0 [yz_fk1490], yz_eP 0 [yz_fk1490], yz_eN (-1),
        yz_eP 0 [yz_fk1491], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1484], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk129],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1485], yz_eP 0 [yz_fk1485],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk1492], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk1484],
        yz_eP 0 [yz_fk1493], yz_eP 0 [yz_fk1493], yz_eP 0 [yz_fk201],
        yz_eP 0 [yz_fk1487], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1488],
        yz_eP 0 [yz_fk1484], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk220]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n115 : BndCert :=
  (.branch (.pos ⟨(-5), 1, 0⟩)
  yz_n115_leaf1
  yz_n115_leaf2)

/-- Defining equation for `yz_n115`. -/
lemma yz_n115_def : yz_n115 =
  (.branch (.pos ⟨(-5), 1, 0⟩)
  yz_n115_leaf1
  yz_n115_leaf2) := rfl

end Papers.arxiv_2410_15329
