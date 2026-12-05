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

public import Papers.arxiv_2410_15329.CertYZPart29
public import Papers.arxiv_2410_15329.CertYZPolyNeg

/-!
# Certificate Tree Definitions and Chunked Evaluator for `CertSwapYZ`

Supporting branch-and-bound subtrees and chunked equivalence lemmas for `certDiff4YZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk8 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, (-4), 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk139 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk140 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, 2, (-2)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk141 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩), (2, .pos ⟨(-1), (-1), 1⟩),
    (1, .nonneg ⟨2, 1, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk142 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk143 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1494 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-2)⟩), (2, .nonneg ⟨(-7), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1495 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, 0, (-1)⟩),
    (1, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1496 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨6, 0, (-1)⟩), (1, .nonneg ⟨(-7), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1497 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1498 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1499 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 9, (-7)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩),
    (7, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1500 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1501 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-3), 1⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1502 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩), (3, .nonneg ⟨(-1), (-1), 1⟩),
    (1, .pos ⟨(-5), 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1503 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, (-1), 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (1, .pos ⟨(-5), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1504 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-6), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1505 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 1, 1⟩), (2, .nonneg ⟨3, (-1), 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1506 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩),
    (1, .nonneg ⟨(-5), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1507 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1508 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 9, (-7)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩),
    (7, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1509 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1510 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1511 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩), (3, .nonneg ⟨(-1), (-1), 1⟩),
    (1, .nonneg ⟨(-5), 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1512 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨9, (-3), (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1513 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1514 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1515 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨2, (-1), 0⟩), (3, .nonneg ⟨(-1), (-1), 1⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1516 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-6), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1517 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 1, 1⟩), (2, .nonneg ⟨2, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1518 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 9, (-7)⟩), (3, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨2, (-1), 0⟩),
    (7, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1519 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), (-2), 1⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1520 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩),
    (1, .nonneg ⟨(-5), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1521 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨2, (-1), 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n116_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk1470, yz_fk199, yz_fk51
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk258, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk259, yz_fk2, yz_fk199, yz_fk260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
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
            yz_fk68, yz_fk58, yz_fk262, yz_fk68, yz_fk199, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1475],
        yz_eP 0 [yz_fk1475], yz_eP 0 [yz_fk1476], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk1476], yz_eP 0 [yz_fk1476],
        yz_eP 0 [yz_fk1478], yz_eP 0 [yz_fk1478], yz_eP 0 [yz_fk1479],
        yz_eP 0 [yz_fk1479], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk1480], yz_eP 0 [yz_fk1494],
        yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk1483],
        yz_eP 0 [yz_fk1483], yz_eP 0 [yz_fk268], yz_eP 0 [yz_fk268],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1495], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk270], yz_eP 0 [yz_fk270], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1485],
        yz_eP 0 [yz_fk1485], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1496], yz_eP 0 [yz_fk1496],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk272],
        yz_eP 0 [yz_fk272], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1487], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk221],
        yz_eP 0 [yz_fk221], yz_eN (-1), yz_eN (-1), yz_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n116 : BndCert :=
  (.branch (.pos ⟨7, (-1), 0⟩)
  yz_n115
  yz_n116_leaf2)

/-- Defining equation for `yz_n116`. -/
lemma yz_n116_def : yz_n116 =
  (.branch (.pos ⟨7, (-1), 0⟩)
  yz_n115
  yz_n116_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n117_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1497,
            yz_fk40, yz_fk48, yz_fk1498, yz_fk409, yz_fk48, yz_fk1499
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk1500, yz_fk1, yz_fk58, yz_fk289
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk1501, yz_fk37, yz_fk49, yz_fk1502
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk1501, yz_fk37, yz_fk49, yz_fk1503
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk1503
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1504, yz_fk794
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1504, yz_fk1505
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk1503
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk296, yz_fk297
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk296, yz_fk298
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk1506, yz_fk166
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk1506, yz_fk1505
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk68, yz_fk58, yz_fk1472, yz_fk1473, yz_fk58, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk68, yz_fk58, yz_fk46, yz_fk1473, yz_fk1507, yz_fk1505
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1508], yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1475],
        yz_eP 0 [yz_fk1475], yz_eP 0 [yz_fk1476], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477], yz_eP 0 [yz_fk1477],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk1476], yz_eP 0 [yz_fk1476],
        yz_eP 0 [yz_fk1478], yz_eP 0 [yz_fk1478], yz_eP 0 [yz_fk1479],
        yz_eP 0 [yz_fk1479], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1483], yz_eP 0 [yz_fk1483], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1509], yz_eP 0 [yz_fk1509], yz_eP 0 [yz_fk124],
        yz_eP 0 [yz_fk1491], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk306],
        yz_eN (-1), yz_eP 0 [yz_fk1510], yz_eP 0 [yz_fk1510],
        yz_eP 0 [yz_fk117], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1511], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1485],
        yz_eP 0 [yz_fk1485], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk308],
        yz_eN (-1), yz_eP 0 [yz_fk1512], yz_eN (-1), yz_eP 0 [yz_fk310],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eN (-1),
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1513], yz_eP 0 [yz_fk1513], yz_eP 0 [yz_fk1194],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n117 : BndCert :=
  (.branch (.pos ⟨(-3), 1, 0⟩)
  yz_n116
  yz_n117_leaf2)

/-- Defining equation for `yz_n117`. -/
lemma yz_n117_def : yz_n117 =
  (.branch (.pos ⟨(-3), 1, 0⟩)
  yz_n116
  yz_n117_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n118_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1497,
            yz_fk40, yz_fk48, yz_fk1514, yz_fk40, yz_fk49, yz_fk1515
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk1497,
            yz_fk40, yz_fk48, yz_fk1514, yz_fk40, yz_fk49, yz_fk54
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk1514, yz_fk40, yz_fk49, yz_fk1515
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk1514, yz_fk40, yz_fk49, yz_fk54
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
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
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1516, yz_fk794
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1516, yz_fk1517
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_eP 0 [yz_fk1518], yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eN (-1), yz_eN (-1),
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
        yz_eP 0 [yz_fk1476], yz_eN (-1), yz_eP 0 [yz_fk65],
        yz_eP 0 [yz_fk1479], yz_eP 0 [yz_fk1479], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1430], yz_eP 0 [yz_fk1430],
        yz_eP 0 [yz_fk1431], yz_eP 0 [yz_fk1431], yz_eN (-1),
        yz_eP 0 [yz_fk1432], yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1270],
        yz_eP 0 [yz_fk1432], yz_eN (-1), yz_eP 0 [yz_fk1433],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1327], yz_eP 0 [yz_fk1328],
        yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1519],
        yz_eP 0 [yz_fk1519], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk66], yz_eP 0 [yz_fk66], yz_eP 0 [yz_fk66],
        yz_eP 0 [yz_fk66], yz_eP 0 [yz_fk66], yz_eP 0 [yz_fk66],
        yz_eP 0 [yz_fk66], yz_eP 0 [yz_fk66], yz_eP 0 [yz_fk66],
        yz_eP 0 [yz_fk66], yz_eP 0 [yz_fk66], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk54], yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk65], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1279], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1520], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1521],
        yz_eP 0 [yz_fk1521], yz_eP 0 [yz_fk59], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n118 : BndCert :=
  (.branch (.pos ⟨(-2), 1, 0⟩)
  yz_n117
  yz_n118_leaf2)

/-- Defining equation for `yz_n118`. -/
lemma yz_n118_def : yz_n118 =
  (.branch (.pos ⟨(-2), 1, 0⟩)
  yz_n117
  yz_n118_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n119 : BndCert :=
  (.branch (.pos ⟨(-1), (-1), 1⟩)
    yz_n114
    yz_n118)

/-- Defining equation for `yz_n119`. -/
lemma yz_n119_def : yz_n119 =
  (.branch (.pos ⟨(-1), (-1), 1⟩)
    yz_n114
    yz_n118) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def certDiff4YZ : BndCert :=
  (.branch (.pos ⟨1, 1, (-1)⟩)
  yz_n52
  yz_n119)

/-- Defining equation for `certDiff4YZ`. -/
lemma certDiff4YZ_def : certDiff4YZ =
  (.branch (.pos ⟨1, 1, (-1)⟩)
  yz_n52
  yz_n119) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def sumBoundsAccYZ (acc : ℤ) : List ActiveEntry → ℤ
  | [] => acc
  | e :: es => sumBoundsAccYZ (acc + e.bound) es

private lemma sumBoundsAccYZ_eq (acc : ℤ) :
    ∀ es : List ActiveEntry, sumBoundsAccYZ acc es = acc + (es.map ActiveEntry.bound).sum
  | [] => by simp [sumBoundsAccYZ]
  | e :: es => by
    simp only [sumBoundsAccYZ, List.map_cons, List.sum_cons]
    rw [sumBoundsAccYZ_eq (acc + e.bound) es]
    ring

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def checkEntriesAccYZ (ctx : List LinAtom) : SymPoly → List ActiveEntry → Bool
  | [], [] => true
  | t :: ts, e :: es =>
      if checkTermEntry ctx t e then checkEntriesAccYZ ctx ts es else false
  | _, _ => false

private lemma checkEntriesAccYZ_eq (ctx : List LinAtom) :
    ∀ (ts : SymPoly) (es : List ActiveEntry), checkEntriesAccYZ ctx ts es = checkEntries ctx ts es
  | [], [] => rfl
  | t :: ts, e :: es => by
    simp only [checkEntriesAccYZ, checkEntries]
    split <;> rename_i h
    · simp [h, checkEntriesAccYZ_eq]
    · simp [h]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

private lemma checkEntries_append (ctx : List LinAtom) :
    ∀ (P₁ P₂ : SymPoly) (e₁ e₂ : List ActiveEntry),
      P₁.length = e₁.length →
      checkEntries ctx (P₁ ++ P₂) (e₁ ++ e₂) =
        (checkEntries ctx P₁ e₁ && checkEntries ctx P₂ e₂)
  | [], P₂, [], e₂, _ => by simp [checkEntries]
  | t :: P₁, P₂, e :: e₁, e₂, hlen => by
    simp only [List.cons_append, checkEntries, Bool.and_assoc]
    rw [checkEntries_append ctx P₁ P₂ e₁ e₂ (Nat.succ.inj hlen)]
  | [], _, _ :: _, _, hlen => by simp at hlen
  | _ :: _, _, [], _, hlen => by simp at hlen

private lemma checkEntries_eq_false (ctx : List LinAtom) :
    ∀ (P : SymPoly) (es : List ActiveEntry), P.length ≠ es.length → checkEntries ctx P es = false
  | [], [], h => (h rfl).elim
  | _ :: P, _ :: es, h => by
    simp only [checkEntries, Bool.and_eq_false_iff]
    right
    exact checkEntries_eq_false ctx P es (fun heq ↦ h (congrArg Nat.succ heq))
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

private lemma checkEntries_split (k : Nat) (ctx : List LinAtom) (P : SymPoly)
    (es : List ActiveEntry) :
    (checkEntries ctx (P.take k) (es.take k) && checkEntries ctx (P.drop k) (es.drop k)) =
      checkEntries ctx P es := by
  by_cases hlen : P.length = es.length
  · have htk : (P.take k).length = (es.take k).length := by simp [hlen]
    conv_rhs => rw [← List.take_append_drop k P, ← List.take_append_drop k es]
    rw [checkEntries_append ctx _ _ _ _ htk]
  · rw [checkEntries_eq_false ctx P es hlen, Bool.and_eq_false_iff]
    have h1 : (P.take k).length ≠ (es.take k).length ∨ (P.drop k).length ≠ (es.drop k).length := by
      simp only [List.length_take, List.length_drop]; omega
    rcases h1 with h | h
    · left; exact checkEntries_eq_false ctx _ _ h
    · right; exact checkEntries_eq_false ctx _ _ h

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def checkEntries40YZ (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) : Bool :=
  checkEntriesAccYZ ctx (P.take 40) (es.take 40) && checkEntriesAccYZ ctx (P.drop 40) (es.drop 40)

private lemma checkEntries40YZ_eq (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) :
    checkEntries40YZ ctx P es = checkEntries ctx P es := by
  simp only [checkEntries40YZ, checkEntriesAccYZ_eq, checkEntries_split 40]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def checkEntries80YZ (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) : Bool :=
  checkEntries40YZ ctx (P.take 80) (es.take 80) && checkEntries40YZ ctx (P.drop 80) (es.drop 80)

private lemma checkEntries80YZ_eq (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) :
    checkEntries80YZ ctx P es = checkEntries ctx P es := by
  simp only [checkEntries80YZ, checkEntries40YZ_eq, checkEntries_split 80]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def checkEntriesChunkedYZ (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) :
    Bool :=
  checkEntries80YZ ctx (P.take 160) (es.take 160) && checkEntries80YZ ctx (P.drop 160) (es.drop 160)

private lemma checkEntriesChunkedYZ_eq (ctx : List LinAtom) (P : SymPoly) (es : List ActiveEntry) :
    checkEntriesChunkedYZ ctx P es = checkEntries ctx P es := by
  simp only [checkEntriesChunkedYZ, checkEntries80YZ_eq, checkEntries_split 160]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def sumBounds40YZ (es : List ActiveEntry) : ℤ :=
  sumBoundsAccYZ 0 (es.take 40) + sumBoundsAccYZ 0 (es.drop 40)

private lemma sumBounds40YZ_eq (es : List ActiveEntry) :
    sumBounds40YZ es = (es.map ActiveEntry.bound).sum := by
  simp only [sumBounds40YZ, sumBoundsAccYZ_eq, zero_add]
  conv_rhs => rw [← List.take_append_drop 40 es]
  simp only [List.map_append, List.sum_append]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def sumBounds80YZ (es : List ActiveEntry) : ℤ :=
  sumBounds40YZ (es.take 80) + sumBounds40YZ (es.drop 80)

private lemma sumBounds80YZ_eq (es : List ActiveEntry) :
    sumBounds80YZ es = (es.map ActiveEntry.bound).sum := by
  simp only [sumBounds80YZ, sumBounds40YZ_eq]
  conv_rhs => rw [← List.take_append_drop 80 es]
  simp only [List.map_append, List.sum_append]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def sumBoundsChunkedYZ (es : List ActiveEntry) : ℤ :=
  sumBounds80YZ (es.take 160) + sumBounds80YZ (es.drop 160)

private lemma sumBoundsChunkedYZ_eq (es : List ActiveEntry) :
    sumBoundsChunkedYZ es = (es.map ActiveEntry.bound).sum := by
  simp only [sumBoundsChunkedYZ, sumBounds80YZ_eq]
  conv_rhs => rw [← List.take_append_drop 160 es]
  simp only [List.map_append, List.sum_append]

/-- Chunked branch-and-bound certificate checker for `certDiff4YZ`. -/
@[expose] def bndCertCheckYZ (lb : ℤ) (ctx : List LinAtom) : BndCert → Bool
  | .leaf infeas entries =>
      farkasValid ctx infeas ||
        (checkEntriesChunkedYZ ctx polyDiff4YZVal entries &&
          decide (lb ≤ sumBoundsChunkedYZ entries))
  | .branch atom left right =>
      bndCertCheckYZ lb (atom :: ctx) left &&
        bndCertCheckYZ lb (atom.negate :: ctx) right

/-- Equivalence of `bndCertCheckYZ` with `BndCert.check`. -/
theorem bndCertCheckYZ_eq (lb : ℤ) :
    ∀ (cert : BndCert) (ctx : List LinAtom),
      bndCertCheckYZ lb ctx cert = cert.check polyDiff4YZVal lb ctx
  | .leaf infeas entries, ctx => by
    simp only [bndCertCheckYZ, BndCert.check, checkEntriesChunkedYZ_eq, sumBoundsChunkedYZ_eq]
  | .branch atom left right, ctx => by
    simp only [bndCertCheckYZ, BndCert.check,
      bndCertCheckYZ_eq lb left, bndCertCheckYZ_eq lb right]

/-- Branch step lemma for `bndCertCheckYZ`. -/
lemma bndCertCheckYZ_branch {lb : ℤ} {ctx : List LinAtom}
    {atom : LinAtom} {left right : BndCert}
    (hl : bndCertCheckYZ lb (atom :: ctx) left = true)
    (hr : bndCertCheckYZ lb (atom.negate :: ctx) right = true) :
    bndCertCheckYZ lb ctx (.branch atom left right) = true := by
  simp [bndCertCheckYZ, hl, hr]

end Papers.arxiv_2410_15329
