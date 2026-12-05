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

public import Papers.arxiv_2410_15329.CertYZPart6

/-!
# Auxiliary Certificate Subtrees (Part 7) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk440 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk441 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (3, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk442 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨1, 2, (-2)⟩),
    (3, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk443 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-2), 3, (-1)⟩), (2, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk444 : List (ℕ × LinAtom) :=
  [
    (6, .pos ⟨(-2), 0, 1⟩), (4, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨0, 8, (-6)⟩),
    (12, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk445 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-2), (-1), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk446 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 1, (-3)⟩), (2, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨0, (-5), 3⟩),
    (1, .pos ⟨(-1), 4, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk447 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (3, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk448 : List (ℕ × LinAtom) :=
  [
    (7, .nonneg ⟨5, 1, (-3)⟩), (4, .pos ⟨(-2), 0, 1⟩), (7, .nonneg ⟨0, (-5), 3⟩),
    (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-7), 7, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk449 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-6), 4, 0⟩), (6, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk450 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-4), 2, 0⟩), (2, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk451 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-5), 5, (-1)⟩), (5, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk452 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨5, 1, (-3)⟩), (3, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨(-8), 6, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk453 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨5, 1, (-3)⟩), (2, .pos ⟨(-2), 0, 1⟩), (2, .pos ⟨(-6), 6, (-1)⟩),
    (3, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk454 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨5, 1, (-3)⟩), (5, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 0, 0⟩),
    (4, .pos ⟨(-7), 5, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk455 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨5, 1, (-3)⟩), (3, .nonneg ⟨0, (-5), 3⟩), (5, .pos ⟨1, 0, 0⟩),
    (4, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk456 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-2), 0, 1⟩), (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-4), 4, (-1)⟩),
    (6, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk457 : List (ℕ × LinAtom) :=
  [
    (7, .nonneg ⟨5, 1, (-3)⟩), (4, .pos ⟨(-9), 7, 0⟩), (7, .nonneg ⟨0, (-5), 3⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk458 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 2, (-3)⟩), (1, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk459 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (16, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨5, 3, (-5)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk460 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 3, (-3)⟩), (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk461 : List (ℕ × LinAtom) :=
  [
    (13, .nonneg ⟨5, 1, (-3)⟩), (5, .nonneg ⟨0, (-5), 3⟩), (7, .pos ⟨1, 0, 0⟩),
    (12, .pos ⟨(-6), 1, 2⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk462 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 2, (-2)⟩),
    (3, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk463 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk464 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 8, (-6)⟩), (6, .pos ⟨(-2), 0, 1⟩), (4, .nonneg ⟨0, (-5), 3⟩),
    (12, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk465 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, 5, (-5)⟩), (5, .nonneg ⟨0, (-5), 3⟩), (7, .pos ⟨1, 0, 0⟩),
    (10, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk466 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨3, 5, (-5)⟩), (5, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (10, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk467 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-2), 0, 1⟩), (2, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨2, 4, (-4)⟩),
    (6, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk468 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 1, (-3)⟩), (2, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨(-1), 4, (-2)⟩),
    (1, .nonneg ⟨0, (-5), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk469 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨2, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk470 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-3), 2, 0⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk471 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨0, (-5), 3⟩), (3, .nonneg ⟨5, 3, (-5)⟩), (1, .pos ⟨1, 0, 0⟩),
    (16, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk472 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨3, 2, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk473 : List (ℕ × LinAtom) :=
  [
    (7, .nonneg ⟨5, 1, (-3)⟩), (4, .pos ⟨(-2), 0, 1⟩), (7, .nonneg ⟨0, (-5), 3⟩),
    (1, .pos ⟨1, 0, 0⟩), (4, .nonneg ⟨(-7), 7, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk474 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨(-5), 5, (-1)⟩), (5, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk475 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨5, 1, (-3)⟩), (2, .pos ⟨(-2), 0, 1⟩), (3, .nonneg ⟨0, (-5), 3⟩),
    (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-6), 6, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk476 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-2), 0, 1⟩), (2, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨(-4), 4, (-1)⟩),
    (6, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk477 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨5, 1, (-3)⟩), (3, .nonneg ⟨0, (-5), 3⟩), (5, .pos ⟨1, 0, 0⟩),
    (4, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk478 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 2, (-3)⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-5), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk479 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 3, (-5)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-5), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk480 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 3, (-3)⟩), (2, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-5), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk481 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (8, .pos ⟨2, (-1), 0⟩), (3, .nonneg ⟨1, 4, (-4)⟩),
    (4, .pos ⟨(-5), (-1), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk482 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, 6, (-6)⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨2, (-1), 0⟩),
    (2, .pos ⟨(-5), (-1), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk483 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, 5, (-5)⟩), (2, .pos ⟨1, 0, 0⟩), (10, .pos ⟨2, (-1), 0⟩),
    (5, .pos ⟨(-5), (-1), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk484 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 3, (-5)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-5), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk485 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨3, 2, (-3)⟩), (1, .pos ⟨(-5), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk486 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk487 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨3, (-3), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk488 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, (-3), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk489 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-5), 3⟩),
    (3, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk490 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk491 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨3, (-3), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk492 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨4, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk493 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, (-3), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk494 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨6, (-2), (-1)⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n30_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk440
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk441
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk366, yz_fk442, yz_fk49, yz_fk443
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk40, yz_fk51, yz_fk421, yz_fk409, yz_fk51, yz_fk444
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk440
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk441
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk40, yz_fk445, yz_fk446
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk447, yz_fk49, yz_fk448
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk447, yz_fk49, yz_fk449
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk450, yz_fk451
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk450, yz_fk452
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk369
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk453
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk454
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk455, yz_fk456
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk455, yz_fk457
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk112, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk11, yz_fk82, yz_fk372, yz_fk373
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk51, yz_fk109, yz_fk58, yz_fk30
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk0, yz_fk109, yz_fk374, yz_fk375
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk412, yz_fk413, yz_fk24, yz_fk412, yz_fk458
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk108, yz_fk49, yz_fk459
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk108, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk377
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk460
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk109, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk112, yz_fk24, yz_fk380, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk112, yz_fk24, yz_fk380, yz_fk381
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk46, yz_fk111, yz_fk380, yz_fk461
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_eP 0 [yz_fk84], yz_eP 0 [yz_fk84],
        yz_eP 0 [yz_fk462], yz_eP 0 [yz_fk462], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk463],
        yz_eN (-1), yz_eP 0 [yz_fk464], yz_eP 0 [yz_fk465],
        yz_eP 0 [yz_fk460], yz_eP 0 [yz_fk460], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eP 0 [yz_fk466], yz_eN (-1),
        yz_eP 0 [yz_fk467], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk463], yz_eN (-1), yz_eP 0 [yz_fk468],
        yz_eP 0 [yz_fk469], yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eP 0 [yz_fk112], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk470], yz_eP 0 [yz_fk470],
        yz_eP 0 [yz_fk106], yz_eP 0 [yz_fk106], yz_eP 0 [yz_fk387],
        yz_eP 0 [yz_fk387], yz_eP 0 [yz_fk471], yz_eN (-1),
        yz_eP 0 [yz_fk389], yz_eP 0 [yz_fk112], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk107], yz_eP 0 [yz_fk107], yz_eP 0 [yz_fk390],
        yz_eP 0 [yz_fk390], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk391],
        yz_eP 0 [yz_fk391], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk392],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk472], yz_eP 0 [yz_fk393],
        yz_eP 0 [yz_fk391], yz_eP 0 [yz_fk391], yz_eP 0 [yz_fk394],
        yz_eP 0 [yz_fk394], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk396], yz_eP 0 [yz_fk396],
        yz_eP 0 [yz_fk441], yz_eP 0 [yz_fk397], yz_eP 0 [yz_fk473],
        yz_eN (-1), yz_eP 0 [yz_fk474], yz_eP 0 [yz_fk112],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk55],
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk475], yz_eN (-1),
        yz_eP 0 [yz_fk476], yz_eP 0 [yz_fk398], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk477], yz_eP 0 [yz_fk477], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk400], yz_eP 0 [yz_fk400],
        yz_eP 0 [yz_fk105], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n30 : BndCert :=
  (.branch (.pos ⟨0, 5, (-3)⟩)
  yz_n29
  yz_n30_leaf2)

/-- Defining equation for `yz_n30`. -/
lemma yz_n30_def : yz_n30 =
  (.branch (.pos ⟨0, 5, (-3)⟩)
  yz_n29
  yz_n30_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n31_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk369
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk112, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk11, yz_fk82, yz_fk372, yz_fk373
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk51, yz_fk109, yz_fk58, yz_fk329
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk51, yz_fk109, yz_fk58, yz_fk30
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk0, yz_fk109, yz_fk374, yz_fk375
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk412, yz_fk413, yz_fk24, yz_fk412, yz_fk478
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk108, yz_fk49, yz_fk479
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk108, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk377
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk480
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk109, yz_fk58, yz_fk329
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk109, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk112, yz_fk24, yz_fk380, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk46, yz_fk111, yz_fk380, yz_fk329
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk481], yz_eN (-1),
        yz_eP 0 [yz_fk482], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk483], yz_eP 0 [yz_fk480], yz_eP 0 [yz_fk480],
        yz_eP 0 [yz_fk172], yz_eP 0 [yz_fk172], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk171], yz_eN (-1), yz_eP 0 [yz_fk112],
        yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk175], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk106], yz_eP 0 [yz_fk106], yz_eP 0 [yz_fk387],
        yz_eP 0 [yz_fk387], yz_eP 0 [yz_fk484], yz_eP 0 [yz_fk333],
        yz_eP 0 [yz_fk389], yz_eP 0 [yz_fk112], yz_eP 0 [yz_fk333],
        yz_eN (-1), yz_eP 0 [yz_fk107], yz_eP 0 [yz_fk107],
        yz_eP 0 [yz_fk390], yz_eP 0 [yz_fk390], yz_eN (-1),
        yz_eP 0 [yz_fk333], yz_eP 0 [yz_fk391], yz_eP 0 [yz_fk391],
        yz_eP 0 [yz_fk333], yz_eN (-1), yz_eP 0 [yz_fk392],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk485], yz_eP 0 [yz_fk393],
        yz_eP 0 [yz_fk391], yz_eP 0 [yz_fk391], yz_eP 0 [yz_fk394],
        yz_eP 0 [yz_fk394], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk396], yz_eP 0 [yz_fk396],
        yz_eP 0 [yz_fk406], yz_eP 0 [yz_fk397], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk112], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk398], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk399], yz_eN (-1), yz_eP 0 [yz_fk333], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk400], yz_eP 0 [yz_fk400],
        yz_eP 0 [yz_fk105], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n31 : BndCert :=
  (.branch (.nonneg ⟨5, 1, (-3)⟩)
  yz_n30
  yz_n31_leaf2)

/-- Defining equation for `yz_n31`. -/
lemma yz_n31_def : yz_n31 =
  (.branch (.nonneg ⟨5, 1, (-3)⟩)
  yz_n30
  yz_n31_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n32_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk486, yz_fk1, yz_fk58, yz_fk368
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk487, yz_fk37, yz_fk49, yz_fk401
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk487, yz_fk37, yz_fk49, yz_fk402
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk369
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk488, yz_fk47, yz_fk370, yz_fk402
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk488, yz_fk47, yz_fk370, yz_fk404
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk112, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk11, yz_fk82, yz_fk372, yz_fk373
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk51, yz_fk109, yz_fk58, yz_fk30
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk0, yz_fk109, yz_fk374, yz_fk375
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk108, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk377
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk109, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk112, yz_fk24, yz_fk380, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk489], yz_eP 0 [yz_fk489],
        yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk490], yz_eP 0 [yz_fk490], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk106],
        yz_eP 0 [yz_fk106], yz_eP 0 [yz_fk387], yz_eP 0 [yz_fk387],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk389], yz_eP 0 [yz_fk112],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk107], yz_eP 0 [yz_fk107],
        yz_eP 0 [yz_fk390], yz_eP 0 [yz_fk390], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk391], yz_eP 0 [yz_fk391], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk392], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk396], yz_eP 0 [yz_fk396],
        yz_eP 0 [yz_fk406], yz_eP 0 [yz_fk397], yz_eP 0 [yz_fk491],
        yz_eP 0 [yz_fk491], yz_eP 0 [yz_fk492], yz_eP 0 [yz_fk492],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk55],
        yz_eP 0 [yz_fk55], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk493],
        yz_eP 0 [yz_fk493], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk399],
        yz_eP 0 [yz_fk494], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk400], yz_eP 0 [yz_fk400], yz_eP 0 [yz_fk105],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n32 : BndCert :=
  (.branch (.pos ⟨2, (-1), 0⟩)
  yz_n31
  yz_n32_leaf2)

/-- Defining equation for `yz_n32`. -/
lemma yz_n32_def : yz_n32 =
  (.branch (.pos ⟨2, (-1), 0⟩)
  yz_n31
  yz_n32_leaf2) := rfl

end Papers.arxiv_2410_15329
