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

public import Papers.arxiv_2410_15329.CertYZPart12

/-!
# Auxiliary Certificate Subtrees (Part 13) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk693 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩),
    (3, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk694 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-3), 1⟩), (1, .pos ⟨5, 3, (-5)⟩), (4, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk695 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 2, (-4)⟩), (2, .nonneg ⟨2, (-1), 0⟩), (4, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk696 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 3, (-3)⟩), (1, .nonneg ⟨3, (-3), 1⟩), (2, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk697 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk698 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨3, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩), (4, .nonneg ⟨2, 0, (-1)⟩),
    (3, .nonneg ⟨1, 4, (-4)⟩), (12, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk699 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, 6, (-6)⟩), (2, .nonneg ⟨3, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (4, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk700 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), (-2), 2⟩), (1, .pos ⟨(-3), 2, 0⟩), (2, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk701 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, 5, (-5)⟩), (5, .nonneg ⟨3, (-3), 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (10, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk702 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, 1, (-3)⟩), (1, .nonneg ⟨2, (-1), 0⟩),
    (3, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk703 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-2)⟩), (2, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk704 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨4, 2, (-4)⟩), (2, .pos ⟨0, (-1), 1⟩), (2, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk705 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨2, (-1), 0⟩), (2, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk706 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk707 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk708 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨4, (-1), (-2)⟩),
    (2, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk709 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, (-2), (-1)⟩), (1, .pos ⟨(-3), 2, 0⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk710 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨5, (-3), (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk711 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 3, (-1)⟩), (1, .pos ⟨(-1), (-3), 3⟩), (2, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk712 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-3), (-1)⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (2, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk713 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-3), 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk714 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨0, 9, (-7)⟩), (1, .pos ⟨1, 0, 0⟩), (9, .nonneg ⟨3, (-2), 0⟩),
    (14, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk715 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, 8, (-6)⟩), (4, .nonneg ⟨3, (-2), 0⟩), (6, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk716 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, (-2), 0⟩), (1, .pos ⟨(-4), 4, (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk717 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 2, (-3)⟩), (1, .nonneg ⟨3, (-2), 0⟩), (3, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk718 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨5, 3, (-5)⟩), (3, .nonneg ⟨3, (-2), 0⟩),
    (10, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk719 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 3, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨3, (-2), 0⟩),
    (6, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk720 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, 9, (-7)⟩), (1, .pos ⟨1, 0, 0⟩), (9, .nonneg ⟨3, (-2), 0⟩),
    (14, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk721 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-2), 0⟩), (1, .nonneg ⟨1, 4, (-4)⟩),
    (4, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk722 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 2, (-2)⟩), (1, .nonneg ⟨3, (-2), 0⟩), (2, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk723 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨1, 5, (-5)⟩), (3, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨3, (-2), 0⟩),
    (10, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk724 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨5, 3, (-5)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨3, (-2), 0⟩),
    (10, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk725 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨1, 2, (-2)⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk726 : List (ℕ × LinAtom) :=
  [
    (7, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 0, 0⟩), (5, .pos ⟨(-7), 7, (-1)⟩),
    (16, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk727 : List (ℕ × LinAtom) :=
  [
    (6, .nonneg ⟨0, (-5), 3⟩), (4, .pos ⟨1, 0, 0⟩), (5, .pos ⟨(-8), 6, 0⟩),
    (18, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk728 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-6), 6, (-1)⟩), (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨0, (-1), 1⟩),
    (3, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk729 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 5, 0⟩),
    (3, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk730 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨0, (-5), 3⟩), (7, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-5), 3, 0⟩),
    (9, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk731 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-4), 4, (-1)⟩), (6, .pos ⟨1, 1, (-1)⟩),
    (1, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk732 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-9), 7, 0⟩), (7, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 0, 0⟩),
    (21, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk733 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-6), 5, 0⟩), (3, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk734 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 2, (-2)⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk735 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨2, 4, (-4)⟩), (6, .pos ⟨1, 1, (-1)⟩),
    (4, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk736 : List (ℕ × LinAtom) :=
  [
    (7, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-7), 7, (-1)⟩),
    (16, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk737 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨0, (-1), 1⟩), (3, .nonneg ⟨2, 0, (-1)⟩),
    (1, .nonneg ⟨(-6), 6, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk738 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨(-4), 4, (-1)⟩), (6, .pos ⟨1, 1, (-1)⟩),
    (1, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk739 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨0, (-5), 3⟩), (7, .pos ⟨1, 0, 0⟩), (9, .nonneg ⟨2, 0, (-1)⟩),
    (5, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n47_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk100
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk100
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk96, yz_fk1, yz_fk58, yz_fk100
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk96, yz_fk1, yz_fk58, yz_fk368
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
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
            yz_fk47, yz_fk56, yz_fk11, yz_fk77, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk693, yz_fk49, yz_fk694
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk693, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk695
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk696
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk77, yz_fk24, yz_fk380, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk77, yz_fk24, yz_fk380, yz_fk500
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk46, yz_fk697, yz_fk380, yz_fk527
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk698], yz_eN (-1),
        yz_eP 0 [yz_fk699], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk700], yz_eP 0 [yz_fk700],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk701],
        yz_eP 0 [yz_fk696], yz_eP 0 [yz_fk696], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk386], yz_eP 0 [yz_fk386], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk702],
        yz_eP 0 [yz_fk702], yz_eP 0 [yz_fk703], yz_eP 0 [yz_fk703],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk704], yz_eP 0 [yz_fk77],
        yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk705],
        yz_eP 0 [yz_fk705], yz_eP 0 [yz_fk706], yz_eP 0 [yz_fk706],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk707], yz_eP 0 [yz_fk707],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eP 0 [yz_fk708], yz_eP 0 [yz_fk707],
        yz_eP 0 [yz_fk707], yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk394],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk709],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk495], yz_eP 0 [yz_fk495],
        yz_eP 0 [yz_fk100], yz_eP 0 [yz_fk397], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk77], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk710], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk101], yz_eP 0 [yz_fk101], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n47_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk96, yz_fk1, yz_fk58, yz_fk368
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk100, yz_fk37, yz_fk49, yz_fk401
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk100, yz_fk37, yz_fk49, yz_fk402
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
            yz_fk47, yz_fk56, yz_fk103, yz_fk47, yz_fk370, yz_fk402
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk103, yz_fk47, yz_fk370, yz_fk404
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk77, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk693, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk695
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk77, yz_fk24, yz_fk380, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk77, yz_fk24, yz_fk380, yz_fk500
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk46, yz_fk697, yz_fk380, yz_fk527
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk700], yz_eP 0 [yz_fk700], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eP 0 [yz_fk711], yz_eP 0 [yz_fk711],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk386], yz_eP 0 [yz_fk386],
        yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk175], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk702], yz_eP 0 [yz_fk702], yz_eP 0 [yz_fk703],
        yz_eP 0 [yz_fk703], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk704],
        yz_eP 0 [yz_fk77], yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk504],
        yz_eP 0 [yz_fk705], yz_eP 0 [yz_fk705], yz_eP 0 [yz_fk706],
        yz_eP 0 [yz_fk706], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk707],
        yz_eP 0 [yz_fk707], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eP 0 [yz_fk708],
        yz_eP 0 [yz_fk707], yz_eP 0 [yz_fk707], yz_eP 0 [yz_fk394],
        yz_eP 0 [yz_fk394], yz_eN (-1), yz_eP 0 [yz_fk712], yz_eN (-1),
        yz_eP 0 [yz_fk709], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk495],
        yz_eP 0 [yz_fk495], yz_eP 0 [yz_fk406], yz_eP 0 [yz_fk397],
        yz_eP 0 [yz_fk407], yz_eP 0 [yz_fk407], yz_eN (-1),
        yz_eP 0 [yz_fk77], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk713], yz_eP 0 [yz_fk713], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk399], yz_eN (-1), yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n47 : BndCert :=
  (.branch (.nonneg ⟨3, (-3), 1⟩)
  yz_n47_leaf1
  yz_n47_leaf2)

/-- Defining equation for `yz_n47`. -/
lemma yz_n47_def : yz_n47 =
  (.branch (.nonneg ⟨3, (-3), 1⟩)
  yz_n47_leaf1
  yz_n47_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n48_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk714
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk420
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk40, yz_fk51, yz_fk421, yz_fk409, yz_fk51, yz_fk715
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk420
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk423, yz_fk49, yz_fk424
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk369
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk425, yz_fk716
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk77, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk562, yz_fk413, yz_fk24, yz_fk562, yz_fk717
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk693, yz_fk49, yz_fk718
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk693, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk695
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk719
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk77, yz_fk24, yz_fk380, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk77, yz_fk24, yz_fk380, yz_fk500
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk46, yz_fk697, yz_fk380, yz_fk527
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_eP 0 [yz_fk720], yz_eP 0 [yz_fk721],
        yz_eP 0 [yz_fk722], yz_eP 0 [yz_fk722], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk723],
        yz_eP 0 [yz_fk719], yz_eP 0 [yz_fk719], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eP 0 [yz_fk77], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk96], yz_eP 0 [yz_fk96],
        yz_eP 0 [yz_fk702], yz_eP 0 [yz_fk702], yz_eP 0 [yz_fk703],
        yz_eP 0 [yz_fk703], yz_eP 0 [yz_fk724], yz_eN (-1),
        yz_eP 0 [yz_fk704], yz_eP 0 [yz_fk77], yz_eP 0 [yz_fk504],
        yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk705], yz_eP 0 [yz_fk705],
        yz_eP 0 [yz_fk706], yz_eP 0 [yz_fk706], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk707], yz_eP 0 [yz_fk707], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1),
        yz_eP 0 [yz_fk708], yz_eP 0 [yz_fk707], yz_eP 0 [yz_fk707],
        yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk394], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk495],
        yz_eP 0 [yz_fk495], yz_eP 0 [yz_fk420], yz_eP 0 [yz_fk397],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk77],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk55],
        yz_eP 0 [yz_fk55], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk710], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk98],
        yz_eP 0 [yz_fk98], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n48 : BndCert :=
  (.branch (.pos ⟨(-3), 2, 0⟩)
  yz_n47
  yz_n48_leaf2)

/-- Defining equation for `yz_n48`. -/
lemma yz_n48_def : yz_n48 =
  (.branch (.pos ⟨(-3), 2, 0⟩)
  yz_n47
  yz_n48_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n49_leaf2 : BndCert :=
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
            yz_fk40, yz_fk48, yz_fk366, yz_fk725, yz_fk49, yz_fk443
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk40, yz_fk51, yz_fk421, yz_fk409, yz_fk51, yz_fk553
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
            yz_fk1, yz_fk49, yz_fk3, yz_fk40, yz_fk445, yz_fk554
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk447, yz_fk49, yz_fk726
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk447, yz_fk49, yz_fk449
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk451
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk727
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
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk728
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk729
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk730, yz_fk731
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk730, yz_fk732
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk77, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk562, yz_fk413, yz_fk24, yz_fk562, yz_fk458
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk562, yz_fk13, yz_fk2, yz_fk519, yz_fk733
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk693, yz_fk49, yz_fk459
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk693, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk695
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk460
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk77, yz_fk24, yz_fk380, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk77, yz_fk24, yz_fk380, yz_fk500
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk46, yz_fk697, yz_fk380, yz_fk527
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_eP 0 [yz_fk84], yz_eP 0 [yz_fk84],
        yz_eP 0 [yz_fk734], yz_eP 0 [yz_fk734], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk463],
        yz_eN (-1), yz_eP 0 [yz_fk566], yz_eP 0 [yz_fk465],
        yz_eP 0 [yz_fk460], yz_eP 0 [yz_fk460], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eP 0 [yz_fk466], yz_eN (-1),
        yz_eP 0 [yz_fk735], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk463], yz_eN (-1), yz_eP 0 [yz_fk569],
        yz_eP 0 [yz_fk469], yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eP 0 [yz_fk77], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk470], yz_eP 0 [yz_fk470],
        yz_eP 0 [yz_fk702], yz_eP 0 [yz_fk702], yz_eP 0 [yz_fk703],
        yz_eP 0 [yz_fk703], yz_eP 0 [yz_fk471], yz_eN (-1),
        yz_eP 0 [yz_fk704], yz_eP 0 [yz_fk77], yz_eP 0 [yz_fk504],
        yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk705], yz_eP 0 [yz_fk705],
        yz_eP 0 [yz_fk706], yz_eP 0 [yz_fk706], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk707], yz_eP 0 [yz_fk707], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk472],
        yz_eP 0 [yz_fk708], yz_eP 0 [yz_fk707], yz_eP 0 [yz_fk707],
        yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk394], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk495],
        yz_eP 0 [yz_fk495], yz_eP 0 [yz_fk441], yz_eP 0 [yz_fk397],
        yz_eP 0 [yz_fk736], yz_eN (-1), yz_eP 0 [yz_fk474],
        yz_eP 0 [yz_fk77], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk737], yz_eN (-1),
        yz_eP 0 [yz_fk738], yz_eP 0 [yz_fk710], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk739], yz_eP 0 [yz_fk739], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n49 : BndCert :=
  (.branch (.pos ⟨0, 5, (-3)⟩)
  yz_n48
  yz_n49_leaf2)

/-- Defining equation for `yz_n49`. -/
lemma yz_n49_def : yz_n49 =
  (.branch (.pos ⟨0, 5, (-3)⟩)
  yz_n48
  yz_n49_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n50 : BndCert :=
  (.branch (.pos ⟨2, 0, (-1)⟩)
    yz_n46
    yz_n49)

/-- Defining equation for `yz_n50`. -/
lemma yz_n50_def : yz_n50 =
  (.branch (.pos ⟨2, 0, (-1)⟩)
    yz_n46
    yz_n49) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n51 : BndCert :=
  (.branch (.pos ⟨(-2), 0, 1⟩)
    yz_n32
    yz_n50)

/-- Defining equation for `yz_n51`. -/
lemma yz_n51_def : yz_n51 =
  (.branch (.pos ⟨(-2), 0, 1⟩)
    yz_n32
    yz_n50) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n52 : BndCert :=
  (.branch (.pos ⟨(-2), 1, 0⟩)
    yz_n26
    yz_n51)

/-- Defining equation for `yz_n52`. -/
lemma yz_n52_def : yz_n52 =
  (.branch (.pos ⟨(-2), 1, 0⟩)
    yz_n26
    yz_n51) := rfl

end Papers.arxiv_2410_15329
