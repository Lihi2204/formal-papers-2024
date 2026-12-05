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

public import Papers.arxiv_2410_15329.CertXYPart22

/-!
# Auxiliary Certificate Subtrees (Part 23) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk819 : List (ℕ × LinAtom) :=
  [
    (15, .nonneg ⟨(-5), 1, 3⟩), (2, .pos ⟨1, 0, 0⟩), (5, .pos ⟨5, (-3), (-1)⟩),
    (8, .pos ⟨6, 0, (-5)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk820 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-1), (-3)⟩), (1, .nonneg ⟨(-5), 1, 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk821 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨3, 1, (-3)⟩), (1, .pos ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk822 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨3, 1, (-3)⟩), (1, .nonneg ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk823 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, (-5), 3⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨3, 1, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk824 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨3, 1, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk825 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨1, (-4), 2⟩), (3, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk826 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (16, .pos ⟨(-1), 1, 0⟩), (5, .pos ⟨3, 1, (-3)⟩),
    (3, .nonneg ⟨0, (-7), 5⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk827 : List (ℕ × LinAtom) :=
  [(6, .pos ⟨(-1), 1, 0⟩), (2, .pos ⟨3, 1, (-3)⟩), (1, .nonneg ⟨0, (-8), 6⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk828 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, 1, (-2)⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-6), 4⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk829 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 3⟩), (1, .pos ⟨3, 1, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk830 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨9, 0, (-7)⟩), (1, .pos ⟨1, 0, 0⟩), (7, .pos ⟨(-1), 1, 0⟩),
    (7, .nonneg ⟨(-3), (-1), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk831 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨(-3), (-1), 3⟩), (1, .pos ⟨8, 0, (-6)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk832 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 3⟩), (1, .pos ⟨3, 1, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk833 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 5, (-5)⟩), (1, .pos ⟨5, (-3), (-1)⟩), (2, .nonneg ⟨(-3), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk834 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 6, (-6)⟩), (1, .nonneg ⟨(-5), 1, 3⟩), (3, .pos ⟨5, (-3), (-1)⟩),
    (4, .nonneg ⟨(-3), (-1), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk835 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨(-5), (-3), 5⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk836 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-3), (-1), 3⟩), (1, .nonneg ⟨5, (-1), (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk837 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨9, 0, (-7)⟩), (1, .nonneg ⟨(-2), (-1), 2⟩), (7, .nonneg ⟨(-5), 1, 3⟩),
    (2, .pos ⟨5, (-3), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk838 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-2), (-1), 2⟩), (1, .pos ⟨1, 0, 0⟩), (5, .pos ⟨(-1), 1, 0⟩),
    (2, .nonneg ⟨5, (-1), (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk839 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-1), (-3)⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk840 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-1), (-3)⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk841 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨5, (-1), (-3)⟩), (3, .nonneg ⟨(-1), (-2), 2⟩), (1, .pos ⟨1, 0, 0⟩),
    (8, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk842 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-1), (-3)⟩), (1, .pos ⟨1, (-5), 3⟩), (6, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk843 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-1), (-3)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (6, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk844 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨5, (-1), (-3)⟩), (3, .nonneg ⟨1, (-4), 2⟩), (1, .pos ⟨1, 0, 0⟩),
    (14, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk845 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨5, (-1), (-3)⟩), (3, .pos ⟨(-1), (-2), 2⟩), (1, .pos ⟨1, 0, 0⟩),
    (8, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk846 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨5, (-1), (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (26, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨0, (-7), 5⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk847 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨5, (-1), (-3)⟩), (10, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-8), 6⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk848 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨5, (-1), (-3)⟩), (2, .pos ⟨1, 0, 0⟩), (22, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨0, (-6), 4⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk849 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨5, (-1), (-3)⟩), (2, .pos ⟨1, 0, 0⟩), (10, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨(-4), (-2), 4⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk850 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-1), (-3)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-3), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk851 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨5, (-1), (-3)⟩), (3, .pos ⟨(-2), (-1), 2⟩), (1, .pos ⟨1, 0, 0⟩),
    (5, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n67_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk0, xy_fk765, xy_fk819
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk61, xy_fk9, xy_fk767, xy_fk768
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk820
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk820
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk81, xy_fk33, xy_fk774, xy_fk820
          ],
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk821
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk775, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk822, xy_fk40, xy_fk291, xy_fk768
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk778, xy_fk777, xy_fk291, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk84, xy_fk291, xy_fk823
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk782],
        xy_eP 0 [xy_fk782], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eN (-1), xy_eP 0 [xy_fk824], xy_eN (-1), xy_eP 0 [xy_fk825],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk786],
        xy_eP 0 [xy_fk786], xy_eN (-1), xy_eP 0 [xy_fk824],
        xy_eP 0 [xy_fk787], xy_eP 0 [xy_fk787], xy_eP 0 [xy_fk824],
        xy_eN (-1), xy_eP 0 [xy_fk826], xy_eP 0 [xy_fk789], xy_eN (-1),
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk821], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk827], xy_eP 0 [xy_fk828], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk793], xy_eP 0 [xy_fk793],
        xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk795],
        xy_eP 0 [xy_fk795], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk797],
        xy_eP 0 [xy_fk797], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk798],
        xy_eN (-1), xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk799], xy_eP 0 [xy_fk800],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk822], xy_eP 0 [xy_fk802],
        xy_eP 0 [xy_fk829], xy_eP 0 [xy_fk829], xy_eP 0 [xy_fk804],
        xy_eP 0 [xy_fk804], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk800], xy_eP 0 [xy_fk805], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk806], xy_eP 0 [xy_fk806],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1)])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n67_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk0, xy_fk765, xy_fk819
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk61, xy_fk9, xy_fk767, xy_fk768
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk820
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk820
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk81, xy_fk33, xy_fk774, xy_fk820
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk81, xy_fk33, xy_fk774, xy_fk830
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk764, xy_fk42, xy_fk774, xy_fk831
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk775, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk832
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk833
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk778, xy_fk777, xy_fk291, xy_fk21
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk778, xy_fk777, xy_fk291, xy_fk834
          ],
        xy_e0, xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk782], xy_eP 0 [xy_fk782], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk783], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk825], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk786], xy_eP 0 [xy_fk786], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk787], xy_eP 0 [xy_fk787], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk789], xy_eN (-1), xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eN (-1),
        xy_eP 0 [xy_fk828], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk793], xy_eP 0 [xy_fk793], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk795],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk797],
        xy_eP 0 [xy_fk797], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk798],
        xy_eN (-1), xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk799], xy_eP 0 [xy_fk800],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eN (-1), xy_eP 0 [xy_fk802], xy_eN (-1),
        xy_eP 0 [xy_fk835], xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk804],
        xy_eP 0 [xy_fk832], xy_eP 0 [xy_fk832], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk800], xy_eP 0 [xy_fk805], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk806], xy_eP 0 [xy_fk806],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk836], xy_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n67 : BndCert :=
  (.branch (.pos ⟨3, 1, (-3)⟩)
  xy_n67_leaf1
  xy_n67_leaf2)

/-- Defining equation for `xy_n67`. -/
lemma xy_n67_def : xy_n67 =
  (.branch (.pos ⟨3, 1, (-3)⟩)
  xy_n67_leaf1
  xy_n67_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n68_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk0, xy_fk765, xy_fk819
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk61, xy_fk9, xy_fk767, xy_fk768
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk820
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk808
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk820
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk81, xy_fk33, xy_fk774, xy_fk820
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk81, xy_fk33, xy_fk774, xy_fk837
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk764, xy_fk42, xy_fk774, xy_fk810
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk775, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk811
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk40, xy_fk812, xy_fk813
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk814
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk84, xy_fk291, xy_fk815
          ],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk782],
        xy_eP 0 [xy_fk782], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk786], xy_eP 0 [xy_fk786],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk791], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk816],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790],
        xy_eN (-1), xy_eP 0 [xy_fk85], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk793], xy_eP 0 [xy_fk793],
        xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk795],
        xy_eP 0 [xy_fk795], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk797],
        xy_eP 0 [xy_fk797], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk798],
        xy_eN (-1), xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk799], xy_eP 0 [xy_fk800],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk811],
        xy_eP 0 [xy_fk811], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk800],
        xy_eP 0 [xy_fk817], xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk806], xy_eP 0 [xy_fk806], xy_eP 0 [xy_fk818],
        xy_eP 0 [xy_fk818], xy_eP 0 [xy_fk838], xy_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n68 : BndCert :=
  (.branch (.pos ⟨2, 1, (-2)⟩)
  xy_n67
  xy_n68_leaf2)

/-- Defining equation for `xy_n68`. -/
lemma xy_n68_def : xy_n68 =
  (.branch (.pos ⟨2, 1, (-2)⟩)
  xy_n67
  xy_n68_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n69_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk61, xy_fk9, xy_fk767, xy_fk768
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk839
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk775, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk840, xy_fk40, xy_fk291, xy_fk768
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk841, xy_fk777, xy_fk291, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk84, xy_fk291, xy_fk842
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk782],
        xy_eP 0 [xy_fk782], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eN (-1), xy_eP 0 [xy_fk843], xy_eN (-1), xy_eP 0 [xy_fk844],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk786],
        xy_eP 0 [xy_fk786], xy_eN (-1), xy_eP 0 [xy_fk843],
        xy_eP 0 [xy_fk845], xy_eP 0 [xy_fk845], xy_eP 0 [xy_fk843],
        xy_eN (-1), xy_eP 0 [xy_fk846], xy_eP 0 [xy_fk789], xy_eN (-1),
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk839], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk847], xy_eP 0 [xy_fk848], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk793], xy_eP 0 [xy_fk793],
        xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk795],
        xy_eP 0 [xy_fk795], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk797],
        xy_eP 0 [xy_fk797], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk798],
        xy_eN (-1), xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk799], xy_eP 0 [xy_fk800],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk840], xy_eP 0 [xy_fk849],
        xy_eP 0 [xy_fk850], xy_eP 0 [xy_fk850], xy_eP 0 [xy_fk804],
        xy_eP 0 [xy_fk804], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk800], xy_eP 0 [xy_fk851], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk806], xy_eP 0 [xy_fk806],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n69 : BndCert :=
  (.branch (.nonneg ⟨(-5), 1, 3⟩)
  xy_n68
  xy_n69_leaf2)

/-- Defining equation for `xy_n69`. -/
lemma xy_n69_def : xy_n69 =
  (.branch (.nonneg ⟨(-5), 1, 3⟩)
  xy_n68
  xy_n69_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n70 : BndCert :=
  (.branch (.nonneg ⟨(-5), 3, 1⟩)
    xy_n66
    xy_n69)

/-- Defining equation for `xy_n70`. -/
lemma xy_n70_def : xy_n70 =
  (.branch (.nonneg ⟨(-5), 3, 1⟩)
    xy_n66
    xy_n69) := rfl

end Papers.arxiv_2410_15329
