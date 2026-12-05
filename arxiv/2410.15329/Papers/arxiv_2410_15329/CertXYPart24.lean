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

public import Papers.arxiv_2410_15329.CertXYPart23

/-!
# Auxiliary Certificate Subtrees (Part 24) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk852 : List (ℕ × LinAtom) :=
  [(5, .nonneg ⟨(-5), 0, 3⟩), (7, .pos ⟨1, 0, 0⟩), (3, .pos ⟨6, 0, (-5)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk853 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, (-1), (-3)⟩), (1, .nonneg ⟨(-5), 0, 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk854 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), 0, 3⟩), (1, .pos ⟨1, 1, (-1)⟩), (1, .pos ⟨4, (-1), (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk855 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), 0, 3⟩), (1, .pos ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨2, 1, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk856 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-5), 0, 3⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨8, 0, (-6)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk857 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-5), 0, 3⟩), (1, .pos ⟨3, 1, (-3)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk858 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-5), 0, 3⟩), (3, .pos ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨1, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk859 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 5, (-5)⟩), (10, .nonneg ⟨(-5), 0, 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (15, .pos ⟨3, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk860 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨1, 1, (-1)⟩),
    (1, .nonneg ⟨1, (-6), 2⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk861 : List (ℕ × LinAtom) :=
  [
    (6, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨1, 1, (-1)⟩),
    (1, .nonneg ⟨0, (-11), 5⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk862 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-5), 0, 3⟩), (1, .nonneg ⟨3, 1, (-3)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk863 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-5), (-1), 3⟩), (3, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk864 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨(-5), 0, 3⟩), (1, .pos ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk866 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨5, (-3), (-1)⟩), (1, .nonneg ⟨(-3), 1, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk867 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-4), 2, 0⟩), (2, .pos ⟨0, (-1), 1⟩), (2, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk869 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk870 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-4)⟩), (4, .pos ⟨0, (-1), 1⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk871 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (2, .pos ⟨6, 0, (-5)⟩), (5, .pos ⟨0, (-1), 1⟩),
    (5, .nonneg ⟨(-3), 1, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk872 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨4, (-2), (-1)⟩), (1, .nonneg ⟨(-3), 1, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk874 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, (-1), (-2)⟩), (1, .pos ⟨0, (-1), 1⟩), (2, .nonneg ⟨(-3), 1, 1⟩),
    (1, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk878 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨7, 0, (-5)⟩), (1, .pos ⟨1, 0, 0⟩), (5, .pos ⟨0, (-1), 1⟩),
    (5, .nonneg ⟨(-3), 1, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk880 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨8, 0, (-6)⟩), (3, .pos ⟨0, (-1), 1⟩),
    (3, .nonneg ⟨(-3), 1, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk881 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-2), (-1), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk882 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-3)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 1, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk891 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-3)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 1, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk899 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨4, (-2), (-1)⟩), (1, .nonneg ⟨(-3), 1, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk901 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk906 : List (ℕ × LinAtom) :=
  [
    (14, .pos ⟨(-3), 1, 1⟩), (7, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨9, (-7), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk907 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨8, (-6), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk908 : List (ℕ × LinAtom) :=
  [
    (10, .pos ⟨(-3), 1, 1⟩), (5, .pos ⟨2, 1, (-2)⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨6, (-5), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk909 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk910 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk911 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 1, 1⟩), (8, .pos ⟨2, 1, (-2)⟩), (3, .pos ⟨1, (-5), 3⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk912 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 1, 1⟩), (8, .pos ⟨2, 1, (-2)⟩), (3, .nonneg ⟨1, (-5), 3⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk913 : List (ℕ × LinAtom) :=
  [
    (11, .pos ⟨(-3), 1, 1⟩), (16, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨0, (-9), 7⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk914 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 1, 1⟩), (4, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, (-7), 5⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk915 : List (ℕ × LinAtom) :=
  [
    (10, .pos ⟨(-3), 1, 1⟩), (14, .pos ⟨2, 1, (-2)⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨0, (-8), 6⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk916 : List (ℕ × LinAtom) :=
  [
    (14, .pos ⟨(-3), 1, 1⟩), (7, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨9, (-7), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk917 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨6, (-6), 1⟩), (4, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨2, 1, (-2)⟩),
    (1, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk918 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨8, (-6), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk919 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨5, (-5), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk920 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨7, (-7), 1⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk921 : List (ℕ × LinAtom) :=
  [
    (10, .pos ⟨(-3), 1, 1⟩), (5, .pos ⟨2, 1, (-2)⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨6, (-5), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk922 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨(-3), (-2), 3⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk923 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 5, (-5)⟩), (2, .nonneg ⟨(-2), (-1), 2⟩), (1, .pos ⟨3, (-3), 1⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n71_leaf2 : BndCert :=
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
            xy_fk0, xy_fk74, xy_fk764, xy_fk0, xy_fk765, xy_fk852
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
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk853
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk854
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
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk853
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk773, xy_fk40, xy_fk855, xy_fk388
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk764, xy_fk42, xy_fk774, xy_fk856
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
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk857
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk40, xy_fk858, xy_fk813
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
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk859
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk782], xy_eP 0 [xy_fk782], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk783], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk860],
        xy_eP 0 [xy_fk861], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk791], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk862], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eN (-1),
        xy_eP 0 [xy_fk82], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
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
        xy_eP 0 [xy_fk790], xy_eN (-1), xy_eP 0 [xy_fk800],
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
        xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk857],
        xy_eP 0 [xy_fk857], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk800],
        xy_eP 0 [xy_fk817], xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk794],
        xy_eN (-1), xy_eP 0 [xy_fk863], xy_eP 0 [xy_fk864],
        xy_eP 0 [xy_fk864], xy_eP 0 [xy_fk81], xy_eP 0 [xy_fk81]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n71 : BndCert :=
  (.branch (.pos ⟨5, 0, (-3)⟩)
  xy_n70
  xy_n71_leaf2)

/-- Defining equation for `xy_n71`. -/
lemma xy_n71_def : xy_n71 =
  (.branch (.pos ⟨5, 0, (-3)⟩)
  xy_n70
  xy_n71_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n72_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk906
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk866
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk867, xy_fk26, xy_fk6, xy_fk907
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk867, xy_fk26, xy_fk6, xy_fk73
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk73
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk869, xy_fk74, xy_fk870
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk0, xy_fk765, xy_fk871
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk61, xy_fk9, xy_fk767, xy_fk872
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk61, xy_fk9, xy_fk767, xy_fk768
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk867, xy_fk11, xy_fk37, xy_fk908
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk867, xy_fk40, xy_fk869, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk874
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk773, xy_fk818, xy_fk774, xy_fk878
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk909
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk73
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk764, xy_fk42, xy_fk774, xy_fk73
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk764, xy_fk42, xy_fk774, xy_fk880
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk73
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk882
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk910, xy_fk40, xy_fk291, xy_fk768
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
            xy_fk777, xy_fk18, xy_fk32, xy_fk290, xy_fk291, xy_fk911
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783], xy_eN (-1),
        xy_eP 0 [xy_fk912], xy_eP 0 [xy_fk869], xy_eP 0 [xy_fk825],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk296],
        xy_eP 0 [xy_fk296], xy_eN (-1), xy_eP 0 [xy_fk912],
        xy_eP 0 [xy_fk787], xy_eP 0 [xy_fk787], xy_eP 0 [xy_fk912],
        xy_eP 0 [xy_fk913], xy_eP 0 [xy_fk914], xy_eP 0 [xy_fk789],
        xy_eP 0 [xy_fk891], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk909],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk915], xy_eP 0 [xy_fk828],
        xy_eP 0 [xy_fk916], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk917],
        xy_eP 0 [xy_fk434], xy_eP 0 [xy_fk434], xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk795],
        xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk918],
        xy_eP 0 [xy_fk919], xy_eN (-1), xy_eP 0 [xy_fk920],
        xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk305], xy_eP 0 [xy_fk305],
        xy_eP 0 [xy_fk869], xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk899], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk798],
        xy_eP 0 [xy_fk921], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk901],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk922], xy_eP 0 [xy_fk73],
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
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk910], xy_eP 0 [xy_fk802],
        xy_eN (-1), xy_eP 0 [xy_fk835], xy_eP 0 [xy_fk804],
        xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk882], xy_eP 0 [xy_fk882],
        xy_eP 0 [xy_fk869], xy_eN (-1), xy_eP 0 [xy_fk73],
        xy_eP 0 [xy_fk805], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk863], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk81],
        xy_eP 0 [xy_fk81]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n72_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk866
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk867, xy_fk26, xy_fk6, xy_fk73
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk73
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk869, xy_fk74, xy_fk870
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk0, xy_fk765, xy_fk871
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk61, xy_fk9, xy_fk767, xy_fk872
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk61, xy_fk9, xy_fk767, xy_fk768
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk867, xy_fk40, xy_fk869, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk874
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk73
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk764, xy_fk42, xy_fk774, xy_fk73
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk764, xy_fk42, xy_fk774, xy_fk880
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk73
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk882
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
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk923
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk869], xy_eN (-1),
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk296],
        xy_eP 0 [xy_fk296], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk791], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk891], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk434],
        xy_eP 0 [xy_fk434], xy_eN (-1), xy_eP 0 [xy_fk42],
        xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk73],
        xy_eP 0 [xy_fk73], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk305], xy_eP 0 [xy_fk305],
        xy_eP 0 [xy_fk869], xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk899], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk798],
        xy_eN (-1), xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk901],
        xy_eP 0 [xy_fk790], xy_eN (-1), xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk804],
        xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk882], xy_eP 0 [xy_fk882],
        xy_eP 0 [xy_fk869], xy_eN (-1), xy_eP 0 [xy_fk73],
        xy_eP 0 [xy_fk817], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk863], xy_eP 0 [xy_fk818], xy_eP 0 [xy_fk818],
        xy_eP 0 [xy_fk81], xy_eP 0 [xy_fk81]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n72 : BndCert :=
  (.branch (.pos ⟨2, 1, (-2)⟩)
  xy_n72_leaf1
  xy_n72_leaf2)

/-- Defining equation for `xy_n72`. -/
lemma xy_n72_def : xy_n72 =
  (.branch (.pos ⟨2, 1, (-2)⟩)
  xy_n72_leaf1
  xy_n72_leaf2) := rfl

end Papers.arxiv_2410_15329
