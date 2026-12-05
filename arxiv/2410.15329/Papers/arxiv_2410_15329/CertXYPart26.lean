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

public import Papers.arxiv_2410_15329.CertXYPart25

/-!
# Auxiliary Certificate Subtrees (Part 26) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk963 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-3), 1⟩), (1, .nonneg ⟨(-5), 3, 0⟩), (1, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk964 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-1), (-2)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk965 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-2), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk966 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), 3, 0⟩), (1, .pos ⟨(-1), (-3), 3⟩), (3, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk967 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, (-3), 1⟩), (1, .nonneg ⟨(-5), 3, 0⟩), (1, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk968 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-3), 3⟩), (1, .nonneg ⟨(-5), 3, 0⟩), (3, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk969 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-1), (-2), 2⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-5), 3, 0⟩),
    (6, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk970 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (9, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk971 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, (-5), 3⟩), (4, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-5), 3, 0⟩),
    (9, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk972 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, (-5), 3⟩), (4, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-5), 3, 0⟩),
    (9, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk973 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, (-4), 2⟩), (1, .pos ⟨1, 0, 0⟩), (6, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk974 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-5), 3⟩), (9, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk975 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-1), (-2), 2⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-5), 3, 0⟩),
    (6, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk976 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-9), 7⟩), (3, .nonneg ⟨(-5), 3, 0⟩),
    (7, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk977 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨0, (-7), 5⟩), (7, .nonneg ⟨(-5), 3, 0⟩),
    (15, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk978 : List (ℕ × LinAtom) :=
  [
    (18, .pos ⟨2, 0, (-1)⟩), (4, .pos ⟨1, 0, 0⟩), (8, .nonneg ⟨(-5), 3, 0⟩),
    (3, .nonneg ⟨0, (-8), 6⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk979 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-6), 4⟩), (2, .nonneg ⟨(-5), 3, 0⟩),
    (4, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk980 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨6, (-6), 1⟩), (4, .pos ⟨1, 0, 0⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (5, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk981 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨5, (-5), 1⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (4, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk982 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, (-1), (-2)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk983 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-3), (-2), 3⟩), (2, .nonneg ⟨(-5), 3, 0⟩),
    (9, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk984 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), (-3), 5⟩), (1, .nonneg ⟨(-5), 3, 0⟩), (5, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk985 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 0, (-3)⟩), (3, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk986 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨3, (-1), (-1)⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk987 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨(-3), 2, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk988 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 2, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk989 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨3, (-1), (-1)⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk990 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n76_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk925, xy_fk475
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk867, xy_fk26, xy_fk6, xy_fk476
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
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk963, xy_fk93, xy_fk94
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk869, xy_fk74, xy_fk870
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk0, xy_fk765, xy_fk964
          ],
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
            xy_fk40, xy_fk37, xy_fk867, xy_fk11, xy_fk37, xy_fk479
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk867, xy_fk11, xy_fk37, xy_fk965
          ],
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
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk966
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
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk967
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk882
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk968, xy_fk40, xy_fk291, xy_fk768
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk967
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk969, xy_fk777, xy_fk291, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk970, xy_fk291, xy_fk971
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk483], xy_eP 0 [xy_fk772], xy_eN (-1),
        xy_eP 0 [xy_fk963], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk963], xy_eP 0 [xy_fk972], xy_eP 0 [xy_fk869],
        xy_eP 0 [xy_fk973], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk974], xy_eP 0 [xy_fk974], xy_eP 0 [xy_fk963],
        xy_eP 0 [xy_fk972], xy_eP 0 [xy_fk975], xy_eP 0 [xy_fk975],
        xy_eP 0 [xy_fk972], xy_eP 0 [xy_fk976], xy_eP 0 [xy_fk977],
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk891], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk966], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk978],
        xy_eP 0 [xy_fk979], xy_eP 0 [xy_fk424], xy_eP 0 [xy_fk424],
        xy_eP 0 [xy_fk486], xy_eP 0 [xy_fk980], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk795],
        xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk73],
        xy_eP 0 [xy_fk487], xy_eP 0 [xy_fk981], xy_eP 0 [xy_fk967],
        xy_eP 0 [xy_fk967], xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk869], xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk899], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk982], xy_eN (-1),
        xy_eP 0 [xy_fk798], xy_eP 0 [xy_fk490], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk901], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk983],
        xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk968],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk984], xy_eP 0 [xy_fk804],
        xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk882], xy_eP 0 [xy_fk882],
        xy_eP 0 [xy_fk869], xy_eN (-1), xy_eP 0 [xy_fk73],
        xy_eP 0 [xy_fk817], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk863], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk985],
        xy_eP 0 [xy_fk985]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n76 : BndCert :=
  (.branch (.pos ⟨5, (-3), 0⟩)
  xy_n75
  xy_n76_leaf2)

/-- Defining equation for `xy_n76`. -/
lemma xy_n76_def : xy_n76 =
  (.branch (.pos ⟨5, (-3), 0⟩)
  xy_n75
  xy_n76_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n77_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk986, xy_fk26, xy_fk34, xy_fk866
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk987, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk987, xy_fk24, xy_fk41, xy_fk73
          ],
        xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk988], xy_eP 0 [xy_fk988], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk783], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk860],
        xy_eP 0 [xy_fk861], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk791], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk891], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk989],
        xy_eP 0 [xy_fk989], xy_eP 0 [xy_fk869], xy_eP 0 [xy_fk869],
        xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk73],
        xy_eP 0 [xy_fk73], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk990], xy_eP 0 [xy_fk990],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk73],
        xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk899], xy_eN (-1),
        xy_eP 0 [xy_fk869], xy_eP 0 [xy_fk869], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk798], xy_eN (-1), xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk869], xy_eP 0 [xy_fk790], xy_eN (-1),
        xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk804],
        xy_eP 0 [xy_fk882], xy_eP 0 [xy_fk882], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk817], xy_eP 0 [xy_fk869],
        xy_eP 0 [xy_fk869], xy_eN (-1), xy_eP 0 [xy_fk863], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk905], xy_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n77 : BndCert :=
  (.branch (.pos ⟨(-3), 1, 1⟩)
  xy_n76
  xy_n77_leaf2)

/-- Defining equation for `xy_n77`. -/
lemma xy_n77_def : xy_n77 =
  (.branch (.pos ⟨(-3), 1, 1⟩)
  xy_n76
  xy_n77_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n78 : BndCert :=
  (.branch (.pos ⟨3, (-1), (-1)⟩)
    xy_n71
    xy_n77)

/-- Defining equation for `xy_n78`. -/
lemma xy_n78_def : xy_n78 =
  (.branch (.pos ⟨3, (-1), (-1)⟩)
    xy_n71
    xy_n77) := rfl

end Papers.arxiv_2410_15329
