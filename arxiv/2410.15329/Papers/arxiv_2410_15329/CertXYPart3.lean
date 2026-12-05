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

public import Papers.arxiv_2410_15329.CertXYPart2

/-!
# Auxiliary Certificate Subtrees (Part 3) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk26 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨4, (-4), 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk92 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨3, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk97 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-1), (-1), 1⟩), (1, .pos ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk99 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk100 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨(-2), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk101 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨3, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk105 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨2, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk109 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk111 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-3), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk112 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-3), (-5), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk113 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨(-2), (-4), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk114 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 1, (-1)⟩), (4, .pos ⟨(-3), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨1, (-6), 2⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk115 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨3, 1, (-1)⟩), (6, .pos ⟨(-3), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, (-11), 5⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk116 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨2, (-3), 1⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk122 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨0, (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk123 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk127 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 1, (-1)⟩), (2, .nonneg ⟨(-3), (-2), 1⟩), (1, .pos ⟨0, 3, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk128 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-7), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk181 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨3, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk182 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨3, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk183 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨2, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk184 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-3), (-5), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk185 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨3, 1, (-1)⟩), (6, .pos ⟨(-3), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, (-11), 5⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk186 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨2, (-3), 1⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk187 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨0, (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk188 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk189 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨0, 3, (-1)⟩), (2, .nonneg ⟨(-3), (-2), 1⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk190 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-7), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk191 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨5, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk192 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk193 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨6, (-4), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk194 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨(-2), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk195 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨4, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk196 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-6), 2⟩), (2, .pos ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk197 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (3, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨0, 5, (-3)⟩),
    (9, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk198 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 5, (-3)⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk199 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (9, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-7), 1⟩),
    (1, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk200 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (3, .nonneg ⟨1, (-3), 1⟩), (9, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk201 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk202 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨7, 0, (-1)⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n8_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk86, xy_fk88, xy_fk13, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk131, xy_fk6, xy_fk95
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk181, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk86, xy_fk131, xy_fk6, xy_fk95
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk135
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk4, xy_fk139, xy_fk140
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk141, xy_fk18, xy_fk182
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk141, xy_fk18, xy_fk102
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk135
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk141, xy_fk18, xy_fk182
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk141, xy_fk18, xy_fk102
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk183
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk142
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk135], xy_eN (-1),
        xy_eP 0 [xy_fk181], xy_eP 0 [xy_fk108], xy_eP 0 [xy_fk98],
        xy_eP 0 [xy_fk181], xy_eN (-1), xy_eP 0 [xy_fk143],
        xy_eP 0 [xy_fk143], xy_eP 0 [xy_fk110], xy_eP 0 [xy_fk88],
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk134], xy_eP 0 [xy_fk134],
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk184], xy_eP 0 [xy_fk95],
        xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk135], xy_eP 0 [xy_fk135],
        xy_eP 0 [xy_fk145], xy_eP 0 [xy_fk185], xy_eP 0 [xy_fk181],
        xy_eN (-1), xy_eP 0 [xy_fk186], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk119],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk182], xy_eP 0 [xy_fk182],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk88], xy_eP 0 [xy_fk141],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk120],
        xy_eP 0 [xy_fk120], xy_eP 0 [xy_fk121], xy_eP 0 [xy_fk187],
        xy_eP 0 [xy_fk88], xy_eP 0 [xy_fk141], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk188], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk148], xy_eP 0 [xy_fk148], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk110],
        xy_eP 0 [xy_fk88], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk134],
        xy_eP 0 [xy_fk134], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk184],
        xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk149], xy_eP 0 [xy_fk149],
        xy_eP 0 [xy_fk126], xy_eP 0 [xy_fk189], xy_eP 0 [xy_fk134],
        xy_eP 0 [xy_fk134], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk190], xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95],
        xy_eP 0 [xy_fk124], xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n8 : BndCert :=
  (.branch (.pos ⟨(-3), (-1), 1⟩)
  xy_n7
  xy_n8_leaf2)

/-- Defining equation for `xy_n8`. -/
lemma xy_n8_def : xy_n8 =
  (.branch (.pos ⟨(-3), (-1), 1⟩)
  xy_n7
  xy_n8_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n9_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk86, xy_fk88, xy_fk13, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk86, xy_fk9, xy_fk90, xy_fk191
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk131, xy_fk6, xy_fk95
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk191
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk192, xy_fk193
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk192, xy_fk141
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk86, xy_fk131, xy_fk6, xy_fk95
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk86, xy_fk40, xy_fk194, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk191
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk194, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk137, xy_fk41, xy_fk195
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk4, xy_fk139, xy_fk140
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk191
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk194, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk142
          ],
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk197, xy_fk198
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk199],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk108], xy_eP 0 [xy_fk98],
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk143],
        xy_eP 0 [xy_fk143], xy_eP 0 [xy_fk110], xy_eP 0 [xy_fk88],
        xy_eN (-1), xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk144], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk141], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk200],
        xy_eP 0 [xy_fk200], xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk146],
        xy_eP 0 [xy_fk147], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk88],
        xy_eN (-1), xy_eP 0 [xy_fk201], xy_eP 0 [xy_fk201],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk120], xy_eP 0 [xy_fk120],
        xy_eP 0 [xy_fk121], xy_eN (-1), xy_eP 0 [xy_fk88], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk148], xy_eP 0 [xy_fk148],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk110], xy_eP 0 [xy_fk88], xy_eN (-1),
        xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk144], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk149], xy_eP 0 [xy_fk149],
        xy_eP 0 [xy_fk126], xy_eN (-1), xy_eP 0 [xy_fk131],
        xy_eP 0 [xy_fk144], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk202],
        xy_eP 0 [xy_fk202], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n9 : BndCert :=
  (.branch (.pos ⟨(-1), 3, (-1)⟩)
  xy_n8
  xy_n9_leaf2)

/-- Defining equation for `xy_n9`. -/
lemma xy_n9_def : xy_n9 =
  (.branch (.pos ⟨(-1), 3, (-1)⟩)
  xy_n8
  xy_n9_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n10_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk87, xy_fk34, xy_fk86, xy_fk88, xy_fk13, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk92, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk99
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk100, xy_fk18, xy_fk101
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk99
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk100, xy_fk18, xy_fk101
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk105
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk99], xy_eN (-1), xy_eP 0 [xy_fk92],
        xy_eP 0 [xy_fk108], xy_eP 0 [xy_fk98], xy_eP 0 [xy_fk92], xy_eN (-1),
        xy_eP 0 [xy_fk109], xy_eN (-1), xy_eP 0 [xy_fk110],
        xy_eP 0 [xy_fk88], xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk112],
        xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk113], xy_eP 0 [xy_fk99],
        xy_eP 0 [xy_fk99], xy_eP 0 [xy_fk114], xy_eP 0 [xy_fk115],
        xy_eP 0 [xy_fk92], xy_eN (-1), xy_eP 0 [xy_fk116], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk101],
        xy_eP 0 [xy_fk101], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk88],
        xy_eP 0 [xy_fk100], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk120],
        xy_eP 0 [xy_fk120], xy_eP 0 [xy_fk121], xy_eP 0 [xy_fk122],
        xy_eP 0 [xy_fk88], xy_eP 0 [xy_fk100], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk123], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk124], xy_eN (-1), xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk110],
        xy_eP 0 [xy_fk88], xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk112],
        xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk113], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk124], xy_eN (-1),
        xy_eP 0 [xy_fk126], xy_eP 0 [xy_fk127], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk128], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk124],
        xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n10 : BndCert :=
  (.branch (.pos ⟨3, 1, (-1)⟩)
  xy_n10_leaf1
  xy_n9)

/-- Defining equation for `xy_n10`. -/
lemma xy_n10_def : xy_n10 =
  (.branch (.pos ⟨3, 1, (-1)⟩)
  xy_n10_leaf1
  xy_n9) := rfl

end Papers.arxiv_2410_15329
