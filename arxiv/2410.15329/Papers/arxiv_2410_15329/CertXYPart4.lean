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

public import Papers.arxiv_2410_15329.CertXYPart3

/-!
# Auxiliary Certificate Subtrees (Part 4) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk8 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, (-4), 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk24 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-4), 0⟩), (2, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk203 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, 1, (-1)⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk204 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk205 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 3, (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk206 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk207 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-1)⟩), (2, .pos ⟨(-3), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk208 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨(-1), (-3), 1⟩), (1, .pos ⟨7, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk209 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-4), 0⟩), (4, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk210 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, 3, (-1)⟩), (1, .pos ⟨(-1), (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk211 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-4), 0⟩), (2, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk212 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩), (1, .pos ⟨4, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk213 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩), (1, .nonneg ⟨2, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk214 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩), (1, .pos ⟨6, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk215 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-1), 3, (-1)⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk216 : List (ℕ × LinAtom) := [(4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨4, (-4), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk217 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 3, (-1)⟩), (1, .pos ⟨(-1), (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk218 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 3, (-1)⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk219 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-4), 0⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk220 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk221 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk222 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨6, 0, (-1)⟩), (3, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk223 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 1, 0⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩),
    (1, .pos ⟨5, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk224 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩),
    (1, .pos ⟨7, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk225 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (11, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-7), 1⟩),
    (1, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk226 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 6, (-2)⟩), (2, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk227 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (10, .pos ⟨1, 0, 0⟩), (1, .pos ⟨1, (-7), 1⟩),
    (1, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk228 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (11, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, 3, (-1)⟩),
    (1, .pos ⟨0, (-7), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk229 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (10, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, (-7), 1⟩),
    (1, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk230 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (9, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨1, 3, (-1)⟩),
    (1, .nonneg ⟨0, (-13), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk231 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-10), 2⟩), (4, .pos ⟨(-3), 1, 0⟩), (10, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk232 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨3, (-7), 1⟩), (1, .nonneg ⟨1, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk233 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-3), (-3), 1⟩), (1, .nonneg ⟨1, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk234 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-7), 1⟩), (4, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨1, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk235 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-1), (-3), 1⟩), (1, .nonneg ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk236 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨4, 2, (-2)⟩), (2, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk237 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (9, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩),
    (1, .nonneg ⟨3, (-7), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk238 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩), (1, .pos ⟨(-1), (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk239 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-3), (-3), 1⟩), (1, .nonneg ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk240 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨7, (-7), 1⟩), (4, .pos ⟨(-3), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n11_leaf1 : BndCert :=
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
            xy_fk0, xy_fk89, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk131, xy_fk6, xy_fk204
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk205, xy_fk193
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk205, xy_fk206
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk86, xy_fk131, xy_fk6, xy_fk204
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk86, xy_fk40, xy_fk207, xy_fk119
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk86, xy_fk40, xy_fk207, xy_fk208
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk207, xy_fk119
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk207, xy_fk208
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk137, xy_fk41, xy_fk212
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk4, xy_fk213, xy_fk140
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk4, xy_fk213, xy_fk214
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk217
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk207, xy_fk119
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk207, xy_fk208
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk8, xy_fk218, xy_fk219
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk107], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk108], xy_eN (-1), xy_eP 0 [xy_fk206],
        xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk220],
        xy_eN (-1), xy_eP 0 [xy_fk88], xy_eN (-1), xy_eP 0 [xy_fk131],
        xy_eN (-1), xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk217],
        xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk119],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk146], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk88], xy_eN (-1), xy_eP 0 [xy_fk221],
        xy_eP 0 [xy_fk221], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk120], xy_eP 0 [xy_fk120],
        xy_eP 0 [xy_fk121], xy_eN (-1), xy_eP 0 [xy_fk88], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk222], xy_eP 0 [xy_fk222],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eN (-1),
        xy_eP 0 [xy_fk88], xy_eN (-1), xy_eP 0 [xy_fk131], xy_eN (-1),
        xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk204],
        xy_eP 0 [xy_fk204], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk223],
        xy_eP 0 [xy_fk223], xy_eP 0 [xy_fk126], xy_eN (-1),
        xy_eP 0 [xy_fk131], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk204],
        xy_eP 0 [xy_fk224], xy_eP 0 [xy_fk224], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n11_leaf2 : BndCert :=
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
            xy_fk0, xy_fk89, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk131, xy_fk6, xy_fk204
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk205, xy_fk193
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk205, xy_fk206
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk86, xy_fk131, xy_fk6, xy_fk204
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk86, xy_fk40, xy_fk207, xy_fk119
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
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk207, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk137, xy_fk41, xy_fk212
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk4, xy_fk213, xy_fk140
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk4, xy_fk213, xy_fk214
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk207, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk8, xy_fk218, xy_fk219
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk225, xy_fk226, xy_fk227
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk228], xy_eP 0 [xy_fk229],
        xy_eP 0 [xy_fk210], xy_eP 0 [xy_fk229], xy_eP 0 [xy_fk230],
        xy_eP 0 [xy_fk231], xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk232],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk108], xy_eN (-1),
        xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk220],
        xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk210], xy_eP 0 [xy_fk88],
        xy_eN (-1), xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk233], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk204],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk146],
        xy_eP 0 [xy_fk234], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk88],
        xy_eN (-1), xy_eP 0 [xy_fk221], xy_eP 0 [xy_fk221],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk120], xy_eP 0 [xy_fk120],
        xy_eP 0 [xy_fk121], xy_eN (-1), xy_eP 0 [xy_fk88], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk222], xy_eP 0 [xy_fk222],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk210], xy_eP 0 [xy_fk88], xy_eN (-1),
        xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk233], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk204], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk223], xy_eP 0 [xy_fk223],
        xy_eP 0 [xy_fk126], xy_eN (-1), xy_eP 0 [xy_fk131],
        xy_eP 0 [xy_fk233], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk224],
        xy_eP 0 [xy_fk224], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n11 : BndCert :=
  (.branch (.pos ⟨(-1), (-3), 1⟩)
  xy_n11_leaf1
  xy_n11_leaf2)

/-- Defining equation for `xy_n11`. -/
lemma xy_n11_def : xy_n11 =
  (.branch (.pos ⟨(-1), (-3), 1⟩)
  xy_n11_leaf1
  xy_n11_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n12_leaf2 : BndCert :=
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
            xy_fk0, xy_fk89, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk131, xy_fk6, xy_fk204
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk205, xy_fk193
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk205, xy_fk206
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk86, xy_fk131, xy_fk6, xy_fk204
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk86, xy_fk40, xy_fk207, xy_fk119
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
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk207, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk235, xy_fk96, xy_fk236
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk137, xy_fk41, xy_fk212
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk4, xy_fk213, xy_fk140
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk4, xy_fk213, xy_fk214
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk91
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk203
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk207, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk235, xy_fk96, xy_fk236
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk218], xy_eP 0 [xy_fk218],
        xy_eP 0 [xy_fk218], xy_eP 0 [xy_fk218], xy_eP 0 [xy_fk218],
        xy_eP 0 [xy_fk218], xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk237],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk108], xy_eP 0 [xy_fk235],
        xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk220],
        xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk238], xy_eP 0 [xy_fk88],
        xy_eN (-1), xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk239], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk204],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk146],
        xy_eP 0 [xy_fk240], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk88],
        xy_eN (-1), xy_eP 0 [xy_fk221], xy_eP 0 [xy_fk221],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk120], xy_eP 0 [xy_fk120],
        xy_eP 0 [xy_fk121], xy_eN (-1), xy_eP 0 [xy_fk88], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk222], xy_eP 0 [xy_fk222],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk238], xy_eP 0 [xy_fk88], xy_eN (-1),
        xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk239], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk204], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk223], xy_eP 0 [xy_fk223],
        xy_eP 0 [xy_fk126], xy_eN (-1), xy_eP 0 [xy_fk131],
        xy_eP 0 [xy_fk239], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk204], xy_eP 0 [xy_fk224],
        xy_eP 0 [xy_fk224], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n12 : BndCert :=
  (.branch (.pos ⟨0, (-3), 1⟩)
  xy_n11
  xy_n12_leaf2)

/-- Defining equation for `xy_n12`. -/
lemma xy_n12_def : xy_n12 =
  (.branch (.pos ⟨0, (-3), 1⟩)
  xy_n11
  xy_n12_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n13 : BndCert :=
  (.branch (.pos ⟨0, 3, (-1)⟩)
    xy_n10
    xy_n12)

/-- Defining equation for `xy_n13`. -/
lemma xy_n13_def : xy_n13 =
  (.branch (.pos ⟨0, 3, (-1)⟩)
    xy_n10
    xy_n12) := rfl

end Papers.arxiv_2410_15329
