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

public import Papers.arxiv_2410_15329.CertYZPart4

/-!
# Auxiliary Certificate Subtrees (Part 5) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk291 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨5, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk293 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨3, 1, (-2)⟩), (1, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk295 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, 3, (-5)⟩),
    (3, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk300 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨6, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk301 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk302 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨5, 3, (-5)⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk303 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨5, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk304 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk305 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨7, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk309 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (3, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨9, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk311 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨3, 1, (-2)⟩), (1, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk348 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-1), 0⟩),
    (3, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk349 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-2)⟩), (1, .pos ⟨3, (-1), 0⟩), (2, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk350 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, 3, (-5)⟩), (3, .pos ⟨3, (-1), 0⟩),
    (5, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk351 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 3, (-5)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨3, (-1), 0⟩),
    (5, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk352 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-1), 0⟩),
    (3, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk353 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk354 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨9, (-3), (-1)⟩), (1, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk355 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-2)⟩), (1, .pos ⟨3, (-1), 0⟩), (2, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk356 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk357 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-2)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk358 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, 3, (-5)⟩), (5, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk359 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk360 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨6, 0, (-2)⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk361 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 3, (-5)⟩), (1, .pos ⟨1, 0, 0⟩), (5, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk362 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk363 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk364 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨7, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩),
    (3, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk365 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-2)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n23_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk289
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk348
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk292, yz_fk349
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk292, yz_fk294
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk350
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk164
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk348
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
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
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk299, yz_fk166
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk299, yz_fk294
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk170],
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
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk116],
        yz_eP 0 [yz_fk116], yz_eP 0 [yz_fk176], yz_eP 0 [yz_fk176],
        yz_eP 0 [yz_fk351], yz_eP 0 [yz_fk352], yz_eP 0 [yz_fk179],
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk352], yz_eN (-1),
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319],
        yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk319], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk353], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk306],
        yz_eN (-1), yz_eP 0 [yz_fk307], yz_eP 0 [yz_fk307],
        yz_eP 0 [yz_fk117], yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk308], yz_eN (-1),
        yz_eP 0 [yz_fk354], yz_eN (-1), yz_eP 0 [yz_fk310],
        yz_eP 0 [yz_fk352], yz_eN (-1), yz_eP 0 [yz_fk355], yz_eN (-1),
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk312], yz_eP 0 [yz_fk312], yz_eP 0 [yz_fk115],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n23 : BndCert :=
  (.branch (.pos ⟨3, 0, (-1)⟩)
  yz_n22
  yz_n23_leaf2)

/-- Defining equation for `yz_n23`. -/
lemma yz_n23_def : yz_n23 =
  (.branch (.pos ⟨3, 0, (-1)⟩)
  yz_n22
  yz_n23_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n24_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk289
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk291
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk292, yz_fk293
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk292, yz_fk294
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk295
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk164
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk291
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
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
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk299, yz_fk166
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk299, yz_fk294
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk167, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk300, yz_fk301, yz_fk294
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk170],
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
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk116],
        yz_eP 0 [yz_fk116], yz_eP 0 [yz_fk176], yz_eP 0 [yz_fk176],
        yz_eP 0 [yz_fk302], yz_eP 0 [yz_fk303], yz_eP 0 [yz_fk179],
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk303], yz_eN (-1),
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk181], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk304], yz_eP 0 [yz_fk304], yz_eP 0 [yz_fk124],
        yz_eP 0 [yz_fk305], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk306],
        yz_eN (-1), yz_eP 0 [yz_fk307], yz_eP 0 [yz_fk307],
        yz_eP 0 [yz_fk117], yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk308], yz_eN (-1),
        yz_eP 0 [yz_fk309], yz_eN (-1), yz_eP 0 [yz_fk310],
        yz_eP 0 [yz_fk303], yz_eN (-1), yz_eP 0 [yz_fk311], yz_eN (-1),
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk312], yz_eP 0 [yz_fk312], yz_eP 0 [yz_fk115],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n24 : BndCert :=
  (.branch (.pos ⟨(-3), 0, 1⟩)
  yz_n24_leaf1
  yz_n23)

/-- Defining equation for `yz_n24`. -/
lemma yz_n24_def : yz_n24 =
  (.branch (.pos ⟨(-3), 0, 1⟩)
  yz_n24_leaf1
  yz_n23) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n25_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk289
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk356
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk292, yz_fk357
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk292, yz_fk294
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk358
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk164
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk356
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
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
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk299, yz_fk166
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk299, yz_fk294
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk359, yz_fk58, yz_fk167, yz_fk360, yz_fk58, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk359, yz_fk58, yz_fk46, yz_fk360, yz_fk301, yz_fk294
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk170],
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
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk116],
        yz_eP 0 [yz_fk116], yz_eP 0 [yz_fk176], yz_eP 0 [yz_fk176],
        yz_eP 0 [yz_fk361], yz_eP 0 [yz_fk362], yz_eP 0 [yz_fk179],
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk362], yz_eN (-1),
        yz_eP 0 [yz_fk363], yz_eP 0 [yz_fk363], yz_eP 0 [yz_fk363],
        yz_eP 0 [yz_fk363], yz_eP 0 [yz_fk363], yz_eP 0 [yz_fk363],
        yz_eP 0 [yz_fk363], yz_eP 0 [yz_fk363], yz_eP 0 [yz_fk363],
        yz_eP 0 [yz_fk363], yz_eP 0 [yz_fk363], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk181], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk304], yz_eP 0 [yz_fk304], yz_eP 0 [yz_fk124],
        yz_eP 0 [yz_fk364], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk306],
        yz_eN (-1), yz_eP 0 [yz_fk307], yz_eP 0 [yz_fk307],
        yz_eP 0 [yz_fk117], yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk316],
        yz_eP 0 [yz_fk316], yz_eP 0 [yz_fk316], yz_eP 0 [yz_fk316],
        yz_eP 0 [yz_fk316], yz_eP 0 [yz_fk316], yz_eP 0 [yz_fk316],
        yz_eP 0 [yz_fk316], yz_eP 0 [yz_fk362], yz_eN (-1),
        yz_eP 0 [yz_fk365], yz_eN (-1), yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk312],
        yz_eP 0 [yz_fk312], yz_eP 0 [yz_fk115], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n25 : BndCert :=
  (.branch (.pos ⟨3, (-1), 0⟩)
  yz_n24
  yz_n25_leaf2)

/-- Defining equation for `yz_n25`. -/
lemma yz_n25_def : yz_n25 =
  (.branch (.pos ⟨3, (-1), 0⟩)
  yz_n24
  yz_n25_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n26 : BndCert :=
  (.branch (.pos ⟨(-3), 1, 0⟩)
    yz_n20
    yz_n25)

/-- Defining equation for `yz_n26`. -/
lemma yz_n26_def : yz_n26 =
  (.branch (.pos ⟨(-3), 1, 0⟩)
    yz_n20
    yz_n25) := rfl

end Papers.arxiv_2410_15329
