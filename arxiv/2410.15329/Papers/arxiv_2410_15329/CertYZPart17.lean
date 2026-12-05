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

public import Papers.arxiv_2410_15329.CertYZPart16

/-!
# Auxiliary Certificate Subtrees (Part 17) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk903 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨15, 0, (-1)⟩), (1, .pos ⟨(-15), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk904 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨11, 0, (-1)⟩), (5, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-15), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk905 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨13, 0, (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-15), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk906 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨9, 0, (-1)⟩), (7, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-15), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk907 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-15), 1, 0⟩),
    (1, .nonneg ⟨14, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk908 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩), (6, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-15), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk909 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨12, 0, (-1)⟩), (4, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-15), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk910 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-5), (-3), 3⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨3, 2, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk911 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), (-3), 3⟩), (1, .nonneg ⟨5, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk912 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, 2, (-2)⟩), (2, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk913 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, 3, (-3)⟩), (3, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk914 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-1)⟩), (1, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk915 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 1, 0⟩), (1, .pos ⟨(-2), (-1), 1⟩), (1, .nonneg ⟨9, 0, (-1)⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n65_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk256, yz_fk47, yz_fk199, yz_fk257
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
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
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk262, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk758], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk823],
        yz_eP 0 [yz_fk823], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk766], yz_eP 0 [yz_fk895],
        yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk268], yz_eP 0 [yz_fk268],
        yz_eN (-1), yz_eP 0 [yz_fk903], yz_eP 0 [yz_fk904],
        yz_eP 0 [yz_fk896], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk270],
        yz_eP 0 [yz_fk270], yz_eN (-1), yz_eP 0 [yz_fk905],
        yz_eP 0 [yz_fk906], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk897], yz_eP 0 [yz_fk897], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk272], yz_eP 0 [yz_fk272], yz_eN (-1),
        yz_eP 0 [yz_fk907], yz_eP 0 [yz_fk908], yz_eP 0 [yz_fk778],
        yz_eN (-1), yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk221],
        yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk909],
        yz_eP 0 [yz_fk898]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n65 : BndCert :=
  (.branch (.nonneg ⟨15, (-1), 0⟩)
  yz_n64
  yz_n65_leaf2)

/-- Defining equation for `yz_n65`. -/
lemma yz_n65_def : yz_n65 =
  (.branch (.nonneg ⟨15, (-1), 0⟩)
  yz_n64
  yz_n65_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n66_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk256, yz_fk47, yz_fk199, yz_fk257
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk256, yz_fk47, yz_fk199, yz_fk890
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk891
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk258, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk258, yz_fk53, yz_fk199, yz_fk892
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk259, yz_fk2, yz_fk199, yz_fk260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk259, yz_fk2, yz_fk199, yz_fk893
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk262, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk262, yz_fk122, yz_fk199, yz_fk894
          ],
        yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk758], yz_eN (-1), yz_eP 0 [yz_fk910], yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk911],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eN (-1), yz_eP 0 [yz_fk765],
        yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk823], yz_eP 0 [yz_fk823],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk911], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk766], yz_eP 0 [yz_fk895],
        yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk268], yz_eP 0 [yz_fk268],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk896], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk270], yz_eP 0 [yz_fk270], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk897], yz_eP 0 [yz_fk897], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk272], yz_eP 0 [yz_fk272], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk778], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk898]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n66_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk256, yz_fk47, yz_fk199, yz_fk257
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk256, yz_fk47, yz_fk199, yz_fk890
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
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
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk262, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk758], yz_eN (-1),
        yz_eP 0 [yz_fk910], yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk911], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk823],
        yz_eP 0 [yz_fk823], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk911], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk766],
        yz_eP 0 [yz_fk895], yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk267],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk268],
        yz_eP 0 [yz_fk268], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk899],
        yz_eP 0 [yz_fk896], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk270],
        yz_eP 0 [yz_fk270], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk900],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk897],
        yz_eP 0 [yz_fk897], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk272],
        yz_eP 0 [yz_fk272], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk901],
        yz_eP 0 [yz_fk778], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk902], yz_eP 0 [yz_fk898]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n66 : BndCert :=
  (.branch (.nonneg ⟨11, (-1), 0⟩)
  yz_n66_leaf1
  yz_n66_leaf2)

/-- Defining equation for `yz_n66`. -/
lemma yz_n66_def : yz_n66 =
  (.branch (.nonneg ⟨11, (-1), 0⟩)
  yz_n66_leaf1
  yz_n66_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n67_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk256, yz_fk47, yz_fk199, yz_fk257
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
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
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk262, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk758], yz_eN (-1),
        yz_eP 0 [yz_fk910], yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk911], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk823],
        yz_eP 0 [yz_fk823], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk911], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk766],
        yz_eP 0 [yz_fk895], yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk267],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk268],
        yz_eP 0 [yz_fk268], yz_eN (-1), yz_eP 0 [yz_fk903],
        yz_eP 0 [yz_fk904], yz_eP 0 [yz_fk896], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk270], yz_eP 0 [yz_fk270], yz_eN (-1),
        yz_eP 0 [yz_fk905], yz_eP 0 [yz_fk906], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk897], yz_eP 0 [yz_fk897],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk272], yz_eP 0 [yz_fk272],
        yz_eN (-1), yz_eP 0 [yz_fk907], yz_eP 0 [yz_fk908],
        yz_eP 0 [yz_fk778], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk909], yz_eP 0 [yz_fk898]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n67 : BndCert :=
  (.branch (.nonneg ⟨15, (-1), 0⟩)
  yz_n66
  yz_n67_leaf2)

/-- Defining equation for `yz_n67`. -/
lemma yz_n67_def : yz_n67 =
  (.branch (.nonneg ⟨15, (-1), 0⟩)
  yz_n66
  yz_n67_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n68 : BndCert :=
  (.branch (.nonneg ⟨5, 3, (-3)⟩)
    yz_n65
    yz_n67)

/-- Defining equation for `yz_n68`. -/
lemma yz_n68_def : yz_n68 =
  (.branch (.nonneg ⟨5, 3, (-3)⟩)
    yz_n65
    yz_n67) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n69_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk256, yz_fk47, yz_fk199, yz_fk257
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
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
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk262, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk758], yz_eN (-1),
        yz_eP 0 [yz_fk912], yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1),
        yz_eP 0 [yz_fk828], yz_eN (-1), yz_eP 0 [yz_fk913],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk914], yz_eP 0 [yz_fk914],
        yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eN (-1), yz_eP 0 [yz_fk828], yz_eN (-1), yz_eP 0 [yz_fk913],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk766], yz_eP 0 [yz_fk895], yz_eP 0 [yz_fk267],
        yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk268], yz_eP 0 [yz_fk268], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk896], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk270], yz_eP 0 [yz_fk270], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk915], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk897], yz_eP 0 [yz_fk897], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk272], yz_eP 0 [yz_fk272], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk778], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk898]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n69 : BndCert :=
  (.branch (.nonneg ⟨2, 1, (-1)⟩)
  yz_n68
  yz_n69_leaf2)

/-- Defining equation for `yz_n69`. -/
lemma yz_n69_def : yz_n69 =
  (.branch (.nonneg ⟨2, 1, (-1)⟩)
  yz_n68
  yz_n69_leaf2) := rfl

end Papers.arxiv_2410_15329
