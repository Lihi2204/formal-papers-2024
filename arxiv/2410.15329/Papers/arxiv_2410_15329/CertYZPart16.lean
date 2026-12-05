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

public import Papers.arxiv_2410_15329.CertYZPart15

/-!
# Auxiliary Certificate Subtrees (Part 16) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk775 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-2)⟩), (1, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk776 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-3)⟩), (3, .pos ⟨(-3), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk792 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨4, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk794 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-2)⟩), (1, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk869 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk870 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨6, 1, (-2)⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk871 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-4), 1, 0⟩), (1, .nonneg ⟨4, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk872 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), (-1), 1⟩), (1, .pos ⟨(-4), 1, 0⟩), (1, .nonneg ⟨6, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk873 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 0, 1⟩), (1, .nonneg ⟨6, 1, (-2)⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk874 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 0, 1⟩), (1, .nonneg ⟨13, 0, (-3)⟩), (1, .pos ⟨(-5), 3, (-1)⟩),
    (3, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk875 : List (ℕ × LinAtom) := [(1, .pos ⟨(-4), 1, 0⟩), (1, .pos ⟨4, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk876 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk877 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-5), 0, 1⟩), (5, .nonneg ⟨4, (-1), 0⟩), (1, .pos ⟨(-5), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk878 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨(-3), 2, (-1)⟩), (2, .nonneg ⟨4, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk879 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 0, 1⟩), (1, .nonneg ⟨(-3), 2, (-1)⟩), (2, .nonneg ⟨4, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk880 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-5), 0, 1⟩), (5, .nonneg ⟨4, (-1), 0⟩), (1, .nonneg ⟨(-5), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk881 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨5, 0, (-1)⟩), (5, .pos ⟨(-1), (-1), 1⟩), (1, .pos ⟨(-5), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk882 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-8), 2, 0⟩), (2, .nonneg ⟨5, 0, (-1)⟩), (2, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk883 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨5, 0, (-1)⟩), (1, .pos ⟨(-13), 3, 0⟩),
    (3, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk884 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk885 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 0, (-1)⟩), (1, .pos ⟨(-3), 2, (-1)⟩), (2, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk886 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨5, 0, (-1)⟩), (1, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk887 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 0, (-1)⟩), (1, .pos ⟨(-4), 1, 0⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk888 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 0, (-1)⟩), (1, .nonneg ⟨(-3), 2, (-1)⟩), (2, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk889 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨5, 0, (-1)⟩), (1, .nonneg ⟨(-5), 5, (-3)⟩), (5, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk890 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-15), 1, 0⟩), (1, .nonneg ⟨15, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk891 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨11, (-1), 0⟩), (1, .pos ⟨(-11), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk892 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-13), 1, 0⟩), (1, .nonneg ⟨11, (-1), 0⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk893 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨11, (-1), 0⟩), (1, .pos ⟨(-14), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk894 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨11, (-1), 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-12), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk895 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-2)⟩), (2, .nonneg ⟨(-7), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk896 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, 0, (-1)⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk897 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨6, 0, (-1)⟩), (1, .nonneg ⟨(-7), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk898 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨8, 0, (-1)⟩), (1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk899 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨11, 0, (-1)⟩), (1, .pos ⟨(-11), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk900 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨9, 0, (-1)⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-11), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk901 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-11), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk902 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨12, 0, (-1)⟩), (1, .pos ⟨(-11), 1, 0⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n60_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk837
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk227
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk809
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk200
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk230, yz_fk199, yz_fk814
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk300, yz_fk869, yz_fk870
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk871, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk871, yz_fk122, yz_fk199, yz_fk209
          ],
        yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk758], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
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
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk872],
        yz_eP 0 [yz_fk872], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51],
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
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk766], yz_eP 0 [yz_fk234],
        yz_eP 0 [yz_fk873], yz_eP 0 [yz_fk874], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk875], yz_eP 0 [yz_fk875],
        yz_eP 0 [yz_fk876], yz_eP 0 [yz_fk876], yz_eN (-1),
        yz_eP 0 [yz_fk238], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk129],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775],
        yz_eP 0 [yz_fk776], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk203], yz_eP 0 [yz_fk203],
        yz_eP 0 [yz_fk201], yz_eP 0 [yz_fk778], yz_eP 0 [yz_fk852],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk821], yz_eP 0 [yz_fk769],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk220]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n60_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk743, yz_fk37, yz_fk49, yz_fk877
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk856
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk837
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk227
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk809
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk857
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk200
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk856
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk838, yz_fk878
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk230, yz_fk199, yz_fk814
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk300, yz_fk869, yz_fk870
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756],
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
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk766], yz_eP 0 [yz_fk234], yz_eP 0 [yz_fk873],
        yz_eP 0 [yz_fk874], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk876],
        yz_eP 0 [yz_fk876], yz_eP 0 [yz_fk871], yz_eP 0 [yz_fk238],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk879], yz_eP 0 [yz_fk769],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk129], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk880], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk776],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk769],
        yz_eP 0 [yz_fk203], yz_eP 0 [yz_fk203], yz_eP 0 [yz_fk201],
        yz_eP 0 [yz_fk778], yz_eP 0 [yz_fk852], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk821], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk220]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n60 : BndCert :=
  (.branch (.pos ⟨(-4), 1, 0⟩)
  yz_n60_leaf1
  yz_n60_leaf2)

/-- Defining equation for `yz_n60`. -/
lemma yz_n60_def : yz_n60 =
  (.branch (.pos ⟨(-4), 1, 0⟩)
  yz_n60_leaf1
  yz_n60_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n61_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk743, yz_fk37, yz_fk49, yz_fk881
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk882
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk837
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk227
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk809
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk883
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk200
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk884, yz_fk794
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk882
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk838, yz_fk885
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1),
        yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk758],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1), yz_eP 0 [yz_fk765],
        yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk886], yz_eP 0 [yz_fk886],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk766], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1),
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk876], yz_eP 0 [yz_fk876],
        yz_eP 0 [yz_fk887], yz_eP 0 [yz_fk305], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk888], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk230],
        yz_eP 0 [yz_fk230], yz_eP 0 [yz_fk129], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk889], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk776],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk769],
        yz_eP 0 [yz_fk203], yz_eP 0 [yz_fk203], yz_eP 0 [yz_fk201],
        yz_eP 0 [yz_fk778], yz_eP 0 [yz_fk852], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk821], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk220]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n61 : BndCert :=
  (.branch (.pos ⟨(-5), 0, 1⟩)
  yz_n60
  yz_n61_leaf2)

/-- Defining equation for `yz_n61`. -/
lemma yz_n61_def : yz_n61 =
  (.branch (.pos ⟨(-5), 0, 1⟩)
  yz_n60
  yz_n61_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n62 : BndCert :=
  (.branch (.pos ⟨(-6), 0, 1⟩)
    yz_n59
    yz_n61)

/-- Defining equation for `yz_n62`. -/
lemma yz_n62_def : yz_n62 =
  (.branch (.pos ⟨(-6), 0, 1⟩)
    yz_n59
    yz_n61) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n63 : BndCert :=
  (.branch (.pos ⟨(-5), 1, 0⟩)
    yz_n57
    yz_n62)

/-- Defining equation for `yz_n63`. -/
lemma yz_n63_def : yz_n63 =
  (.branch (.pos ⟨(-5), 1, 0⟩)
    yz_n57
    yz_n62) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n64_leaf1 : BndCert :=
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
        yz_eP 0 [yz_fk758], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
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
@[expose] def yz_n64_leaf2 : BndCert :=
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
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk899], yz_eP 0 [yz_fk896],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk270], yz_eP 0 [yz_fk270],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk900], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk897], yz_eP 0 [yz_fk897],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk272], yz_eP 0 [yz_fk272],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk901], yz_eP 0 [yz_fk778],
        yz_eN (-1), yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk221],
        yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk902],
        yz_eP 0 [yz_fk898]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n64 : BndCert :=
  (.branch (.nonneg ⟨11, (-1), 0⟩)
  yz_n64_leaf1
  yz_n64_leaf2)

/-- Defining equation for `yz_n64`. -/
lemma yz_n64_def : yz_n64 =
  (.branch (.nonneg ⟨11, (-1), 0⟩)
  yz_n64_leaf1
  yz_n64_leaf2) := rfl

end Papers.arxiv_2410_15329
