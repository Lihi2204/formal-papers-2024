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

public import Papers.arxiv_2410_15329.CertYZPart19

/-!
# Auxiliary Certificate Subtrees (Part 20) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1007 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (3, .nonneg ⟨3, (-3), 1⟩), (1, .nonneg ⟨0, 5, (-3)⟩),
    (3, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1011 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (3, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨4, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1013 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (5, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨7, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1015 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 5, (-3)⟩), (1, .pos ⟨0, (-5), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1016 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (5, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨7, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1017 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (3, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨4, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1018 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨0, 5, (-3)⟩), (3, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨3, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1020 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 9, (-7)⟩), (2, .pos ⟨7, (-1), 0⟩), (7, .pos ⟨(-3), (-1), 1⟩),
    (7, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1021 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨7, (-1), 0⟩), (3, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨(-5), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1022 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), 0⟩), (1, .nonneg ⟨(-7), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1023 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), 0⟩), (1, .pos ⟨(-1), (-1), 1⟩), (1, .pos ⟨(-6), 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1024 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), 0⟩), (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-11), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1025 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), (-1), 1⟩), (2, .nonneg ⟨5, (-1), 0⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1026 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), 0⟩), (1, .pos ⟨(-13), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1027 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-9), 1, 0⟩), (1, .pos ⟨7, (-1), 0⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1028 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), 0⟩), (1, .pos ⟨(-14), 1, 0⟩), (7, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1029 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), 0⟩), (1, .pos ⟨(-10), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1030 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-12), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1031 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), 0⟩), (1, .pos ⟨(-8), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1032 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 9, (-7)⟩), (2, .pos ⟨7, (-1), 0⟩), (7, .pos ⟨(-3), (-1), 1⟩),
    (7, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1033 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨(-6), 1, 0⟩), (1, .nonneg ⟨9, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1034 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨7, (-1), 0⟩), (3, .pos ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨(-5), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1035 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), (-1), 1⟩), (2, .pos ⟨5, (-1), 0⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1036 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), 0⟩), (1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨(-6), 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1037 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), 0⟩), (1, .pos ⟨(-7), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1038 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, 9, (-7)⟩), (1, .nonneg ⟨0, (-9), 7⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1039 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨10, 0, (-1)⟩), (1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨(-3), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1040 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨8, 0, (-1)⟩), (5, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1041 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 9, (-7)⟩), (2, .pos ⟨(-1), (-1), 1⟩), (7, .pos ⟨(-3), (-1), 1⟩),
    (2, .nonneg ⟨11, 0, (-1)⟩), (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1042 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 9, (-7)⟩), (2, .nonneg ⟨13, 0, (-1)⟩), (9, .pos ⟨(-3), (-1), 1⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1043 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 9, (-7)⟩), (9, .pos ⟨(-3), (-1), 1⟩), (2, .nonneg ⟨12, 0, (-1)⟩),
    (3, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1044 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 9, (-7)⟩), (2, .nonneg ⟨7, (-1), 0⟩), (7, .pos ⟨(-3), (-1), 1⟩),
    (7, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1045 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨7, (-1), 0⟩), (3, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨(-5), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1046 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-1), 0⟩), (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-11), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1047 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-1), 0⟩), (1, .pos ⟨(-13), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1048 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-9), 1, 0⟩), (1, .nonneg ⟨7, (-1), 0⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1049 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-1), 0⟩), (1, .pos ⟨(-14), 1, 0⟩), (7, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1050 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-1), 0⟩), (1, .pos ⟨(-10), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1051 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-1), 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-12), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1052 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-1), 0⟩), (1, .pos ⟨(-8), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1053 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 9, (-7)⟩), (2, .nonneg ⟨7, (-1), 0⟩), (7, .pos ⟨(-3), (-1), 1⟩),
    (7, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1054 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨7, (-1), 0⟩), (3, .pos ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨(-5), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1055 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 9, (-7)⟩), (7, .pos ⟨(-3), (-1), 1⟩), (9, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨6, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1056 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨6, (-1), 0⟩),
    (1, .pos ⟨(-5), 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1057 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨(-9), 3, (-1)⟩), (2, .nonneg ⟨6, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1058 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 2, (-1)⟩), (1, .nonneg ⟨6, (-1), 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1059 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-11), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1060 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-13), 1, 0⟩), (7, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1061 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-9), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1062 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, (-1), 0⟩), (1, .pos ⟨(-10), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1063 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-12), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1064 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, (-1), 0⟩), (1, .pos ⟨(-8), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1065 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 9, (-7)⟩), (7, .pos ⟨(-3), (-1), 1⟩), (9, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨6, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1066 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨(-3), 2, (-1)⟩), (1, .nonneg ⟨6, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1067 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨6, (-1), 0⟩),
    (1, .nonneg ⟨(-5), 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1068 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨(-9), 3, (-1)⟩), (2, .nonneg ⟨6, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1069 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 2, (-1)⟩), (1, .nonneg ⟨6, (-1), 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1070 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 1, 0⟩), (1, .nonneg ⟨6, (-1), 0⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n78_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk1038
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk127, yz_fk47, yz_fk199, yz_fk257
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
            yz_fk53, yz_fk58, yz_fk1025, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk812, yz_fk2, yz_fk199, yz_fk260
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1015],
        yz_eP 0 [yz_fk1015], yz_eP 0 [yz_fk969], yz_eN (-1),
        yz_eP 0 [yz_fk970], yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1),
        yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk969],
        yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eN (-1),
        yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1016], yz_eP 0 [yz_fk1016],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1017], yz_eP 0 [yz_fk1017],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk978], yz_eN (-1),
        yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk819], yz_eP 0 [yz_fk819],
        yz_eP 0 [yz_fk980], yz_eN (-1), yz_eP 0 [yz_fk1033],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk1018],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk983], yz_eP 0 [yz_fk983], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1035], yz_eP 0 [yz_fk1035], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1039], yz_eP 0 [yz_fk778], yz_eN (-1),
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1022], yz_eP 0 [yz_fk1022],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk1040]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n78_leaf2 : BndCert :=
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
            yz_fk47, yz_fk58, yz_fk127, yz_fk47, yz_fk199, yz_fk257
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
            yz_fk53, yz_fk58, yz_fk1025, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk812, yz_fk2, yz_fk199, yz_fk260
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1015],
        yz_eP 0 [yz_fk1015], yz_eP 0 [yz_fk969], yz_eN (-1),
        yz_eP 0 [yz_fk970], yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1),
        yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk969],
        yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eN (-1),
        yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1016], yz_eP 0 [yz_fk1016],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1017], yz_eP 0 [yz_fk1017],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1041], yz_eP 0 [yz_fk978],
        yz_eN (-1), yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk819],
        yz_eP 0 [yz_fk819], yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk1042],
        yz_eP 0 [yz_fk1033], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1018],
        yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk980],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk983], yz_eP 0 [yz_fk983],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1035], yz_eP 0 [yz_fk1035],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1039], yz_eP 0 [yz_fk778],
        yz_eN (-1), yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1022],
        yz_eP 0 [yz_fk1022], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1043],
        yz_eP 0 [yz_fk1040]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n78 : BndCert :=
  (.branch (.nonneg ⟨0, (-9), 7⟩)
  yz_n78_leaf1
  yz_n78_leaf2)

/-- Defining equation for `yz_n78`. -/
lemma yz_n78_def : yz_n78 =
  (.branch (.nonneg ⟨0, (-9), 7⟩)
  yz_n78_leaf1
  yz_n78_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n79_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk1044
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk1007, yz_fk37, yz_fk49, yz_fk1045
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk1046
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk1025, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk1025, yz_fk53, yz_fk199, yz_fk1047
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk962, yz_fk199, yz_fk1048
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk812, yz_fk2, yz_fk199, yz_fk260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk812, yz_fk2, yz_fk199, yz_fk1049
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk1050
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk1051
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk1013, yz_fk199, yz_fk1052
          ],
        yz_eP 0 [yz_fk1053], yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1015], yz_eP 0 [yz_fk1015],
        yz_eP 0 [yz_fk969], yz_eN (-1), yz_eP 0 [yz_fk970], yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974],
        yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eN (-1), yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1016],
        yz_eP 0 [yz_fk1016], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1017],
        yz_eP 0 [yz_fk1017], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk978], yz_eN (-1), yz_eP 0 [yz_fk980],
        yz_eP 0 [yz_fk819], yz_eP 0 [yz_fk819], yz_eP 0 [yz_fk980],
        yz_eN (-1), yz_eP 0 [yz_fk1033], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1054], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk983],
        yz_eP 0 [yz_fk983], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1035],
        yz_eP 0 [yz_fk1035], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1039],
        yz_eP 0 [yz_fk778], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1022], yz_eP 0 [yz_fk1022], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk127]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n79 : BndCert :=
  (.branch (.pos ⟨(-7), 1, 0⟩)
  yz_n78
  yz_n79_leaf2)

/-- Defining equation for `yz_n79`. -/
lemma yz_n79_def : yz_n79 =
  (.branch (.pos ⟨(-7), 1, 0⟩)
  yz_n78
  yz_n79_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n80_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk1020
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk1007, yz_fk37, yz_fk49, yz_fk1021
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk1022, yz_fk1023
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
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk1024
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk1025, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk1025, yz_fk53, yz_fk199, yz_fk1026
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk962, yz_fk199, yz_fk1027
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk812, yz_fk2, yz_fk199, yz_fk260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk812, yz_fk2, yz_fk199, yz_fk1028
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk1029
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk1030
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk1013, yz_fk199, yz_fk1031
          ],
        yz_eP 0 [yz_fk1032], yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1015], yz_eP 0 [yz_fk1015],
        yz_eP 0 [yz_fk969], yz_eN (-1), yz_eP 0 [yz_fk970], yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974],
        yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eN (-1), yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1016],
        yz_eP 0 [yz_fk1016], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1017],
        yz_eP 0 [yz_fk1017], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk978], yz_eN (-1), yz_eP 0 [yz_fk980],
        yz_eP 0 [yz_fk819], yz_eP 0 [yz_fk819], yz_eP 0 [yz_fk980],
        yz_eN (-1), yz_eP 0 [yz_fk1033], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1034], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk983],
        yz_eP 0 [yz_fk983], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1035],
        yz_eP 0 [yz_fk1035], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk778], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1036], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk1037]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n80 : BndCert :=
  (.branch (.pos ⟨7, (-1), 0⟩)
  yz_n80_leaf1
  yz_n79)

/-- Defining equation for `yz_n80`. -/
lemma yz_n80_def : yz_n80 =
  (.branch (.pos ⟨7, (-1), 0⟩)
  yz_n80_leaf1
  yz_n79) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n81_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk1055
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk1007, yz_fk37, yz_fk49, yz_fk1056
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk1057
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk259, yz_fk1058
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
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk1059
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk1025, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk1025, yz_fk53, yz_fk199, yz_fk1060
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk962, yz_fk199, yz_fk1061
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk1062
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk1063
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk1013, yz_fk199, yz_fk1064
          ],
        yz_eP 0 [yz_fk1065], yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1015], yz_eP 0 [yz_fk1015],
        yz_eP 0 [yz_fk969], yz_eN (-1), yz_eP 0 [yz_fk970], yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974],
        yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eN (-1), yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1016],
        yz_eP 0 [yz_fk1016], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1017],
        yz_eP 0 [yz_fk1017], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk978], yz_eN (-1), yz_eP 0 [yz_fk980],
        yz_eP 0 [yz_fk1066], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk980],
        yz_eN (-1), yz_eP 0 [yz_fk812], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1067], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk983],
        yz_eP 0 [yz_fk983], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1035],
        yz_eP 0 [yz_fk1035], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk778], yz_eP 0 [yz_fk1068], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1069], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk1070]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n81 : BndCert :=
  (.branch (.pos ⟨(-6), 1, 0⟩)
  yz_n80
  yz_n81_leaf2)

/-- Defining equation for `yz_n81`. -/
lemma yz_n81_def : yz_n81 =
  (.branch (.pos ⟨(-6), 1, 0⟩)
  yz_n80
  yz_n81_leaf2) := rfl

end Papers.arxiv_2410_15329
