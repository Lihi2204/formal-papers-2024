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

public import Papers.arxiv_2410_15329.CertXYPart24

/-!
# Auxiliary Certificate Subtrees (Part 25) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk865 : List (ℕ × LinAtom) :=
  [
    (21, .pos ⟨(-3), 1, 1⟩), (7, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨9, (-7), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk868 : List (ℕ × LinAtom) :=
  [(6, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨8, (-6), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk873 : List (ℕ × LinAtom) :=
  [
    (15, .pos ⟨(-3), 1, 1⟩), (5, .pos ⟨5, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨6, (-5), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk875 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, (-1), (-3)⟩), (2, .pos ⟨0, (-1), 1⟩), (3, .nonneg ⟨(-3), 1, 1⟩),
    (2, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk876 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨9, 0, (-7)⟩), (3, .pos ⟨1, 0, 0⟩), (7, .pos ⟨0, (-1), 1⟩),
    (7, .nonneg ⟨(-3), 1, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk877 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨(-2), (-1), 2⟩), (1, .pos ⟨5, 0, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk879 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk883 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨5, 0, (-3)⟩), (1, .nonneg ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk884 : List (ℕ × LinAtom) :=
  [
    (6, .pos ⟨(-3), 1, 1⟩), (3, .nonneg ⟨(-1), (-2), 2⟩), (4, .pos ⟨5, 0, (-3)⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk885 : List (ℕ × LinAtom) :=
  [
    (15, .pos ⟨(-3), 1, 1⟩), (8, .pos ⟨5, 0, (-3)⟩), (3, .pos ⟨1, (-5), 3⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk886 : List (ℕ × LinAtom) :=
  [
    (15, .pos ⟨(-3), 1, 1⟩), (8, .pos ⟨5, 0, (-3)⟩), (3, .nonneg ⟨1, (-5), 3⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk887 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨5, 0, (-3)⟩), (1, .nonneg ⟨1, (-4), 2⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk888 : List (ℕ × LinAtom) :=
  [
    (6, .pos ⟨(-3), 1, 1⟩), (4, .pos ⟨5, 0, (-3)⟩), (3, .pos ⟨(-1), (-2), 2⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk889 : List (ℕ × LinAtom) :=
  [
    (27, .pos ⟨(-3), 1, 1⟩), (16, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨0, (-9), 7⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk890 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 1, 1⟩), (4, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, (-7), 5⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk892 : List (ℕ × LinAtom) :=
  [
    (24, .pos ⟨(-3), 1, 1⟩), (14, .pos ⟨5, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨0, (-8), 6⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk893 : List (ℕ × LinAtom) :=
  [
    (6, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨5, 0, (-3)⟩), (1, .nonneg ⟨0, (-6), 4⟩),
    (4, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk894 : List (ℕ × LinAtom) :=
  [
    (21, .pos ⟨(-3), 1, 1⟩), (7, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨9, (-7), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk895 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨6, (-6), 1⟩), (6, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨5, 0, (-3)⟩),
    (1, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk896 : List (ℕ × LinAtom) :=
  [(6, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨5, 0, (-3)⟩), (1, .nonneg ⟨8, (-6), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk897 : List (ℕ × LinAtom) :=
  [(5, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨5, 0, (-3)⟩), (1, .nonneg ⟨5, (-5), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk898 : List (ℕ × LinAtom) :=
  [
    (6, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨7, (-7), 1⟩), (2, .pos ⟨5, 0, (-3)⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk900 : List (ℕ × LinAtom) :=
  [
    (15, .pos ⟨(-3), 1, 1⟩), (5, .pos ⟨5, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨6, (-5), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk902 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 1⟩), (2, .pos ⟨5, 0, (-3)⟩), (1, .nonneg ⟨(-4), (-2), 4⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk903 : List (ℕ × LinAtom) :=
  [
    (9, .pos ⟨(-3), 1, 1⟩), (3, .nonneg ⟨(-5), (-3), 5⟩), (8, .pos ⟨5, 0, (-3)⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk904 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨(-2), (-1), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk905 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨0, (-1), 1⟩), (3, .nonneg ⟨(-3), 1, 1⟩), (2, .pos ⟨2, 0, (-1)⟩),
    (1, .nonneg ⟨5, (-1), (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk924 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 1, 1⟩), (7, .nonneg ⟨(-3), 3, (-1)⟩), (6, .pos ⟨1, 0, 0⟩),
    (4, .pos ⟨9, (-7), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk925 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-2), 2, (-1)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk926 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 1, 1⟩), (4, .pos ⟨7, (-5), 0⟩), (5, .nonneg ⟨(-3), 3, (-1)⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk927 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 1, 1⟩), (3, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨8, (-6), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk928 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 1, 1⟩), (5, .nonneg ⟨(-3), 3, (-1)⟩), (6, .pos ⟨1, 0, 0⟩),
    (4, .pos ⟨6, (-5), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk929 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨5, (-3), 0⟩), (1, .pos ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk930 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 3, (-1)⟩), (1, .pos ⟨3, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk931 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨5, (-3), 0⟩), (1, .nonneg ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk932 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (2, .nonneg ⟨(-1), (-2), 2⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩),
    (4, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk933 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, (-5), 3⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk934 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk935 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk936 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (6, .nonneg ⟨1, (-4), 2⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩),
    (4, .pos ⟨0, 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk937 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨(-1), (-2), 2⟩),
    (4, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk938 : List (ℕ × LinAtom) :=
  [
    (7, .nonneg ⟨(-3), 3, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨5, (-3), 0⟩),
    (1, .nonneg ⟨0, (-9), 7⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk939 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 1, 1⟩), (7, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨1, 0, 0⟩),
    (4, .nonneg ⟨0, (-7), 5⟩), (20, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk940 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 1⟩), (6, .pos ⟨2, 0, (-1)⟩), (2, .nonneg ⟨(-3), 3, (-1)⟩),
    (1, .nonneg ⟨0, (-8), 6⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk941 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨0, (-6), 4⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk942 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 1, 1⟩), (7, .nonneg ⟨(-3), 3, (-1)⟩), (6, .pos ⟨1, 0, 0⟩),
    (4, .nonneg ⟨9, (-7), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk943 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 3, (-1)⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨4, (-4), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk944 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 1, 1⟩), (4, .nonneg ⟨7, (-5), 0⟩), (5, .nonneg ⟨(-3), 3, (-1)⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk945 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨6, (-6), 1⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (3, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk946 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 1, 1⟩), (3, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨8, (-6), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk947 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨5, (-5), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk948 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 1, 1⟩), (5, .nonneg ⟨(-3), 3, (-1)⟩), (6, .pos ⟨1, 0, 0⟩),
    (4, .nonneg ⟨6, (-5), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk949 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .nonneg ⟨(-3), (-2), 3⟩),
    (6, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk950 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), (-3), 5⟩), (5, .nonneg ⟨(-3), 3, (-1)⟩), (4, .pos ⟨5, (-3), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk951 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (7, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨2, 1, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk952 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨(-3), 2, 0⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk953 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨2, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk954 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨0, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩), (8, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨2, 4, (-4)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk955 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩),
    (1, .nonneg ⟨1, 3, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk956 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 1, 1⟩), (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨3, 5, (-5)⟩),
    (6, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk957 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 5, (-5)⟩), (5, .nonneg ⟨0, (-5), 3⟩), (7, .pos ⟨1, 0, 0⟩),
    (10, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk958 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 1, (-1)⟩), (1, .pos ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk959 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨1, 2, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk960 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 3, (-3)⟩), (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk961 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-3), 3, (-1)⟩),
    (6, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk962 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨2, 1, (-2)⟩), (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (7, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n73_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk865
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
            xy_fk9, xy_fk6, xy_fk867, xy_fk26, xy_fk6, xy_fk868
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
            xy_fk40, xy_fk37, xy_fk867, xy_fk11, xy_fk37, xy_fk873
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk81, xy_fk33, xy_fk774, xy_fk875
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk81, xy_fk33, xy_fk774, xy_fk876
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk773, xy_fk877, xy_fk774, xy_fk878
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk879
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
            xy_fk40, xy_fk18, xy_fk883, xy_fk40, xy_fk291, xy_fk768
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
            xy_fk777, xy_fk18, xy_fk884, xy_fk777, xy_fk291, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk290, xy_fk291, xy_fk885
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783], xy_eN (-1),
        xy_eP 0 [xy_fk886], xy_eP 0 [xy_fk869], xy_eP 0 [xy_fk887],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk296],
        xy_eP 0 [xy_fk296], xy_eN (-1), xy_eP 0 [xy_fk886],
        xy_eP 0 [xy_fk888], xy_eP 0 [xy_fk888], xy_eP 0 [xy_fk886],
        xy_eP 0 [xy_fk889], xy_eP 0 [xy_fk890], xy_eP 0 [xy_fk789],
        xy_eP 0 [xy_fk891], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk879],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk892], xy_eP 0 [xy_fk893],
        xy_eP 0 [xy_fk894], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk895],
        xy_eP 0 [xy_fk434], xy_eP 0 [xy_fk434], xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk795],
        xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk896],
        xy_eP 0 [xy_fk897], xy_eN (-1), xy_eP 0 [xy_fk898],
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
        xy_eP 0 [xy_fk900], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk901],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk799], xy_eP 0 [xy_fk73],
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
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk883], xy_eP 0 [xy_fk902],
        xy_eN (-1), xy_eP 0 [xy_fk903], xy_eP 0 [xy_fk804],
        xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk882], xy_eP 0 [xy_fk882],
        xy_eP 0 [xy_fk869], xy_eN (-1), xy_eP 0 [xy_fk73],
        xy_eP 0 [xy_fk904], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk806],
        xy_eP 0 [xy_fk806], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk905],
        xy_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n73 : BndCert :=
  (.branch (.pos ⟨5, 0, (-3)⟩)
  xy_n73_leaf1
  xy_n72)

/-- Defining equation for `xy_n73`. -/
lemma xy_n73_def : xy_n73 =
  (.branch (.pos ⟨5, 0, (-3)⟩)
  xy_n73_leaf1
  xy_n72) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n74_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk924
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk866
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk925, xy_fk926
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk867, xy_fk26, xy_fk6, xy_fk927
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
            xy_fk40, xy_fk37, xy_fk867, xy_fk11, xy_fk37, xy_fk928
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
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk929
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
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk930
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
            xy_fk40, xy_fk18, xy_fk931, xy_fk40, xy_fk291, xy_fk768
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
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk930
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk932, xy_fk777, xy_fk291, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk290, xy_fk291, xy_fk933
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk934], xy_eP 0 [xy_fk772], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783], xy_eN (-1),
        xy_eP 0 [xy_fk935], xy_eP 0 [xy_fk869], xy_eP 0 [xy_fk936],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk296],
        xy_eP 0 [xy_fk296], xy_eN (-1), xy_eP 0 [xy_fk935],
        xy_eP 0 [xy_fk937], xy_eP 0 [xy_fk937], xy_eP 0 [xy_fk935],
        xy_eP 0 [xy_fk938], xy_eP 0 [xy_fk939], xy_eP 0 [xy_fk789],
        xy_eP 0 [xy_fk891], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk929],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk940], xy_eP 0 [xy_fk941],
        xy_eP 0 [xy_fk942], xy_eP 0 [xy_fk943], xy_eP 0 [xy_fk944],
        xy_eP 0 [xy_fk945], xy_eP 0 [xy_fk434], xy_eP 0 [xy_fk434],
        xy_eN (-1), xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk795],
        xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk73],
        xy_eP 0 [xy_fk946], xy_eP 0 [xy_fk947], xy_eP 0 [xy_fk930],
        xy_eP 0 [xy_fk930], xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796],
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
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk798],
        xy_eP 0 [xy_fk948], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk901],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk949], xy_eP 0 [xy_fk73],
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
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk931], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk950], xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk804],
        xy_eP 0 [xy_fk882], xy_eP 0 [xy_fk882], xy_eP 0 [xy_fk869],
        xy_eN (-1), xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk817], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk863], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk905], xy_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n74 : BndCert :=
  (.branch (.pos ⟨3, (-3), 1⟩)
  xy_n73
  xy_n74_leaf2)

/-- Defining equation for `xy_n74`. -/
lemma xy_n74_def : xy_n74 =
  (.branch (.pos ⟨3, (-3), 1⟩)
  xy_n73
  xy_n74_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n75_leaf2 : BndCert :=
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk773, xy_fk40, xy_fk951, xy_fk388
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
            xy_fk4, xy_fk41, xy_fk952, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk952, xy_fk24, xy_fk41, xy_fk73
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk73
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk953
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk882
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk954
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk40, xy_fk955, xy_fk813
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk40, xy_fk955, xy_fk956
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk957
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk958], xy_eP 0 [xy_fk958], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk783], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk869],
        xy_eN (-1), xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk860],
        xy_eP 0 [xy_fk861], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk290], xy_eP 0 [xy_fk290],
        xy_eP 0 [xy_fk959], xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk891],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790],
        xy_eN (-1), xy_eP 0 [xy_fk960], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk434], xy_eP 0 [xy_fk434], xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk795],
        xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk73], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk961],
        xy_eP 0 [xy_fk961], xy_eP 0 [xy_fk869], xy_eN (-1),
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk73],
        xy_eP 0 [xy_fk899], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk798], xy_eN (-1), xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk901], xy_eP 0 [xy_fk790], xy_eN (-1),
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
        xy_eP 0 [xy_fk882], xy_eP 0 [xy_fk882], xy_eP 0 [xy_fk869],
        xy_eN (-1), xy_eP 0 [xy_fk73], xy_eP 0 [xy_fk817], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk863], xy_eP 0 [xy_fk962],
        xy_eP 0 [xy_fk962], xy_eP 0 [xy_fk84], xy_eP 0 [xy_fk84]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n75 : BndCert :=
  (.branch (.pos ⟨0, 5, (-3)⟩)
  xy_n74
  xy_n75_leaf2)

/-- Defining equation for `xy_n75`. -/
lemma xy_n75_def : xy_n75 =
  (.branch (.pos ⟨0, 5, (-3)⟩)
  xy_n74
  xy_n75_leaf2) := rfl

end Papers.arxiv_2410_15329
