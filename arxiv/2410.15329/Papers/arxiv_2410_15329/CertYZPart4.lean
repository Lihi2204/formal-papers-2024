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

public import Papers.arxiv_2410_15329.CertYZPart3

/-!
# Auxiliary Certificate Subtrees (Part 4) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk37 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨0, (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-2), 2, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk144 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk145 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 2, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk147 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-8), 2, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk149 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-9), 3, (-1)⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk150 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-10), 2, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk151 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-7), 1, 0⟩), (7, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk152 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-6), 2, (-1)⟩), (5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk153 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨7, (-1), (-1)⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨(-13), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk154 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-4), 0, 1⟩), (1, .nonneg ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk155 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, (-2)⟩), (4, .pos ⟨1, 0, 0⟩), (2, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk158 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 0, 1⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk165 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨(-5), 0, 1⟩), (1, .nonneg ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk169 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 0, 1⟩), (1, .pos ⟨(-3), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨7, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk182 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨7, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk183 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨(-4), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk185 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk186 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (2, .pos ⟨(-6), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk191 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-6), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk192 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨(-5), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk194 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .nonneg ⟨(-9), 3, (-1)⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk195 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-6), 2, (-1)⟩), (5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk196 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-4), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk197 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (2, .pos ⟨(-7), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk289 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 2, 0⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk290 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-8), 2, 0⟩), (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk292 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-6), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk294 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 1, 1⟩), (2, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk296 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-6), 1, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk297 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 2, (-1)⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk298 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-10), 3, 0⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk299 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk306 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 2, (-1)⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk307 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk308 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, (-3), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk310 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨6, (-2), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk312 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk313 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-3), 1⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk314 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 5, (-3)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk315 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 3, (-1)⟩), (1, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk316 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, (-1), 0⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk317 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, (-3), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk318 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 2, 0⟩), (2, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk319 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk320 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨(-6), 0, 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk321 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨5, 1, (-3)⟩), (3, .pos ⟨(-1), (-2), 2⟩), (4, .pos ⟨(-2), 1, 0⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk322 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 1, (-3)⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk323 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk324 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, 0, (-3)⟩), (3, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk325 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨3, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk326 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-2), 1, 0⟩), (4, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨8, 0, (-4)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk327 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 1, (-3)⟩), (1, .nonneg ⟨(-5), 3, (-1)⟩), (4, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk328 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), 5, (-3)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk329 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 1, (-3)⟩), (1, .pos ⟨(-5), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk330 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 3, (-5)⟩), (1, .pos ⟨(-5), (-1), 3⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk331 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 0, (-3)⟩), (3, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk332 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 3, (-5)⟩), (1, .pos ⟨(-5), (-1), 3⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk333 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 1, (-3)⟩), (1, .pos ⟨(-5), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk334 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (5, .pos ⟨(-5), (-1), 3⟩),
    (3, .nonneg ⟨11, 0, (-5)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk335 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, 0, (-3)⟩), (1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨(-5), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk336 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-2), 1⟩), (1, .pos ⟨3, (-1), 0⟩), (1, .pos ⟨(-5), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk337 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨(-2), 2, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk338 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 1, (-3)⟩), (1, .pos ⟨(-5), 3, (-1)⟩), (4, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk339 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 3, (-5)⟩), (1, .pos ⟨(-5), 3, (-1)⟩), (6, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk340 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 0, (-1)⟩), (1, .pos ⟨(-1), (-2), 2⟩), (1, .pos ⟨(-5), 3, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk341 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨3, 0, (-1)⟩), (1, .pos ⟨(-5), 3, (-1)⟩), (1, .pos ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk342 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 3, (-5)⟩), (1, .pos ⟨(-5), 3, (-1)⟩), (6, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk343 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 1, (-3)⟩), (1, .pos ⟨(-5), 3, (-1)⟩), (4, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk344 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨11, 0, (-5)⟩), (5, .pos ⟨(-5), 3, (-1)⟩),
    (15, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk345 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨7, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-5), 3, (-1)⟩),
    (9, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk346 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-2), 1⟩), (1, .pos ⟨3, (-1), 0⟩), (1, .pos ⟨(-5), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk347 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨9, (-3), (-1)⟩), (2, .pos ⟨(-5), 3, (-1)⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n20_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk145
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk147
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk149
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk150
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk151, yz_fk152
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk151, yz_fk153
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk76, yz_fk154, yz_fk155
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk76, yz_fk154, yz_fk156
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk157
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk158, yz_fk159
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk158, yz_fk156
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk162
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
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk157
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
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk147
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk165, yz_fk166
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk165, yz_fk156
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk46, yz_fk168, yz_fk169, yz_fk156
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
        yz_eP 0 [yz_fk177], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk179],
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk178], yz_eN (-1),
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk181], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk182], yz_eP 0 [yz_fk182], yz_eP 0 [yz_fk183],
        yz_eP 0 [yz_fk184], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk185], yz_eP 0 [yz_fk185], yz_eP 0 [yz_fk186],
        yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk178], yz_eN (-1), yz_eP 0 [yz_fk190], yz_eN (-1),
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk191], yz_eP 0 [yz_fk191], yz_eP 0 [yz_fk192],
        yz_eP 0 [yz_fk193], yz_eP 0 [yz_fk194], yz_eN (-1),
        yz_eP 0 [yz_fk195], yz_eN (-1), yz_eP 0 [yz_fk196],
        yz_eP 0 [yz_fk196], yz_eP 0 [yz_fk197]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n20 : BndCert :=
  (.branch (.nonneg ⟨7, (-1), (-1)⟩)
  yz_n20_leaf1
  yz_n19)

/-- Defining equation for `yz_n20`. -/
lemma yz_n20_def : yz_n20 =
  (.branch (.nonneg ⟨7, (-1), (-1)⟩)
  yz_n20_leaf1
  yz_n19) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n21_leaf1 : BndCert :=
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk313, yz_fk37, yz_fk49, yz_fk314
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk313, yz_fk37, yz_fk49, yz_fk315
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk315
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk316, yz_fk317, yz_fk47, yz_fk318, yz_fk315
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk292, yz_fk294
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk319, yz_fk180, yz_fk24, yz_fk320, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk315
          ],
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
        yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk321], yz_eP 0 [yz_fk321],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk172], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk322], yz_eP 0 [yz_fk322], yz_eN (-1), yz_eN (-1),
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
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk179], yz_eP 0 [yz_fk180],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk323], yz_eP 0 [yz_fk323],
        yz_eP 0 [yz_fk324], yz_eP 0 [yz_fk324], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk325], yz_eP 0 [yz_fk325], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk326], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122], yz_eN (-1),
        yz_eP 0 [yz_fk327], yz_eN (-1), yz_eP 0 [yz_fk306], yz_eN (-1),
        yz_eP 0 [yz_fk307], yz_eP 0 [yz_fk307], yz_eP 0 [yz_fk117],
        yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk328],
        yz_eN (-1), yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk327], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk308], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk327], yz_eP 0 [yz_fk310], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk312],
        yz_eP 0 [yz_fk312], yz_eP 0 [yz_fk115], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n21_leaf2 : BndCert :=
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk313, yz_fk37, yz_fk49, yz_fk314
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk313, yz_fk37, yz_fk49, yz_fk315
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk315
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk290
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk316, yz_fk317, yz_fk47, yz_fk318, yz_fk315
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk329
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0,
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
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk330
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
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk329
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk319, yz_fk180, yz_fk24, yz_fk320, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk319, yz_fk46, yz_fk331, yz_fk320, yz_fk329
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk315
          ],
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
        yz_eP 0 [yz_fk332], yz_eP 0 [yz_fk333], yz_eP 0 [yz_fk179],
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk333], yz_eN (-1),
        yz_eP 0 [yz_fk323], yz_eP 0 [yz_fk323], yz_eP 0 [yz_fk324],
        yz_eP 0 [yz_fk324], yz_eN (-1), yz_eP 0 [yz_fk333],
        yz_eP 0 [yz_fk325], yz_eP 0 [yz_fk325], yz_eP 0 [yz_fk333],
        yz_eP 0 [yz_fk334], yz_eP 0 [yz_fk326], yz_eP 0 [yz_fk138],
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
        yz_eP 0 [yz_fk335], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk306],
        yz_eN (-1), yz_eP 0 [yz_fk307], yz_eP 0 [yz_fk307],
        yz_eP 0 [yz_fk117], yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187],
        yz_eP 0 [yz_fk328], yz_eN (-1), yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk308],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk310],
        yz_eP 0 [yz_fk333], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk312], yz_eP 0 [yz_fk312], yz_eP 0 [yz_fk115],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n21 : BndCert :=
  (.branch (.nonneg ⟨5, 1, (-3)⟩)
  yz_n21_leaf1
  yz_n21_leaf2)

/-- Defining equation for `yz_n21`. -/
lemma yz_n21_def : yz_n21 =
  (.branch (.nonneg ⟨5, 1, (-3)⟩)
  yz_n21_leaf1
  yz_n21_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n22_leaf2 : BndCert :=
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk316, yz_fk336, yz_fk76, yz_fk316, yz_fk337
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk338
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0,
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
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk339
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
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk338
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk319, yz_fk180, yz_fk24, yz_fk320, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk319, yz_fk46, yz_fk331, yz_fk320, yz_fk338
          ],
        yz_e0, yz_e0,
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
        yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk340], yz_eP 0 [yz_fk340],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk172], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk341], yz_eP 0 [yz_fk341], yz_eN (-1), yz_eN (-1),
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
        yz_eP 0 [yz_fk342], yz_eP 0 [yz_fk343], yz_eP 0 [yz_fk179],
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk343], yz_eN (-1),
        yz_eP 0 [yz_fk323], yz_eP 0 [yz_fk323], yz_eP 0 [yz_fk324],
        yz_eP 0 [yz_fk324], yz_eN (-1), yz_eP 0 [yz_fk343],
        yz_eP 0 [yz_fk325], yz_eP 0 [yz_fk325], yz_eP 0 [yz_fk343],
        yz_eP 0 [yz_fk344], yz_eP 0 [yz_fk326], yz_eP 0 [yz_fk138],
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
        yz_eP 0 [yz_fk345], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk306],
        yz_eN (-1), yz_eP 0 [yz_fk307], yz_eP 0 [yz_fk307],
        yz_eP 0 [yz_fk117], yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk346],
        yz_eP 0 [yz_fk346], yz_eP 0 [yz_fk308], yz_eP 0 [yz_fk308],
        yz_eN (-1), yz_eP 0 [yz_fk347], yz_eN (-1), yz_eP 0 [yz_fk310],
        yz_eP 0 [yz_fk343], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk312], yz_eP 0 [yz_fk312], yz_eP 0 [yz_fk115],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113],
        yz_eP 0 [yz_fk113], yz_eP 0 [yz_fk113]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n22 : BndCert :=
  (.branch (.nonneg ⟨5, (-3), 1⟩)
  yz_n21
  yz_n22_leaf2)

/-- Defining equation for `yz_n22`. -/
lemma yz_n22_def : yz_n22 =
  (.branch (.nonneg ⟨5, (-3), 1⟩)
  yz_n21
  yz_n22_leaf2) := rfl

end Papers.arxiv_2410_15329
