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

public import Papers.arxiv_2410_15329.CertYZPart1

/-!
# Auxiliary Certificate Subtrees (Part 2) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk16 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 1, (-1)⟩), (3, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk134 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 1, 0⟩), (1, .nonneg ⟨7, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk135 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, 0, (-1)⟩), (1, .pos ⟨(-7), 1, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk136 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .nonneg ⟨6, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk137 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk138 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), (-1), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk148 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨6, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk156 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 1, 1⟩), (1, .nonneg ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk157 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, 1, (-3)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk159 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-2)⟩), (1, .pos ⟨(-3), 1, 0⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk160 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-2), (-2), 2⟩), (2, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk161 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-3)⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk162 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, 3, (-5)⟩),
    (5, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk163 : List (ℕ × LinAtom) := [(1, .pos ⟨0, 2, (-2)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk164 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨4, 2, (-4)⟩), (4, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk167 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk168 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨6, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk170 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-5), 3⟩),
    (3, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk171 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, (-3), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk172 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-4), 2⟩), (2, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk173 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-3), 1⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk174 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk175 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-2), (-1), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk176 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-2)⟩), (2, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk177 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨5, 3, (-5)⟩), (1, .pos ⟨1, 0, 0⟩),
    (5, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk178 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 1, (-3)⟩), (2, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk179 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨4, 2, (-4)⟩), (2, .pos ⟨(-2), 1, 0⟩), (4, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk180 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk181 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk184 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨7, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk187 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk188 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨3, (-3), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk189 : List (ℕ × LinAtom) := [(2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨4, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk190 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-2)⟩), (1, .pos ⟨(-3), 1, 0⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk198 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-4), 0, 1⟩), (1, .nonneg ⟨4, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk199 : List (ℕ × LinAtom) := [(1, .nonneg ⟨(-8), 0, 0⟩), (8, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk200 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-11), 1, 0⟩), (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk201 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 1, 0⟩), (1, .nonneg ⟨5, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk202 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-13), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk203 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨6, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk204 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-9), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk205 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 1, 0⟩), (1, .nonneg ⟨5, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk206 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-10), 1, 0⟩), (1, .pos ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk207 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨9, 1, (-3)⟩), (2, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk208 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨4, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk209 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-12), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk210 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨8, 0, (-2)⟩), (2, .pos ⟨(-4), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk211 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨9, 1, (-3)⟩), (2, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk212 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-5), 1, 0⟩), (1, .nonneg ⟨10, 0, (-2)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk213 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨6, 1, (-2)⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk214 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-5), 1, 0⟩), (1, .nonneg ⟨13, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk215 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨4, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk216 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨5, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk217 : List (ℕ × LinAtom) := [(1, .pos ⟨6, 0, (-1)⟩), (1, .pos ⟨(-6), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk218 : List (ℕ × LinAtom) := [(1, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨5, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk219 : List (ℕ × LinAtom) := [(1, .pos ⟨4, 0, (-1)⟩), (1, .pos ⟨(-4), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk220 : List (ℕ × LinAtom) := [(1, .pos ⟨(-7), 1, 0⟩), (1, .pos ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk221 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk222 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 2, (-1)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨6, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk223 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨6, 0, (-1)⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk224 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨6, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk225 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨10, 0, (-3)⟩), (3, .pos ⟨(-7), 1, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk226 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 2, (-1)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨6, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk227 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-10), 2, 0⟩), (2, .nonneg ⟨5, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk228 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 2, (-1)⟩), (1, .pos ⟨(-4), 0, 1⟩), (2, .nonneg ⟨5, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk229 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 0, 1⟩), (1, .nonneg ⟨5, (-1), 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk230 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 0, 1⟩), (1, .nonneg ⟨5, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk231 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨9, 1, (-3)⟩), (3, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨5, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk232 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 0, 1⟩), (1, .nonneg ⟨4, (-1), 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk233 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨9, 1, (-3)⟩), (3, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨5, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk234 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-5), 0, 1⟩), (1, .nonneg ⟨10, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk235 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-5), 0, 1⟩), (1, .nonneg ⟨13, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk236 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨4, (-1), 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk237 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk238 : List (ℕ × LinAtom) := [(1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨5, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk239 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨5, (-1), 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk240 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 2, (-1)⟩), (1, .pos ⟨(-4), 0, 1⟩), (2, .nonneg ⟨5, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n9 : BndCert :=
  (.branch (.nonneg ⟨7, (-1), 0⟩)
    yz_n8
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_e0, yz_e0, yz_e0, yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk114], yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk116
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk118],
        yz_eP 0 [yz_fk119], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eN (-6), yz_eP 0 [yz_fk134],
        yz_eP 0 [yz_fk135], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eN (-6), yz_eP 0 [yz_fk136],
        yz_eP 0 [yz_fk137]]))

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n10 : BndCert :=
  (.branch (.nonneg ⟨3, (-1), 0⟩)
    yz_n7
    yz_n9)

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n11 : BndCert :=
  (.branch (.nonneg ⟨2, (-1), 0⟩)
    yz_n6
    yz_n10)

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n12 : BndCert :=
  (.branch (.nonneg ⟨(-1), (-1), 1⟩)
    yz_n0
    yz_n11)

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n13_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk198, yz_fk199, yz_fk200
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk201, yz_fk114, yz_fk199, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk201, yz_fk114, yz_fk199, yz_fk202
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk203, yz_fk199, yz_fk204
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk205, yz_fk199, yz_fk206
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk207
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk208, yz_fk126, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk208, yz_fk126, yz_fk199, yz_fk209
          ],
        yz_e0, yz_e0, yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk172],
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
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk210],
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
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk211], yz_eP 0 [yz_fk212],
        yz_eP 0 [yz_fk213], yz_eP 0 [yz_fk214], yz_eP 0 [yz_fk181],
        yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk215], yz_eP 0 [yz_fk215],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk216], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk156], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk210],
        yz_eP 0 [yz_fk217], yz_eP 0 [yz_fk217], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk218], yz_eP 0 [yz_fk218],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk219], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk156], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk220]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n13_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk222
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk198, yz_fk199, yz_fk200
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk201, yz_fk114, yz_fk199, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk201, yz_fk114, yz_fk199, yz_fk202
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk205, yz_fk199, yz_fk206
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk207
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk208, yz_fk126, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk208, yz_fk126, yz_fk199, yz_fk209
          ],
        yz_e0, yz_e0, yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk172],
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
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk210],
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
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk211], yz_eP 0 [yz_fk212],
        yz_eN (-1), yz_eP 0 [yz_fk214], yz_eP 0 [yz_fk181],
        yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk215], yz_eP 0 [yz_fk215],
        yz_eP 0 [yz_fk223], yz_eP 0 [yz_fk223], yz_eN (-1),
        yz_eP 0 [yz_fk216], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk156], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk224],
        yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk210], yz_eP 0 [yz_fk190],
        yz_eP 0 [yz_fk225], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk218], yz_eP 0 [yz_fk218], yz_eP 0 [yz_fk203],
        yz_eP 0 [yz_fk203], yz_eN (-1), yz_eP 0 [yz_fk219], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk226], yz_eP 0 [yz_fk156], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk220]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n13 : BndCert :=
  (.branch (.pos ⟨(-6), 0, 1⟩)
  yz_n13_leaf1
  yz_n13_leaf2)

/-- Defining equation for `yz_n13`. -/
lemma yz_n13_def : yz_n13 =
  (.branch (.pos ⟨(-6), 0, 1⟩)
  yz_n13_leaf1
  yz_n13_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n14_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk227
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk228
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk198, yz_fk199, yz_fk200
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk229, yz_fk159
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk230, yz_fk199, yz_fk206
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk231
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk232, yz_fk126, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk232, yz_fk126, yz_fk199, yz_fk209
          ],
        yz_e0, yz_e0, yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk172],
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
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk210],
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
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk233], yz_eP 0 [yz_fk234],
        yz_eN (-1), yz_eP 0 [yz_fk235], yz_eP 0 [yz_fk181],
        yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk236], yz_eP 0 [yz_fk236],
        yz_eP 0 [yz_fk237], yz_eP 0 [yz_fk237], yz_eN (-1),
        yz_eP 0 [yz_fk238], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk156], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk129],
        yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk210], yz_eP 0 [yz_fk190],
        yz_eP 0 [yz_fk225], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eP 0 [yz_fk156], yz_eP 0 [yz_fk239],
        yz_eP 0 [yz_fk239], yz_eP 0 [yz_fk201], yz_eP 0 [yz_fk219],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk240], yz_eP 0 [yz_fk156],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk220]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n14_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk227
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk228
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk198, yz_fk199, yz_fk200
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk229, yz_fk159
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk12
          ],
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
        yz_eP 0 [yz_fk177], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk179],
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk210],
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
        yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk181], yz_eN (-1),
        yz_eP 0 [yz_fk156], yz_eP 0 [yz_fk237], yz_eP 0 [yz_fk237],
        yz_eN (-1), yz_eP 0 [yz_fk184], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk156], yz_eP 0 [yz_fk230], yz_eP 0 [yz_fk230],
        yz_eP 0 [yz_fk129], yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk210],
        yz_eP 0 [yz_fk190], yz_eP 0 [yz_fk225], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eP 0 [yz_fk156],
        yz_eP 0 [yz_fk239], yz_eP 0 [yz_fk239], yz_eP 0 [yz_fk201],
        yz_eP 0 [yz_fk219], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk240],
        yz_eP 0 [yz_fk156], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk220]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n14 : BndCert :=
  (.branch (.pos ⟨(-5), 0, 1⟩)
  yz_n14_leaf1
  yz_n14_leaf2)

/-- Defining equation for `yz_n14`. -/
lemma yz_n14_def : yz_n14 =
  (.branch (.pos ⟨(-5), 0, 1⟩)
  yz_n14_leaf1
  yz_n14_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n15 : BndCert :=
  (.branch (.pos ⟨(-5), 1, 0⟩)
    yz_n13
    yz_n14)

/-- Defining equation for `yz_n15`. -/
lemma yz_n15_def : yz_n15 =
  (.branch (.pos ⟨(-5), 1, 0⟩)
    yz_n13
    yz_n14) := rfl

end Papers.arxiv_2410_15329
