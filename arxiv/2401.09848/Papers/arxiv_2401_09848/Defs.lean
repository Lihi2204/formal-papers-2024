module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jan
Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt, "Mixed-Integer Linear Optimization for
Semi-Supervised Optimal Classification Trees", arXiv:2401.09848, https://arxiv.org/abs/2401.09848.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.09848/README.md. -/

public import Mathlib.Data.Fintype.Defs

/-!
# Binary Class Labels for Semi-Supervised Optimal Classification Trees (`arXiv:2401.09848`)

Defines the binary class label inductive type `Papers.arxiv_2401_09848.ClassLabel`
($\{\mathcal{A}, \mathcal{B}\}$) for Section 2 (`preliminary-concepts.tex`, `\label{sec:chapter-1}`)
of Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin Schmidt, *Mixed-Integer Linear Optimization
for Semi-Supervised Optimal Classification Trees* (`arXiv:2401.09848`).

## Main declarations

- `Papers.arxiv_2401_09848.ClassLabel`: binary class labels `.A` and `.B`.

## Source correspondence

Corresponds to `preliminary-concepts.tex` (lines 9–11,
$c \in \{\mathcal{A}, \mathcal{B}\}^n$).
-/

@[expose] public section

namespace Papers.arxiv_2401_09848

/-- Binary class labels $\{\mathcal{A}, \mathcal{B}\}$. -/
inductive ClassLabel : Type
  | A : ClassLabel
  | B : ClassLabel
  deriving DecidableEq, Repr

/-- `Fintype` instance enumerating the two binary class labels `.A` and `.B`. -/
instance : Fintype ClassLabel where
  elems := ⟨{.A, .B}, by decide⟩
  complete x := by cases x <;> decide

end Papers.arxiv_2401_09848
