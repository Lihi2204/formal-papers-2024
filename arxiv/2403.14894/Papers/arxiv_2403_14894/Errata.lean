module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu, "On
   the trajectories of a particle in a translation invariant involutive field",
   arXiv:2403.14894, https://arxiv.org/abs/2403.14894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14894.Basic
public import Papers.arxiv_2403_14894.Orbits
public import Papers.arxiv_2403_14894.KTrajectories
public import Papers.arxiv_2403_14894.KAsymptotics
public import Papers.arxiv_2403_14894.LTrajectories
public import Papers.arxiv_2403_14894.LDensities
public import Papers.arxiv_2403_14894.ParabolicTaxicab

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Statement Discrepancy Counterexamples

This module provides machine-checked counterexamples witnessing the compiled-source statement
discrepancies documented under `## Formalization Notes` in `Papers/arxiv_2403_14894/README.md` for
Cristian Cobeli and Alexandru Zaharescu, *On the trajectories of a particle in a translation
invariant involutive field* (`TrajectoriesArXiv.tex`,
`arXiv:2403.14894`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_14894.errata_lemmaInvolutionsGeneral_no_id`:
  for all integers $\alpha, \beta$, neither $F'$ nor $F''$ equals the identity map, and the
  omitted $+1$ constant term in the proof expansion of $F'(F'(x, y))$ changes the formula at
  $(\alpha, \beta) = (1, 0)$ where $F'(F'(0, 0)) = (2, 0) \neq (0, 0)$.
- `Papers.arxiv_2403_14894.errata_lemmaLL_counterexample_K`:
  the alternating $K$-iterates $K^{[n]}(a, 0)$ and $K^{[n]}(0, b)$ do not satisfy the formula of
  `\label{LemmaLL}` (for instance $K^{[1]}(0, 1) = (2, 1) \neq (3, 1)$ and
  $K^{[2]}(0, 0) = (1, 2) \neq (1, 3)$), whereas $L^{[n]}$ satisfies it for all $a, b, n$.
- `Papers.arxiv_2403_14894.errata_eqGSquare1_t_one`:
  at $t = 1$, $((2t^2 + 1)^2, (2t^2)^2) = (9, 4)$ has
  $\mathcal{R}_K^{|\cdot|}(9, 4) = \{2, 4, 6, 7, 9\}$, which contains only two squares ($4$ and $9$)
  rather than three (the family yields three distinct squares for all $t \ge 2$).
- `Papers.arxiv_2403_14894.errata_eqGSquare2_typo`:
  the literal formula $((2t)^2, (2t^2 - 1)^2)$ in `\eqref{eqGSquare2}` and Table 1's caption fails
  to produce three squares at $t = 2$ (giving $\mathcal{R}_K^{|\cdot|}(16, 49) =
  \{14, 16, 32, 34, 47, 49\}$, with only two squares $4^2$ and $7^2$, and not containing $z = 16$
  as a third square distinct from $x = 16$), whereas the repaired formula
  `squareGen2Repaired t = ((2t^2)^2, (2t^2 - 1)^2)` matches Table 1's rows and produces three
  distinct squares for all $t \ge 2$.
- `Papers.arxiv_2403_14894.errata_lengthK_pointwise_counterexample`:
  the pointwise identity $\mathrm{length}_K(x, y) = 4|2x - y - 1| + 2|x + y - 2|$ in Section 3.5
  fails at $(x, y) = (1, 0)$ ($\mathrm{length}_K(1, 0) = 8 \neq 6$).
- `Papers.arxiv_2403_14894.errata_section4_parabola_sign`:
  the Figure `\label{Figure17parabolas}` caption equation $x + y + 2m = (x - y)^2$ does not hold
  on $\mathscr{P}_L(m, m)$ for $m \neq 0$ (e.g. at $(1, 1) \in \mathscr{P}_L(1, 1)$ where
  $1 + 1 + 2 = 4 \neq 0$), whereas $x + y - 2m = (x - y)^2$ holds identically.
- `Papers.arxiv_2403_14894.errata_section4_vertex_numerator`:
  the intermediate formula $a - \frac{(b - 1)(b - a - 1)}{2}$ in Section 4.4 differs from
  $\frac{a + b - (a - b)^2}{2}$ (e.g. at $(a, b) = (2, 4)$, where `vertexL (2, 4) = 1` while the
  printed intermediate expression evaluates to $1/2$).
- `Papers.arxiv_2403_14894.errata_section61_distances`:
  in Section 6.1, $\mathrm{d}_{\mathrm{pc}}((0, 0), (2016, 2080)) = 64 \neq 127$,
  $\mathrm{d}_{\mathrm{pc}}((0, 0), (1953, 2016)) = 63 \neq 125$, and
  $\mathrm{d}_{\mathrm{pc}}((0, 0), (2023, 2024)) = 127 \neq 83$.

## Source correspondence

* `TrajectoriesArXiv.tex` (`arXiv:2403.14894`):
  * `\label{LemmaInvolutionsGeneral}` (`TrajectoriesArXiv.tex:725-736`):
    `errata_lemmaInvolutionsGeneral_no_id`.
  * `\label{LemmaLL}` (`TrajectoriesArXiv.tex:751-797`): `errata_lemmaLL_counterexample_K`.
  * `\eqref{eqGSquare1}` (`TrajectoriesArXiv.tex:946-949`): `errata_eqGSquare1_t_one`.
  * `\eqref{eqGSquare2}` and Table 1 caption (`TrajectoriesArXiv.tex:955-958, 978`):
    `errata_eqGSquare2_typo`.
  * Section 3.5 (`TrajectoriesArXiv.tex:1288-1291`): `errata_lengthK_pointwise_counterexample`.
  * Figure `\label{Figure17parabolas}` caption (`TrajectoriesArXiv.tex:1368`):
    `errata_section4_parabola_sign`.
  * Section 4.4 (`TrajectoriesArXiv.tex:1482-1483`): `errata_section4_vertex_numerator`.
  * Section 6.1 (`TrajectoriesArXiv.tex:1775-1795`): `errata_section61_distances`.
-/

public section

namespace Papers.arxiv_2403_14894

open PaperLib

section Section2Errata

/-- Neither `fOp1 α β` nor `fOp2 α β` can ever be the identity map for integer parameters
`α, β`; in particular, `fOp1 1 0` is not an involution since `fOp1 1 0 (fOp1 1 0 (0, 0)) = (2, 0)`.
-/
theorem errata_lemmaInvolutionsGeneral_no_id :
    (∀ α β : ℤ, fOp1 α β ≠ id ∧ fOp2 α β ≠ id) ∧
      fOp1 1 0 (fOp1 1 0 (0, 0)) = (2, 0) ∧
      ¬ Function.Involutive (fOp1 1 0) := by
  refine ⟨fun α β ↦ ⟨fOp1_ne_id α β, fOp2_ne_id α β⟩, by simp [fOp1_apply], ?_⟩
  rw [fOp1_involutive_iff_eq_neg_one]
  norm_num

/-- The alternating $K$-iterates `altIter kOp1 kOp2` do not match the triangular-number closed form
at `(n, a) = (2, 0)` and `(n, b) = (1, 1)`, whereas `altIter lOp1 lOp2` does. -/
theorem errata_lemmaLL_counterexample_K :
    altIter kOp1 kOp2 2 (0, 0) = (1, 2) ∧
      altIter lOp1 lOp2 2 (0, 0) = (1, 3) ∧
      altIter kOp1 kOp2 2 (0, 0) ≠
        ((-2 * ((2 + 1) / 2 : ℤ) + 1) * 0 + Nat.genPolygonal 3 (2 * ((2 + 1) / 2 : ℤ) - 1),
         -2 * (2 / 2 : ℤ) * 0 + Nat.genPolygonal 3 (2 * (2 / 2 : ℤ))) ∧
      altIter kOp1 kOp2 1 (0, 1) = (2, 1) ∧
      altIter lOp1 lOp2 1 (0, 1) = (3, 1) ∧
      altIter kOp1 kOp2 1 (0, 1) ≠
        (2 * ((1 + 1) / 2 : ℤ) * 1 + Nat.genPolygonal 3 (2 * ((1 + 1) / 2 : ℤ) - 1),
         (2 * (1 / 2 : ℤ) + 1) * 1 + Nat.genPolygonal 3 (2 * (1 / 2 : ℤ))) := by
  have hk2 : altIter kOp1 kOp2 2 (0, 0) = (1, 2) := by decide
  have hk1 : altIter kOp1 kOp2 1 (0, 1) = (2, 1) := by decide
  refine ⟨hk2, by decide, ?_, hk1, by decide, ?_⟩
  · rw [hk2]
    intro h
    have h2 := congrArg Prod.snd h
    norm_num [PaperLib.Nat.genPolygonal_three_eq] at h2
  · rw [hk1]
    intro h
    have h1 := congrArg Prod.fst h
    norm_num [PaperLib.Nat.genPolygonal_three_eq] at h1

end Section2Errata

section Section3Errata

/-- At `t = 1`, `squareGen1 1 = (9, 4)` has `repAbsFinsetK (squareGen1 1) = {2, 4, 6, 7, 9}`,
containing only two perfect squares (`4` and `9`) because `(2 * 1)^2` coincides with `4`. -/
theorem errata_eqGSquare1_t_one :
    squareGen1 1 = (9, 4) ∧
      repAbsFinsetK (squareGen1 1) = {2, 4, 6, 7, 9} ∧
      ((repAbsFinsetK (squareGen1 1)).filter (fun m ↦ ∃ a ≤ m, a ^ 2 = m)).card = 2 := by
  refine ⟨by rw [squareGen1_def]; decide, ?_, ?_⟩
  · rw [squareGen1_def, repAbsFinsetK_def]
    decide
  · rw [squareGen1_def, repAbsFinsetK_def]
    decide

/-- Using first coordinate `(2 * t)^2` at `t = 2` yields `(16, 49)`, whose `repAbsFinsetK` is
`{14, 16, 32, 34, 47, 49}` with only two squares, whereas `squareGen2Repaired 2 = (64, 49)`
represents three distinct squares `4^2`, `7^2`, `8^2`. -/
theorem errata_eqGSquare2_typo :
    repAbsFinsetK (((2 * 2 : ℕ) ^ 2 : ℕ), ((2 * 2 ^ 2 - 1 : ℕ) ^ 2 : ℕ)) =
        {14, 16, 32, 34, 47, 49} ∧
      ((repAbsFinsetK (((2 * 2 : ℕ) ^ 2 : ℕ), ((2 * 2 ^ 2 - 1 : ℕ) ^ 2 : ℕ))).filter
        (fun m ↦ ∃ a ≤ m, a ^ 2 = m)).card = 2 ∧
      squareGen2Repaired 2 = (64, 49) ∧
      repAbsFinsetK (squareGen2Repaired 2) = {14, 4 ^ 2, 47, 7 ^ 2, 62, 8 ^ 2} := by
  refine ⟨by rw [repAbsFinsetK_def]; decide, by rw [repAbsFinsetK_def]; decide,
    by rw [squareGen2Repaired_def]; decide,
    by rw [squareGen2Repaired_def, repAbsFinsetK_def]; decide⟩

/-- The pointwise identity `lengthK x y = 4 * |2 * x - y - 1| + 2 * |x + y - 2|` fails at
`(1, 0)`, where `lengthK 1 0 = 8` while `4 * |2 * 1 - 0 - 1| + 2 * |1 + 0 - 2| = 6`. -/
theorem errata_lengthK_pointwise_counterexample :
    lengthK 1 0 = 8 ∧
      4 * |2 * (1 : ℤ) - 0 - 1| + 2 * |(1 : ℤ) + 0 - 2| = 6 ∧
      lengthK 1 0 ≠ 4 * |2 * (1 : ℤ) - 0 - 1| + 2 * |(1 : ℤ) + 0 - 2| := by
  rw [lengthK_def]
  norm_num

end Section3Errata

section Section4And6Errata

/-- The parabola containing `orbitL (m, m)` satisfies `x + y - 2 * m = (x - y)^2` rather than
`x + y + 2 * m = (x - y)^2`, witnessed at `(1, 1) ∈ orbitL (1, 1)`. -/
theorem errata_section4_parabola_sign :
    (1, 1) ∈ orbitL (1, 1) ∧
      (1 : ℤ) + 1 + 2 * 1 ≠ (1 - 1) ^ 2 ∧
      (1 : ℤ) + 1 - 2 * 1 = (1 - 1) ^ 2 := by
  refine ⟨self_mem_orbitL (1, 1), by norm_num, by norm_num⟩

/-- At `(a, b) = (2, 4)`, `vertexL (2, 4) = 1` whereas the misprinted expression
`a - (b - 1) * (b - a - 1) / 2` evaluates to `1 / 2`. -/
theorem errata_section4_vertex_numerator :
    vertexL (2, 4) = 1 ∧
      ((2 : ℝ) - ((4 : ℝ) - 1) * ((4 : ℝ) - 2 - 1) / 2) = 1 / 2 ∧
      ((2 : ℝ) - ((4 : ℝ) - 1) * ((4 : ℝ) - 2 - 1) / 2) ≠ (vertexL (2, 4) : ℝ) := by
  have hv : vertexL (2, 4) = 1 := by
    have h2 := two_mul_vertexL_apply 2 4
    linarith
  refine ⟨hv, by norm_num, ?_⟩
  rw [hv]
  norm_num

/-- Exact parabolic-taxicab distances from `(0, 0)` to `(2016, 2080)`, `(1953, 2016)`, and
`(2023, 2024)` are `64`, `63`, and `127`, respectively (disproving `127`, `125`, and `83`). -/
theorem errata_section61_distances :
    dP (0, 0) (2016, 2080) = 64 ∧
      dP (0, 0) (2016, 2080) ≠ 127 ∧
      dP (0, 0) (1953, 2016) = 63 ∧
      dP (0, 0) (1953, 2016) ≠ 125 ∧
      dP (0, 0) (2023, 2024) = 127 ∧
      dP (0, 0) (2023, 2024) ≠ 83 := by
  refine ⟨dP_origin_2016_2080_eq_64, ?_, dP_origin_1953_2016_eq_63, ?_,
    dP_origin_2023_2024, ?_⟩
  · rw [dP_origin_2016_2080_eq_64]; decide
  · rw [dP_origin_1953_2016_eq_63]; decide
  · rw [dP_origin_2023_2024]; decide

end Section4And6Errata

end Papers.arxiv_2403_14894
