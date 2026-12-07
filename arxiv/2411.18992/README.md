# Optimal $L(2,1)$-labeling of certain strong graph bundles cycles over cycles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Irena Hrastnik Ladinek's preprint *Optimal $L(2,1)$-labeling of certain strong graph bundles cycles over cycles* (`arXiv:2411.18992`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer strictly to the compiled text of `main.tex` (`arXiv:2411.18992`, Irena Hrastnik Ladinek, *Optimal $L(2,1)$-labeling of certain strong graph bundles cycles over cycles*). Each discrepancy has a Lean-verified counterexample and amended statement proved under standard Lean axioms.

### 1. Forward implication in Corollary

- **Source location**: `main.tex`, Section 2, `\label{posledica 1}` (lines 154–157).
- **Compiled statement**: For integers $a, b, n, p$ with $n, p \ge 1$,
  $$|(a \bmod n) - (b \bmod n)| \ge p \iff p \le (|a - b| \bmod n) \le n - p.$$
- **Note**: The backward implication ($\Leftarrow$) holds for all $n, p \ge 1$ and is the only direction used throughout Section 3. However, the forward implication ($\Rightarrow$) does not hold when $(a \bmod n)$ and $(b \bmod n)$ lie near opposite ends of $\{0, \dots, n - 1\}$: their linear difference can exceed $n - p$, making $|a - b| \bmod n > n - p$.
- **Lean counterexample**: [`corollary_one_forward_counterexample`](Papers/arxiv_2411_18992/ModularArithmetic.lean) witnesses $(a, b, n, p) = (10, 0, 11, 2)$ ($1 \le 11$, $1 \le 2$), where $|(10 \bmod 11) - (0 \bmod 11)| = 10 \ge 2$, yet $|10 - 0| \bmod 11 = 10 \not\le 9 = 11 - 2$.
- **Amended statements**:
  - One-way sufficient bound used in Section 3: [`corollary_one_sufficient`](Papers/arxiv_2411_18992/ModularArithmetic.lean).
  - Sharp Lee/cyclic-distance equivalence: [`corollary_one_repaired_lee`](Papers/arxiv_2411_18992/ModularArithmetic.lean), proving $\min(|a - b| \bmod n,\, n - (|a - b| \bmod n)) \ge p \iff p \le (|a - b| \bmod n) \le n - p$.
  - Sharp two-sided linear-difference equivalence: [`corollary_one_repaired_two_sided`](Papers/arxiv_2411_18992/ModularArithmetic.lean), proving $p \le |(a \bmod n) - (b \bmod n)| \le n - p \iff p \le (|a - b| \bmod n) \le n - p$.

### 2. Repeated expression in Step 2(b)(i) for $g_a$

- **Source location**: `main.tex`, Section 3, Proof of Theorem `\label{izrek1}`, Step 2(b)(i) (line 275).
- **Compiled text**: $|g_a(v) - g_a(z)| \ge 1$ since $(4 + a + 2j') \bmod 11 \in \{1, 2, 9, 10\}$ and $11 - [(2 + (4 + a)j') \bmod 11] \in \{1, 2, 9, 10\}$.
- **Note**: The second expression accidentally repeats $2 + (4 + a)j'$ from the preceding bullet for $f_a$ (line 274) instead of $4 + a + 2j'$.
- **Lean counterexample**: [`step2_prose_typo_counterexample`](Papers/arxiv_2411_18992/ModularArithmetic.lean) verifies that for $a = 1$ and $j' = -2$, $11 - ((2 + (4 + 1)(-2)) \bmod 11) = 8 \notin \{1, 2, 9, 10\}$.
- **Formalized statement**: [`step2_seam_dist2_same_g_bounds`](Papers/arxiv_2411_18992/ModularArithmetic.lean) proves $(4 + a + 2j') \bmod 11 \in \{1, 2, 9, 10\}$ and $11 - ((4 + a + 2j') \bmod 11) \in \{1, 2, 9, 10\}$ for all $a \in \{1, 2\}$ and $j' \in \{-2, 2\}$, establishing the $g_a$ bound cleanly in [`gLabel_dist2_cyclicCycleBundle`](Papers/arxiv_2411_18992/MainTheorem.lean).

### 3. Single-node label misprints in Figure 1(b) and Figure 1(c)

- **Source location**: `main.tex`, Section 3, Figure `\ref{slika1}` (`b)` at line 428, `c)` at line 520; caption at lines 597–602).
- **Note**: Two TikZ vertex labels in the $13 \times 11$ grids differ by one typo from the caption formulas $f_2(i, j) = (2i + 6j) \bmod 11$ and $g_1(i, j) = (5i + 2j) \bmod 11$:
  1. In Figure 1(b) (`main.tex` line 428, coordinates `(24.4, 9)` corresponding to $(i, j) = (9, 8)$), the diagram prints `1` instead of $f_2(9, 8) = (18 + 48) \bmod 11 = 0$. Since adjacent vertex $(10, 8)$ receives label `2`, the printed grid has $|1 - 2| = 1 < 2$.
  2. In Figure 1(c) (`main.tex` line 520, coordinates `(5.4, -4)` corresponding to $(i, j) = (4, 9)$), the diagram prints `3` instead of $g_1(4, 9) = (20 + 18) \bmod 11 = 5$. Since adjacent vertex $(4, 8)$ also receives label `3`, the printed grid has $|3 - 3| = 0 < 2$.
- **Lean counterexamples**:
  - [`figure1bTikzLabel_not_isL21Labeling_pathProd`](Papers/arxiv_2411_18992/ExampleAndErrata.lean) and [`figure1bTikzLabel_not_isL21Labeling_bundle`](Papers/arxiv_2411_18992/ExampleAndErrata.lean) refute the $L(2, 1)$-condition for the printed Figure 1(b) grid on $P_{13} \boxtimes P_{11}$ and $C_{13} \boxtimes^{\sigma_8} C_{11}$.
  - [`figure1cTikzLabel_not_isL21Labeling_pathProd`](Papers/arxiv_2411_18992/ExampleAndErrata.lean) and [`figure1cTikzLabel_not_isL21Labeling_bundle`](Papers/arxiv_2411_18992/ExampleAndErrata.lean) refute the $L(2, 1)$-condition for the printed Figure 1(c) grid on $P_{13} \boxtimes P_{11}$ and $C_{13} \boxtimes^{\sigma_5} C_{11}$.
- **Amended statements**: Restoring $(9, 8) \mapsto 0$ in Figure 1(b) and $(4, 9) \mapsto 5$ in Figure 1(c) recovers `fLabel 2` and `gLabel 1`, verified to be valid $L(2, 1)$-labelings on both $P_{13} \boxtimes P_{11}$ and the cycle bundles by [`figure1bTikzLabel_repaired_isL21Labeling_pathProd`](Papers/arxiv_2411_18992/ExampleAndErrata.lean), [`figure1bTikzLabel_repaired_isL21Labeling_bundle`](Papers/arxiv_2411_18992/ExampleAndErrata.lean), [`figure1cTikzLabel_repaired_isL21Labeling_pathProd`](Papers/arxiv_2411_18992/ExampleAndErrata.lean), and [`figure1cTikzLabel_repaired_isL21Labeling_bundle`](Papers/arxiv_2411_18992/ExampleAndErrata.lean).

## Source & Attribution

- **Title**: *Optimal $L(2,1)$-labeling of certain strong graph bundles cycles over cycles*
- **Author(s)**: Irena Hrastnik Ladinek
- **Copyright**: Copyright © 2024 Irena Hrastnik Ladinek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.18992 (`arXiv:2411.18992v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, preliminary lemma, modular claim, corollary, main theorem, proof construction, and benchmark example from `main.tex` is formalized faithfully in Lean 4 using canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers (`SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.strongProd`, `SimpleGraph.IsL21Labeling`, `SimpleGraph.lambdaNumber`, `SimpleGraph.strongBundle`, `SimpleGraph.cycleShiftIso`, and `SimpleGraph.cycleStrongBundle`). All theorems are proved unconditionally under standard Lean axioms with zero `sorry`s and zero external axioms.

In the main theorem (`theorem_one_lambda_eq_ten`), the cycle-order hypothesis "$n$ is a multiple of $11$" is written explicitly as `0 < n` and `11 ∣ n` (so $n \ge 11$, excluding the degenerate empty graph $C_0$). Three source discrepancies discovered during formalization are documented with Lean-verified counterexamples and amended statements in `## Formalization Notes`.

## Source-to-Module Mapping

| Source section (`main.tex`) | Topic | Lean module |
|:--- |:--- |:--- |
| General $L(p,q)$/$L(2,1)$ labelings, $\lambda(G)$, Griggs--Yeh $\Delta + 2$ bound | Reusable distance-labeling foundations | [`PaperLib.Combinatorics.SimpleGraph.DistanceLabeling`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/DistanceLabeling.lean) |
| Strong graph bundles $G \boxtimes^\sigma H$, cyclic shifts $\sigma_\ell$, single-twist normal form, $8$-regularity | Reusable strong-bundle foundations | [`PaperLib.Combinatorics.SimpleGraph.GraphBundle`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/GraphBundle.lean) |
| Section 2 & Section 3 residue arithmetic | Modular separation claims, modulus-`11` bounds, identities | [`ModularArithmetic.lean`](Papers/arxiv_2411_18992/ModularArithmetic.lean) |
| Section 2 (`\label{lemma 1}`, $K_2 \boxtimes H$ seam, normal form) & Section 3 labelings `f_a`, `g_a` | `cyclicCycleBundle`, Griggs--Yeh $\ge 10$ bound, shift interfaces | [`BundlePreliminaries.lean`](Papers/arxiv_2411_18992/BundlePreliminaries.lean) |
| Section 3, Step 1 (`P_m \boxtimes C_n` and `P_m \boxtimes P_n`) | $L(2,1)$-labelings on spanning strong products | [`SpanningProductLabeling.lean`](Papers/arxiv_2411_18992/SpanningProductLabeling.lean) |
| Section 3, Step 2 and Theorem `\label{izrek1}` | Seam separation and $\lambda(C_m \boxtimes^{\sigma_\ell} C_n) = 10$ | [`MainTheorem.lean`](Papers/arxiv_2411_18992/MainTheorem.lean) |
| Section 3, Example and Figure `\ref{slika1}` | $C_{13} \boxtimes^{\sigma_\ell} C_{11}$ ($\ell \in \{3,5,6,8\}$), multi-edge witness, Figure 1 formalization notes | [`ExampleAndErrata.lean`](Papers/arxiv_2411_18992/ExampleAndErrata.lean) |
| Umbrella re-export | Single import entry point (`Papers.arxiv_2411_18992`) | [`../arxiv-2411.18992.lean`](Papers/arxiv_2411_18992/) |

## Verification

Build and check the entire formalization via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2411_18992'
lake exe axioms --module 'Papers.arxiv_2411_18992'
```
