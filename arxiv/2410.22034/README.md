# Hausdorff Dimension and Countable Borel Equivalence Relations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew Marks, Dino Rossegger, and Theodore Slaman, *"Hausdorff dimension and countable Borel equivalence relations"* (`arXiv:2410.22034`).

## Formalization Notes

All items below concern compiled LaTeX in `main.tex` (`arXiv:2410.22034`, Marks–Rossegger–Slaman, *Hausdorff dimension and countable Borel equivalence relations*). Compiling counterexamples on canonical carriers under standard Lean axioms are provided in [Errata.lean](Papers/arxiv_2410_22034/Errata.lean).

### 1. Proposed Gauge Function $t \mapsto t^{1 - 1/t}$ in Proof of Theorem 1.4

- **Source location**: `main.tex`, lines 494–495 (proof of Theorem 1.4).
- **Note**: To prove the Hausdorff dimension $1$ conclusion, the source chooses a gauge function $g \prec \mathrm{id}$ satisfying $g_s \prec g$ for all $s < 1$ (written $s \preceq 1$), proposing $g(t) = t^{1 - 1/t}$. However, for $t \in (0, e^{-1}]$ we have $1 - 1/t < 0$ and $\ln t \le -1$, so $\ln(t^{1 - 1/t}) = (1 - 1/t)\ln t \ge 1/t - 1 \to +\infty$ as $t \to 0^+$. Thus $t^{1 - 1/t} \to +\infty$ as $t \to 0^+$ rather than $0$, and $(1/2)^{1 - 2} = 2 > 1 = 1^{1 - 1}$, so the function fails both right-continuity at $0$ and monotonicity on $[0, \infty)$.
- **Counterexample (`Errata.lean`)**: `tendsto_rpow_one_sub_inv_atTop`, `not_isGauge_rpow_one_sub_inv`, `not_monotoneOn_rpow_one_sub_inv`.
- **Amended formalization**: `logGauge` in [GaugesAndMeasure.lean](Papers/arxiv_2410_22034/GaugesAndMeasure.lean) (`t * (-Real.log t)` on $(0, e^{-1}]$, extended by $0$ on $(-\infty, 0]$ and $e^{-1}$ on $[e^{-1}, \infty)$), verified via `isGauge_logGauge`, `higherOrder_logGauge_id`, and `higherOrder_rpow_logGauge`, yielding `exists_closed_smooth_dimH_eq_one` and `exists_closed_antichain_dimH_eq_one` in [ComeagerAntichain.lean](Papers/arxiv_2410_22034/ComeagerAntichain.lean).

### 2. Target Set $[0, 1]$ vs. $[0, 1]^n$ in Corollary 4.3

- **Source location**: `main.tex`, lines 612 and 622 (statement and proof of Corollary 4.3).
- **Note**: While the abstract and introduction state $A \subset [0, 1]^n$, the statement of Corollary 4.3 asks for $A \subset [0, 1]$ and its proof states $f(A') \subset [0, 1]$ in $\mathbb{R}^n$. For every $n \ge 2$, any subset $A$ of the unit interval $[0, 1] \times \{0\}^{n-1} \subset \mathbb{R}^n$ has $\dim_{\mathrm{H}}(A) \le 1 < n$, and satisfies $H^g(A) = 0$ for the lower-order gauge $g(t) = t^{n - 1/2} \prec (t \mapsto t^n)$.
- **Counterexample (`Errata.lean`)**: `unitSegmentInRn`, `dimH_unitSegmentInRn`, `dimH_le_one_of_subset_unitSegmentInRn`, `dimH_ne_of_subset_unitSegmentInRn`, and `gaugeHausdorffMeasure_eq_zero_of_subset_unitSegmentInRn`.
- **Amended formalization**: `unitCube n` ($[0, 1]^n \subseteq \mathbb{R}^n$), `exists_closed_smooth_unitCube_of_higherOrder`, `exists_closed_smooth_unitCube_dimH`, `exists_closed_antichain_unitCube_of_higherOrder`, and `exists_closed_antichain_unitCube_dimH` in [EuclideanTransfer.lean](Papers/arxiv_2410_22034/EuclideanTransfer.lean).

### 3. Covering Multiplicity, Inverse Gauge, and Strict Inequalities in Proposition 4.2

- **Source location**: `main.tex`, lines 590–593 (proof of Proposition 4.2, case $n > 1$).
- **Note**:
  1. For the bit-interleaving map $j_n \colon 2^\omega \to (2^\omega)^n$, the proof states that $d(x, y) = 2^{-k} \implies d(j_n(x), j_n(y)) = 2^{-\lfloor k/n \rfloor}$ and applies Proposition 4.1 directly to $j_n$ and $j_n^{-1}$ with $h(t) = t^{1/n}$ to obtain $k_1 H^g(B) < H^{g \circ h}(f(B)) < k_2 H^g(B)$. On the basic cylinder $[0] \subset 2^\omega$ of diameter $1/2$, $j_2([0])$ contains sequences differing at bit $1$ (`000...` and `0111...`), so $\mathrm{diam}_{d_\infty}(j_2([0])) = 1 > (1/2)^{1/2} = h(\mathrm{diam}([0]))$, and no single set of diameter $< 1$ covers $j_2([0])$; one must instead cover each bounded set $U$ of diameter $2^{-m}$ by $2^n$ subcubes of diameter $2^{-(\lfloor m/n \rfloor + 1)} \le (2^{-m})^{1/n}$ (giving multiplicity $2^n$), and the induced gauge is $g \circ h^{-1}$ (i.e. $t \mapsto g(t^n)$), not $g \circ h$.
  2. The strict inequalities `<` in line 593 fail whenever $B = \emptyset$ (where both sides are $0$) and should be non-strict (`≤`).
- **Counterexample (`Errata.lean`)**: `interleave2`, `diam_wordCylinder_false`, `diam_image_interleave2_wordCylinder_false`, `rpow_half_lt_diam_image_interleave2_wordCylinder_false`, `not_single_cover_interleave2_wordCylinder_false`, `two_le_card_of_cover_interleave2_wordCylinder_false`, `not_strict_lt_zero_gauge`, and `not_strict_ineq_cantortounit_empty`.
- **Amended formalization**: `cantorInterleave_cover_bound`, `cantorInterleave_symm_cover_bound`, `gaugeHausdorffMeasure_cantorToUnitCubePi_iff` (handling countable coordinate slices where a coordinate is eventually constant by induction on $n$), and `borel_equiv_cantor_unitCube` in [EuclideanTransfer.lean](Papers/arxiv_2410_22034/EuclideanTransfer.lean).

### 4. Prefix-Incompatibility Length Lower Bound in Proof of Lemma 3.4

- **Source location**: `main.tex`, line 432 (proof of Lemma 3.4).
- **Note**: In the extension step of Lemma 3.4, the proof picks $n \in A$ assuming only $n > k'$ and flips $y(t)$ on words $t$ with $|t| = n$ and $t \nsupseteq s$, asserting that $q(t) = q'(t)$ for every $t$ compatible with $s$. When $k' < n < |s|$, the strict prefix $t = s \restriction n$ satisfies $|t| = n$ and $s \not\sqsubseteq t$, yet $t \sqsubseteq s$ is compatible with $s$, modifying forced bits along $[s]$ and potentially emptying $[T_{A, y}] \cap [s]$. Choosing $n \in A$ with $n \ge \max(k' + 1, |s|)$ (available because $A$ is infinite) ensures $s \not\sqsubseteq t$ implies incompatibility with $s$.
- **Counterexample (`Errata.lean`)**: `comeager_good_short_n_witness` and `comeager_good_short_n_empties_treeBranches_inter`.
- **Amended formalization**: `not_isPrefix_of_length_le_of_not_isPrefix` in [Errata.lean](Papers/arxiv_2410_22034/Errata.lean) and the `max k' s.length < n` step in `comeager_good` in [ComeagerAntichain.lean](Papers/arxiv_2410_22034/ComeagerAntichain.lean).

## Source & Attribution

- **Title**: *Hausdorff dimension and countable Borel equivalence relations*
- **Author(s)**: Andrew Marks, Dino Rossegger, Theodore Slaman
- **Copyright**: Copyright © 2024–2025 Andrew Marks, Dino Rossegger, Theodore Slaman (arXiv preprint submitted 2024; *Proc. Amer. Math. Soc.* 2025; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22034 (`arXiv:2410.22034v1`); DOI: https://doi.org/10.1090/proc/17496; *Proceedings of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, propositions, theorems, and corollaries in Sections 2–4 of the source preprint (`main.tex`, lines 250–642) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Ambient Euclidean spaces $\mathbb{R}^n$ in Section 4 are modeled as `EuclideanSpace ℝ (Fin n)` with explicit positive dimension $n > 0$ (matching the paper's decomposition into $n = 1$ and $n > 1$).

- **Section 1 background theorems**: Three historical motivation theorems cited from prior literature in Section 1 (Theorem 1.1 [Kechris–Miller], Theorem 1.2 [Mathias–Soare / Kanovei–Sabok–Zapletal], and Theorem 1.3 [Panagiotopoulos–Wang]) are not invoked anywhere in the proofs of Sections 2–4 and remain unformalized external citations.
- **Discrepancies and repairs**: Four mathematical discrepancies in the source text (detailed in `## Formalization Notes`) have explicit compiling counterexamples on canonical carriers in [Errata.lean](Papers/arxiv_2410_22034/Errata.lean) alongside repaired proofs in the main modules.

## Module Architecture and Source Correspondence

| Module | Source Sections & Results | Key Lean Declarations |
|:--- |:--- |:--- |
| [GaugesAndMeasure.lean](Papers/arxiv_2410_22034/GaugesAndMeasure.lean) | Sec. 2 (gauges, $f \prec g$, $H^g$, Cantor metric), Sec. 3 (Definitions 3.1–3.2, Claim 1, Lemma 3.3, sparse $A$) | `IsGauge`, `HigherOrder`, `openGaugeHausdorffMeasure_eq_gaugeHausdorffMeasure`, `forcedTree`, `treeBranches`, `treeUniformMeasure`, `branchOf`, `map_branchOf_cantorUniformMeasure`, `frostman_claim`, `gaugeHausdorffMeasure_pos_of_sparse`, `exists_infinite_sparse_set`, `logGauge` |
| [ComeagerAntichain.lean](Papers/arxiv_2410_22034/ComeagerAntichain.lean) | Sec. 2 (quasi-orders, Lusin–Novikov), Sec. 3 (Lemma 3.4, Theorem 3.5, Theorem 1.4, Corollary 3.6) | `IsLocallyCountableBorelPreorder`, `IsQuasiOrderAntichain`, `exists_borel_generators_of_isLocallyCountableBorelPreorder`, `comeager_good`, `exists_closed_antichain_of_higherOrder`, `exists_closed_smooth_of_countableBorel`, `dimH_cantor_le_one`, `exists_closed_smooth_dimH_eq_one`, `exists_closed_antichain_dimH_eq_one` |
| [EuclideanTransfer.lean](Papers/arxiv_2410_22034/EuclideanTransfer.lean) | Sec. 4 (Proposition 4.1, Proposition 4.2, Corollary 4.3, Corollary 4.4) | `gaugeRightInv`, `gaugeHausdorffMeasure_image_le_of_cover`, `unitCube`, `cantorToUnitInterval`, `cantorInterleave`, `cantorToUnitCube`, `borel_equiv_cantor_unitCube`, `dimH_unitCube`, `exists_closed_smooth_unitCube_of_higherOrder`, `exists_closed_smooth_unitCube_dimH`, `exists_closed_antichain_unitCube_of_higherOrder`, `exists_closed_antichain_unitCube_dimH` |
| [Errata.lean](Papers/arxiv_2410_22034/Errata.lean) | Counterexamples for Theorem 1.4, Corollary 4.3, Proposition 4.2, and Lemma 3.4 | `not_isGauge_rpow_one_sub_inv`, `dimH_le_one_of_subset_unitSegmentInRn`, `gaugeHausdorffMeasure_eq_zero_of_subset_unitSegmentInRn`, `diam_image_interleave2_wordCylinder_false`, `not_single_cover_interleave2_wordCylinder_false`, `not_strict_lt_zero_gauge`, `comeager_good_short_n_witness` |
| [../arxiv_2410_22034.lean](Papers/arxiv_2410_22034/) | Umbrella re-export | Re-exports all four paper modules under `Papers.arxiv_2410_22034` |

## Verification

Build, lint, module-system, and axiom checks for the umbrella module:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_22034
lake exe axioms --module Papers.arxiv_2410_22034
```
