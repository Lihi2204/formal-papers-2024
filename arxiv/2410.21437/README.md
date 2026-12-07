# Revisiting Fekete's Lemma, Subadditive and Periodic Sequences (`arXiv:2410.21437`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source preprint: Angshuman R. Goswami, *Revisiting Fekete's Lemma, Subadditive and Periodic
Sequences*, `arXiv:2410.21437` (`https://arxiv.org/abs/2410.21437`).

Every counterexample below is formalized on canonical `ℝ` and `ℕ → ℝ` carriers satisfying all
standing assumptions of `arXiv:2410.21437` in
[`Papers/arxiv_2410_21437/Errata.lean`](Papers/arxiv_2410_21437/Errata.lean) (and
[`Papers/arxiv_2410_21437/PeriodicCharacterizations.lean`](Papers/arxiv_2410_21437/PeriodicCharacterizations.lean)).

---

### 1. Hille's subadditive theorem without local upper boundedness or lower boundedness (Section 2)

- **Source location**: `main.tex`, Section 2, Theorem (`\label{T999}`,
  lines 292--293).
- **Note**: The preprint states Hille's subadditive theorem for *every* subadditive function
  $f : [1, \infty) \to \mathbb{R}$ without a regularity or local upper-boundedness hypothesis (e.g.
  continuity on $[1, \infty)$, measurability, or boundedness above on $[1, 2]$) and without a
  lower-boundedness hypothesis on $f(x) / x$ for convergence to a finite real limit.
  1. Even for continuous subadditive functions, $\lim_{x \to \infty} f(x)/x$ need not be finite:
     $f(x) = -x^2$ is continuous and subadditive on $[1, \infty)$, yet $f(x)/x = -x \to -\infty$.
  2. Without local upper boundedness on $[1, 2]$ (or measurability/continuity), a discontinuous
     additive (hence subadditive) function constructed from a Hamel basis need not have a limit
     even in $\overline{\mathbb{R}} = [-\infty, +\infty]$.
- **Lean counterexamples**:
  - `Papers.arxiv_2410_21437.neg_sq_subadditiveOnIci`, `neg_sq_continuousOn_Ici`,
    `tendsto_ereal_neg_sq_div_bot`, and `not_tendsto_real_neg_sq_div` (`Errata.lean`).
  - `Papers.arxiv_2410_21437.exists_additive_subadditiveOnIci_no_ereal_limit` and
    `exists_subadditiveOnIci_no_real_limit` (`Errata.lean`): constructs a $\mathbb{Q}$-linear
    functional $f : \mathbb{R} \to \mathbb{R}$ (using a basis of
    $\mathbb{R} / \mathrm{span}_{\mathbb{Q}}\{1\}$ over $\mathbb{Q}$) with $f(1) = 0$ and
    $f(\sqrt{2}) = -1$, so $f(n + 1)/(n + 1) = 0$ while
    $f(1 + (n + 1)\sqrt{2}) / (1 + (n + 1)\sqrt{2}) \to -1/\sqrt{2} < 0$.
- **Amended statements**:
  - In `FeketeHille.lean`, `hille_tendsto_ereal_of_bddAbove` and
    `hille_tendsto_ereal_of_continuousOn` prove convergence in $\overline{\mathbb{R}}$ to
    $\inf_{x \ge 1} f(x)/x$ under `BddAbove (f '' Set.Icc 1 2)` or `ContinuousOn f (Set.Ici 1)`;
    `hille_tendsto_of_bddAbove` and `hille_tendsto_of_continuousOn` additionally assume
    `BddBelow ((fun x ↦ f x / x) '' Set.Ici 1)` to obtain convergence in $\mathbb{R}$ to
    $\inf_{x \ge 1} f(x)/x$. Note that for Fekete's lemma (`fekete_tendsto_ereal_via_hille` and
    `fekete_tendsto_via_hille`), the piecewise-affine interpolant `seqInterp u` is automatically
    continuous on $[1, \infty)$, so the amended form suffices.

---

### 2. Constant-subsequence characterization of periodic sequences (Section 5)

- **Source location**: `main.tex`, Section 5, merger definitions and
  Theorem (`\label{T102}`, lines 494--541).
- **Note**: The preprint introduces the merger operation $\bigvee_{i=1}^L v_k^i = u_n$ via
  Euclid's division $n = i + k L$ (`IsInterleavedMerger`), whereas the proof merges distinct residue
  classes sharing a value into $\ell \le L$ constant subsequences whose step sizes are no longer
  uniform (`IsPartitionMerger`).
  1. Under general order-preserving partition mergers (which allow $\ell \le L$ value-disjoint
     constant subsequences in the forward direction), the converse fails: partitioning
     $[1, \infty) \cap \mathbb{N}$ into $L = 2$ pairwise value-disjoint constant infinite
     subsequences does not force $u$ to be $L$-periodic unless each index part
     $\mathrm{range}(\varphi_i)$ is closed under $+L$.
  2. Under strict Euclidean round-robin extraction $v_k^i = u_{i + 1 + k \ell}$, a $3$-periodic
     sequence with repeated values inside its period (such as $u = (1, 1, 0, 1, 1, 0, \dots)$)
     cannot be represented by $\ell < 3$ constant round-robin subsequences, nor by $1 \le \ell \le 3$
     value-disjoint constant round-robin subsequences; even the constant sequence $u_n = 1$ of
     period $L = 2$ fails value-disjointness for its two round-robin subsequences.
- **Lean counterexamples**:
  - `Papers.arxiv_2410_21437.nonperiodic_partition_counterexample` and
    `nonperiodic_partition_not_periodic_any_period` (`Errata.lean`), and
    `not_isPeriodicPos_of_nonperiodic_partitionMerger` (`PeriodicCharacterizations.lean`).
  - `Papers.arxiv_2410_21437.periodic_three_no_interleaved_two_counterexample`,
    `periodic_three_no_disjoint_interleaved_le_three`, and `const_one_two_interleaved_not_disjoint`
    (`Errata.lean`), plus `threePeriodic_repeated_witness` (`PeriodicCharacterizations.lean`).
- **Amended statements**:
  - For Euclidean round-robin mergers (`IsInterleavedMerger`): `interleavedMerger_isPeriodicPos_iff`
    establishes the sharp iff characterization with $\ell = L$ constant sequences (omitting pairwise
    value-disjointness).
  - For order-preserving partition mergers (`IsPartitionMerger`):
    `exists_partitionMerger_constant_disjoint_of_isPeriodicPos` gives the faithful forward
    decomposition into $1 \le \ell \le L$ value-disjoint constant infinite subsequences whose index
    parts are $L$-periodic, and `isPeriodicPos_of_periodic_partitionMerger` /
    `isPeriodicPos_iff_periodic_partitionMerger` give the sharp converse and iff characterization
    with part periodicity.

## Source & Attribution

- **Title**: *Revisiting Fekete's Lemma, Subadditive and Periodic Sequences*
- **Author(s)**: Angshuman R. Goswami
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2410.21437 (`arXiv:2410.21437v1`); arXiv math.CA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This Lean 4 formalization covers Sections 1–5 of Angshuman R. Goswami's preprint *Revisiting
Fekete's Lemma, Subadditive and Periodic Sequences* (`arXiv:2410.21437`), proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Throughout the preprint, $\mathbb{N}$ denotes the positive integers $\{1, 2, 3, \dots\}$, which is
represented faithfully via `1 ≤ n` (`n : ℕ`) and `Subadditive.PosSubadditive`. All results are
formalized on canonical real and sequence carriers without additional assumptions beyond the
following two statement clarifications (detailed with compiling counterexamples and repaired
theorems in `## Formalization Notes`):

1. **Hille's subadditive theorem (Section 2)**: The preprint omits local upper boundedness /
   continuity on $[1, \infty)$ (needed for convergence in $\overline{\mathbb{R}}$) and lower
   boundedness of $f(x) / x$ (needed for convergence to a finite limit in $\mathbb{R}$). Both
   amended theorems and counterexamples ($f(x) = -x^2$ and a Hamel-basis additive map) are
   formalized. Since the piecewise-affine interpolant of any sequence is continuous, Fekete's
   subadditive lemma follows directly as stated.
2. **Constant-subsequence characterization of periodic sequences (Section 5)**: The preprint mixes
   fixed-modulus Euclidean round-robin extraction with general constant-subsequence partitions. The
   formalization provides sharp characterizations for both interpretations together with
   counterexamples showing why neither the unqualified round-robin forward reduction to $\ell < L$
   value-disjoint subsequences nor the unqualified partition converse holds.

---

## Section-to-Module Mapping

| Preprint Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2410_21437.lean`](Papers/arxiv_2410_21437/) | Re-exports all six paper modules |
| Section 1 (Subadditive sequences & minorant) | [`SubadditiveMinorant.lean`](Papers/arxiv_2410_21437/SubadditiveMinorant.lean) | `posSubadditive_of_nonneg_of_antitone`, `nonpos_of_posSubadditive_of_one_le_zero`, `sub_le_sub_of_posSubadditive`, `subadditiveMinorant`, `subadditiveMinorant_le`, `posSubadditive_subadditiveMinorant`, `le_subadditiveMinorant_of_posSubadditive`, `eq_subadditiveMinorant_of_between`, `exists_posSubadditive_between` |
| Section 2 (Fekete's lemma via Hille's theorem) | [`FeketeHille.lean`](Papers/arxiv_2410_21437/FeketeHille.lean) | `SubadditiveOnIci`, `seqInterp`, `continuous_seqInterp`, `ae_differentiableAt_seqInterp_Ici`, `subadditiveOnIci_seqInterp`, `posSubadditive_of_subadditiveOnIci`, `iInf_seqInterp_div_ereal`, `sInf_seqInterp_div_eq`, `hille_tendsto_ereal_of_bddAbove`, `hille_tendsto_ereal_of_continuousOn`, `hille_tendsto_of_continuousOn`, `fekete_tendsto_ereal_via_hille`, `fekete_tendsto_via_hille` |
| Section 3 (Ostrowski & Hermite–Hadamard) | [`HermiteHadamard.lean`](Papers/arxiv_2410_21437/HermiteHadamard.lean) | `seqMean`, `seqHeight`, `abs_seqMean_sub_le_seqHeight`, `hermiteHadamard_seq_upper_of_fin`, `hermiteHadamard_seq_lower_of_fin`, `hermiteHadamard_seq_upper`, `hermiteHadamard_seq_even`, `hermiteHadamard_seq_odd`, `hermiteHadamard_seq` |
| Section 4 ($\varepsilon$-Periodicity & interpolation) | [`ApproximatePeriodicity.lean`](Papers/arxiv_2410_21437/ApproximatePeriodicity.lean) | `IsPeriodicOn`, `IsEpsPeriodicOn`, `IsEpsPeriodic`, `isEpsPeriodic_zero_iff`, `periodicMidpoint`, `isEpsPeriodicOn_iff_exists_isPeriodicOn`, `periodicOrbitMidpoint`, `isEpsPeriodic_iff_exists_isPeriodic`, `continuous_linearInterpolate`, `exists_continuousOn_periodic_interp` |
| Section 5 (Periodic sequence characterizations) | [`PeriodicCharacterizations.lean`](Papers/arxiv_2410_21437/PeriodicCharacterizations.lean) | `IsPeriodicPos`, `partialSumSeq`, `blockSumSeq`, `isPeriodicPos_iff_blockSumSeq_const`, `SeqDisjointValues`, `SeqValueSubset`, `IsInterleavedMerger`, `IsPartitionMerger`, `interleavedMerger_isPeriodicPos_iff`, `exists_partitionMerger_constant_disjoint_of_isPeriodicPos`, `isPeriodicPos_iff_periodic_partitionMerger` |
| Statement discrepancy counterexamples | [`Errata.lean`](Papers/arxiv_2410_21437/Errata.lean) | `neg_sq_subadditiveOnIci`, `not_tendsto_real_neg_sq_div`, `exists_additive_subadditiveOnIci_no_ereal_limit`, `nonperiodic_partition_counterexample`, `periodic_three_no_interleaved_two_counterexample`, `const_one_two_interleaved_not_disjoint` |

---

## Verification Summary

All modules compile cleanly under Lean `v4.36.0` (`warningAsError = true`, `module` system),
with zero `sorry`s, passing `runLinter`, `module-system`, `axioms`, and static hygiene checks.
