# Unifying Topological Entropy Notions for Piecewise Continuous Maps on the Interval (`arXiv:2404.10867`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unifying topological entropy notions for piecewise continuous maps on the interval*
- **Author(s)**: A. E. Calderón, E. Villar-Sepúlveda
- **Copyright**: Copyright © 2024 A. E. Calderón, E. Villar-Sepúlveda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.10867 (`arXiv:2404.10867v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the definitions, lemmas, propositions, theorems,
corollaries, and Section 8 examples of A. E. Calderón and E. Villar-Sepúlveda, *Unifying
topological entropy notions for piecewise continuous maps on the interval* (`arXiv:2404.10867v1`).
All declarations reside strictly inside `namespace Papers.arxiv_2404_10867` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no
external megatheorem axioms.

Two compiled statements in the preprint (Theorem 2.4 metric independence on generally non-compact
$A \cap \widetilde X_f$, and Theorem 2.8 without piecewise strict monotonicity) are false as
literally stated; both are formally disproved under standard Lean axioms and paired with sharp
repaired theorems matching the preprint's actual proofs. See
[Formalization Notes](#formalization-notes) for full details.

The formalization builds on canonical interval-subdivision and topological-entropy interfaces in
`PaperLib.Order.Interval.Subdivision`, `PaperLib.Dynamics.TopologicalEntropy.OpenCover`, and
`PaperLib.Dynamics.TopologicalEntropy.Metric`.

## Module Map

- [`Papers/arxiv_2404_10867.lean`](Papers/arxiv_2404_10867/): root re-export of all 15 submodules.
- [`Defs.lean`](Papers/arxiv_2404_10867/Defs.lean): Section 2 (`main.tex:71-140`) — critical points `IsCriticalPoint`,
  piecewise continuous interval maps `PcMap`, boundary set `PcMap.boundarySet` ($\Delta_f$),
  iterated boundary sets `PcMap.iterBoundarySet` ($\Delta_f^m$), regular points
  `PcMap.regularPoints` ($\widetilde X_f$), pseudo-invariance `IsPseudoInvariant`, and topological
  (semi-)conjugacy `IsTopSemiConj` / `IsTopConj` (Definition 2.1).
- [`Boundary.lean`](Papers/arxiv_2404_10867/Boundary.lean): Section 2 (`main.tex:86-133, 207-212`) — iterated boundaries
  `iterBoundary`, regular points `regularPointsOf` (Lemma 2.1), canonical interval subdivision
  (Remark 2.9(b)), finiteness of preimages and $\Delta_f^m$ (Remark 2.9(a)), non-emptiness and
  density of $\widetilde X_f$ (`main.tex:111`), and semiconjugacy boundary/regular-point
  preservation (Remark 2.2).
- [`Covers.lean`](Papers/arxiv_2404_10867/Covers.lean): Section 3 (`main.tex:214-380`) — collections, cover operations
  (Remark 3.1), dynamical covers `pcDynCover` ($\mathcal{C}_f^n$, Lemma 3.2), minimal subcover
  cardinality `Dynamics.subcoverMincard` ($\aleph_A$, Definition 3.1, Lemma 3.3, Remark 3.4,
  Remark 3.5), and relative open covers `IsRelOpenCover` (Lemma 3.6, Remark 3.7, Lemma 3.8,
  Remark 3.9).
- [`EntropyDef.lean`](Papers/arxiv_2404_10867/EntropyDef.lean): Sections 4 & 5 (`main.tex:381-445, 573-613, 670-737`) —
  cover entropy `coverEntropyOf` / `pcCoverEntropy` (Definition 4.1, Equation (9)), Fekete
  convergence (Lemma 4.1), cover refinement monotonicity (Lemma 4.2), topological entropy
  `entropyOf` / `pcEntropy` (Definition 4.2), independence of values on $\Delta_f$ (Remark 4.3),
  subset monotonicity (Lemma 5.1), conjugacy invariance (Lemma 5.2), finite-union formula
  (Lemma 5.4, Lemma 5.5), and Lebesgue-number cover-diameter limit (Lemma 5.6, Lemma 5.7).
- [`PiecewiseRefinement.lean`](Papers/arxiv_2404_10867/PiecewiseRefinement.lean): Sections 2 & 7 (`main.tex:207-212, 980`)
  — critical-point refinement `PcMap.critRefinement`, piecewise strict monotonicity
  `IsPiecewiseStrictMono`, and iterates `PcMap.iteratePcMap`.
- [`IterateEntropy.lean`](Papers/arxiv_2404_10867/IterateEntropy.lean): Section 5 (`main.tex:141-156, 573-668`) — power
  rule $h_{\mathrm{top}}(f^k|_A) = k \cdot h_{\mathrm{top}}(f|_A)$ (Lemma 5.3), coincidence with
  Adler–Konheim–McAndrew entropy for continuous maps (Theorem 2.3(1)), and the combined
  `pcEntropy_theorem_entropy` (Theorem 2.3).
- [`BowenFormula.lean`](Papers/arxiv_2404_10867/BowenFormula.lean): Section 6 (`main.tex:160-175, 740-976`) — modified
  dynamical balls `modBowenBall` (Lemma 6.1), Bowen compactness and finiteness (Lemma 6.2,
  Lemma 6.3), internal spanning sets (Lemma 6.4, Lemma 6.5), Bowen's separated/spanning formulas
  and compact metric independence (Theorem 6.6, repaired Theorem 2.4), and the non-compact metric
  counterexample `exists_pcMap_coverEntropy_ne_pcEntropy_of_noncompact_metric`.
- [`MonotonePieces.lean`](Papers/arxiv_2404_10867/MonotonePieces.lean): Section 2 (`main.tex:178-184`, Equation (3)) —
  monotone continuously extendable partitions `IsMonotonePartition` ($\Phi(f)$), minimal monotone
  piece count `monotonePieceCount` ($c_n$), and invariance under removable discontinuities.
- [`LapEntropy.lean`](Papers/arxiv_2404_10867/LapEntropy.lean): Sections 2 & 7 (`main.tex:179-193, 980`) —
  submultiplicativity of $c_n$ and existence of the singular/lap entropy limit `lapEntropy`
  ($\lim_{n \to \infty} \frac{1}{n} \log c_n$).
- [`NaturalCover.lean`](Papers/arxiv_2404_10867/NaturalCover.lean): Section 7.1 (`main.tex:979-1078`) — natural cover
  `PcMap.naturalCover` ($\mathcal{D}$), interval structure and frontiers (Lemma 7.1, Remark 7.2,
  Lemma 7.3, Lemma 7.4, Lemma 7.5), and lower bound (Lemma 7.6).
- [`CondEntropy.lean`](Papers/arxiv_2404_10867/CondEntropy.lean): Section 7.2 (`main.tex:1080-1158`) — conditional minimal
  cardinality `condMincard` / `pcCondMincard` and conditional entropy `condCoverEntropyOf` /
  `pcCondCoverEntropy` / `pcCondEntropy` (Lemma 7.7, Remark 7.8, Lemma 7.9).
- [`MisiurewiczSzlenk.lean`](Papers/arxiv_2404_10867/MisiurewiczSzlenk.lean): Section 7.2–7.3 (`main.tex:187-199, 1162-1200`)
  — Misiurewicz–Szlenk formula `pcEntropy_eq_lapEntropy` (Theorem 2.6),
  `IsPiecewiseStrictMono.pcEntropy_eq_lapEntropy` (Theorem 7.10), and zero entropy for piecewise
  injective maps `IsPiecewiseInjective.monotonePieceCount_iterate_le` (Corollary 7.11) and
  `IsPiecewiseInjective.pcEntropy_eq_zero` (Corollary 2.7).
- [`SurjectiveBranches.lean`](Papers/arxiv_2404_10867/SurjectiveBranches.lean): Section 7.3 (`main.tex:203-205, 1202-1252`)
  — preimage counting `IsPiecewiseStrictMono.ncard_iterBoundarySet_eq_pow_sub_one` (Lemma 7.12),
  `IsPiecewiseStrictMono.abs_subcoverMincard_sub_ncard_iterBoundarySet_le_one` (Lemma 7.13),
  `IsPiecewiseStrictMono.pcEntropy_eq_log_numPieces` (Theorem 7.14 / repaired Theorem 2.8), and
  the Theorem 2.8 counterexample (`main3Counterexample`, `main3_disproof`) and non-vacuity witness
  (`main3_repair_nonvacuity`).
- [`Examples.lean`](Papers/arxiv_2404_10867/Examples.lean): Section 8 (`main.tex:1255-1444, 1509-1522`) — two-branch
  surjective maps (`pcEntropy_eq_log_two_of_two_surj_pieces`, `tentMap`, `lorenzTwoPieceMap`),
  $\bmod\, N$ maps (`modNMap`, `pcEntropy_modNMap`, `pcEntropy_modNMap_two`), interval exchange
  transformations (`pcEntropy_eq_zero_of_bijective`, `not_isTopConj_of_bijective_of_pos_pcEntropy`,
  `ietThreeMap`), and injective piecewise contracting maps (`IsPiecewiseInjective.lapEntropy_eq_zero`,
  `IsPiecewiseInjective.tendsto_metricSep_zero_of_homeomorph`,
  `IsPiecewiseInjective.tendsto_metricSpan_zero_of_homeomorph`, `injectiveContractingMap`).
- [`ExampleAnzie.lean`](Papers/arxiv_2404_10867/ExampleAnzie.lean): Section 8 (`main.tex:1446-1511`) — 4-piece
  non-surjective map `anzieMap` with compact, genuinely pseudo-invariant (non-invariant) subset
  `anzieSub = [1/2, 1]` carrying a rescaled full tent map, proving `log_two_le_pcEntropy_anzieMap`
  and `not_isTopConj_of_bijective_anzieMap`.

## Formalization Notes

This section records discrepancies identified during formalization of A. E. Calderón and
E. Villar-Sepúlveda, *Unifying topological entropy notions for piecewise continuous maps on the
interval* (`arXiv:2404.10867v1`, `main.tex`). Every entry below is a compiled claim in
`arXiv:2404.10867v1` that is false as literally stated under all standing assumptions of the
preprint, paired with a machine-checked counterexample under standard Lean axioms and a sharp
repaired theorem.

---

### 1. Metric independence on non-compact $A \cap \widetilde X_f$ in Theorem 2.4

- **Source location**: `main.tex:165` (Theorem 2.4) and `main.tex:743` (Section 6 restatement),
  `arXiv:2404.10867v1`.
- **Literal claim**: "Moreover, for the calculation using Bowen's formula, the value of
  $h_{\mathrm{top}}(f|_A)$ does not depend on the metric that generates the induced topology on
  $A \cap \widetilde X_f$."
- **Mathematical issue**: When $\Delta_f \neq \emptyset$, the set $A \cap \widetilde X_f$ is
  generally non-compact (it omits the discontinuity set $\Delta_f$ and its preimages). On a
  non-compact metric space, Bowen's separated/spanning entropy depends on the uniform structure of
  the metric, not merely on the induced topology: two topologically equivalent metrics on
  $A \cap \widetilde X_f$ need not be uniformly equivalent.
- **Formal disproof** (`BowenFormula.lean`, standard Lean axioms):
  `Papers.arxiv_2404_10867.exists_pcMap_coverEntropy_ne_pcEntropy_of_noncompact_metric` exhibits
  the 2-piece identity `PcMap` on $[0, 1]$ with $\Delta_f = \{1/2\}$ and $A = [0, 1]$, where
  `pcEntropy f A = 0` while the topologically equivalent metric
  $d'(x, y) = |x - y| + |(x - 1/2)^{-1} - (y - 1/2)^{-1}|$ on $A \cap \widetilde X_f$ yields
  `Dynamics.coverEntropy = ⊤`.
- **Sharp repair** (`BowenFormula.lean`, matching the proof at `main.tex:975`): Bowen's formula is
  independent of any metric generating the topology of the **compact** set $A$ (since any two
  metrics generating the topology of compact $A$ are uniformly equivalent on $A$, hence on
  $A \cap \widetilde X_f$). Proved in
  `Papers.arxiv_2404_10867.pcEntropy_eq_coverEntropy_of_homeomorph`,
  `Papers.arxiv_2404_10867.tendsto_metricSep_pcEntropy_of_homeomorph`, and
  `Papers.arxiv_2404_10867.tendsto_metricSpan_pcEntropy_of_homeomorph`.

---

### 2. Omitted piecewise strict monotonicity hypothesis in Theorem 2.8

- **Source location**: `main.tex:203-205` (Theorem 2.8), `arXiv:2404.10867v1`.
- **Literal claim**: "Assume that $f : X \to X$ is a pc-map such that $\overline{f(X_i)} = X$ for
  each $i \in \{1, \ldots, N\}$, then $h_{\mathrm{top}}(f) = \log c_1$, where $c_1$ represents the
  number of strictly monotonic pieces of $f$."
- **Mathematical issue**: Without assuming that $f$ is strictly monotone on each continuity piece
  $X_i$ (i.e. $N = c_1$, a standing hypothesis introduced later at the beginning of Section 7,
  `main.tex:979`, before the reformulation Theorem 7.14 at `main.tex:1239-1241`), a single
  continuity piece $X_i$ can fold multiple times across non-full sub-ranges while still having
  overall image $\overline{f(X_i)} = X$. In that case $c_1 > N$ and $h_{\mathrm{top}}(f)$ can be
  strictly smaller than $\log c_1$.
- **Formal disproof** (`SurjectiveBranches.lean`, standard Lean axioms):
  `Papers.arxiv_2404_10867.main3_disproof` constructs the continuous 1-piece `PcMap`
  `Papers.arxiv_2404_10867.main3Counterexample` on $[0, 1]$ (piecewise linear with vertices
  $(0, 0), (1/3, 1/4), (2/3, 1/8), (1, 1)$), satisfying $\overline{f(X_1)} = [0, 1]$ and $c_1 = 3$,
  and proves that its iterated lap counts satisfy $c_n \le 2n + 1$, whence
  $h_{\mathrm{top}}(f) = 0 < \log 3 = \log c_1$.
- **Sharp repair** (`SurjectiveBranches.lean`): assuming `IsPiecewiseStrictMono f` (matching
  Section 7's standing assumption and Theorem 7.14 at `main.tex:1239-1241`),
  `Papers.arxiv_2404_10867.IsPiecewiseStrictMono.pcEntropy_eq_log_numPieces` establishes
  $h_{\mathrm{top}}(f) = \log N$ (with $N = c_1$ for maps without removable discontinuities), and
  `Papers.arxiv_2404_10867.main3_repair_nonvacuity` verifies non-vacuity on the 2-piece doubling
  map (`pcEntropy = log 2`).
