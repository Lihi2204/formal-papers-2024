# Improved Upper Bounds on Key Invariants of Erdős–Rényi Numerical Semigroups

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tristram Bogart** and **Santiago Morales**, *Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups* (`arXiv:2411.13767`, 2025-07-21 revision).

## Formalization Notes

Source: Tristram Bogart and Santiago Morales, *Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups*, `arXiv:2411.13767` (2025-07-21 revision; `paper.tex`).

### 1. Section 2, Theorem 2.1 (`thm:sumsets`, lines 214–218 & proof lines 259–274)

- **Source statement and proof**: Theorem 2.1 (`lines 214–218`) states that for any prime $q$ and a uniformly random subset $\mathcal{A} \subseteq \mathbb{Z}_q$ of size $2 \lceil b \log_2 q \rceil$,
  $$\mathrm{Pr}\big[(b \log_2 q)\mathcal{A} \neq \mathbb{Z}_q\big] \le \frac{2b \log_2 q + 3}{q^{b - 2}},$$
  and Remark 1 (`line 224`) notes that combinatorial binomial bounds are used so that the inequality holds "for *all* $q$" (writing $\lceil b \log_2 q \rceil \mathcal{A}$ on `line 225`). Inside the proof (`line 241`), the authors assume $k \le s \le q$. Later in the proof (`lines 260–273`), the correlation bound omits the factor $\binom{k}{j}$ for the choice of $K \cap L \subseteq K$, writes $\frac{\Delta_j}{\mathrm{E}[X_z]^2} \le \frac{\binom{k}{k/2}}{q \binom{2k}{k}}$ on `line 271` with $q$ in the denominator rather than the numerator, and sets $k = 2 \lceil b \log_2 q \rceil$ (which would make $s = 2k = 4 \lceil b \log_2 q \rceil$) on `line 273`.
- **Note**:
  1. When $2 \lceil b \log_2 q \rceil > q$ (for example at the odd prime $q = 7$ with $b = 2$, where $2 \lceil 2 \log_2 7 \rceil = 12 > 7$, or for $b = 6$ on primes $q \le 79$), $\mathbb{Z}_q$ has no subsets of size $2 \lceil b \log_2 q \rceil$, so the uniform distribution on subsets of size $2 \lceil b \log_2 q \rceil$ has empty support (`counterexample_powersetCard_empty_q7` and `counterexample_powersetCard_empty_q2` in `Papers/arxiv-2411.13767/Sumsets.lean`).
  2. On $\mathbb{Z}_5$ (`q = 5`) with even $k = 2$, $s = 2k = 4 \le 5$, $z = 0$, and $j = 0$, the exact disjoint-pair ratio $\Delta_0 / \mathrm{E}[X_0]^2$ equals $5/18$, which exceeds $\binom{2}{1} / (5 \binom{4}{2}) = 1/15$, showing that the inverted-$q$ intermediate inequality on `line 271` does not hold (`counterexample_delta_ratio_zmod5` in `Papers/arxiv-2411.13767/Sumsets.lean`).
- **Resolution in Lean**: `measureReal_sumset_ne_univ_le` and `measureReal_distinctSubsetSums_ceil_ne_univ_le` (`Papers/arxiv-2411.13767/Sumsets.lean`) make the subset-size condition $2 \lceil b \log_2 q \rceil \le q$ (along with $0 \le b$ and ceiling order $\lceil b \log_2 q \rceil$) explicit and establish the stated upper bound $\frac{2b \log_2 q + 3}{q^{b - 2}}$ cleanly for all primes $q$ via Plancherel's identity on characters of $\mathbb{Z}_q$ and Maclaurin's symmetric-mean inequality, without requiring $k$ to be even or doubling $s$ to $4 \lceil b \log_2 q \rceil$.

### 2. Section 4, Lemma 4.1 (`lem:unlikelycase`, lines 420–423 & proof line 425)

- **Source statement**: Lemma 4.1 (`lines 420–423`) prints an equality
  $$\mathrm{E}[\mathrm{F}(\mathcal{S}) \mid \mathrm{F}(\mathcal{S}) \ge u] = \frac{8}{p^4} + \frac{4u}{p^2} + u^2.$$
  Its proof (`lines 427–434`) derives a chain of upper-bound inequalities `≤`, and the proof of Theorem 1.6 (`line 470`) invokes Lemma 4.1 solely as an upper bound `≤`. In addition, `line 425` remarks that the event $\{\mathrm{F}(\mathcal{S}) \ge u\}$ depends only on generators $\le u$, which need not hold when $\lceil u \rceil \in \mathcal{S}$ (for instance, at $u = 10$ with $\mathcal{A} \cap \{1, \dots, 10\} = \{2\}$, membership of $11 \in \mathcal{A}$ flips $\mathrm{F}(\langle \mathcal{A} \rangle)$ between $9 < 10$ and $\ge 11$).
- **Note**: For every $p \in (0, 1)$ and every $u \ge 0$, the conditional expectation $\mathrm{E}[\mathrm{F}(\mathcal{S}) \mid \mathrm{F}(\mathcal{S}) \ge u]$ under $\mathcal{S} \sim \mathcal{S}(p)$ is strictly smaller than $\frac{8}{p^4} + \frac{4u}{p^2} + u^2$. Concrete counterexamples to literal equality at $p = 1/2 \in (0, 1)$ for $u = 0$ and $u = 1$ are proved in `counterexample_lem_unlikelycase_eq` and `counterexample_lem_unlikelycase_pos_u` (`Papers/arxiv-2411.13767/TailBound.lean`).
- **Resolution in Lean**: `integral_cond_frobeniusNat_ge_le` and `integral_cond_frobeniusNat_ge_lt` (`Papers/arxiv-2411.13767/TailBound.lean`) prove both the upper bound `≤` (and strict inequality `<`) for all $p \in (0, 1)$ and $u \ge 0$ by partitioning $\{\mathrm{F}(\mathcal{S}) \ge u\}$ at $m = \lceil u \rceil$ into $m \notin \mathcal{S}$ (measurable with respect to $\mathcal{A} \cap \{1, \dots, m\}$) and $m \in \mathcal{S}$ (measurable with respect to $\mathcal{A} \cap \{1, \dots, 2m - 1\}$).

## Source & Attribution

- **Title**: *Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups*
- **Author(s)**: Tristram Bogart, Santiago Morales
- **Copyright**: Copyright © 2025 Tristram Bogart, Santiago Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13767 (`arXiv:2411.13767v3`, 2025-07-21 revision); arXiv math.AC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in Sections 1–5 of `arXiv:2411.13767` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems:

- **Canonical carriers**: Numerical semigroups are modeled on `AddSubmonoid ℕ` via `AddSubmonoid.IsNumericalSemigroup`, `AddSubmonoid.aperySet`, `AddSubmonoid.numericalGenus`, `AddSubmonoid.embeddingDimension`, and `frobeniusNat` (`sSup S.numericalGaps`). Random generator sets and semigroups are modeled as genuine `MeasureTheory.Measure` probability distributions via `ProbabilityTheory.setBernoulli`, `ProbabilityTheory.uniformOn`, and Markov kernel couplings (`Measure.compProd`), equipped with the cylinder $\sigma$-algebra pulled back from `Set ℕ`.
- **Background theorems proved from first principles**: Both background results of De Loera, O'Neill, and Wilburne cited in Section 1 — the three-regime threshold theorem at $p(M) = 1/M$ (Theorem 1.3) and all six rational upper and lower bounds for constant $p \in (0, 1)$ (Theorem 1.4), together with the $M \to \infty$ expectation limit identities connecting $\mathcal{S}(M, p)$ and $\mathcal{S}(p)$ — are proved directly under standard Lean axioms.
- **Open conjecture & empirical plots**: Conjecture 5.1 is recorded as a `Prop` definition (`BogartMoralesConjecture`) and is never assumed by any theorem of Sections 1–4; its logical relationship to the proved bounds is established unconditionally (`bogart_morales_main_of_conjecture`, `bogartMoralesFrobeniusConjecture_iff_embeddingConjecture`). Section 5's empirical simulation plots (Figures 1–4) illustrate numerical experiments and introduce no additional formal theorems beyond the proved Section 5 sandwich inequalities (`exists_pos_frobeniusNat_sandwich`, `exists_pos_embeddingDimension_sandwich`).
- **Source discrepancies**: Two statement/proof discrepancies in the preprint (the subset-size condition $2 \lceil b \log_2 q \rceil \le q$ and intermediate second-moment step in Theorem 2.1, and `≤` in place of `=` in Lemma 4.1) are documented with compiling counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2411_13767` and are exported through `Papers/arxiv-2411.13767.lean`:

| Paper section & items | Lean module | Principal declarations |
|:--- |:--- |:--- |
| **Section 1**: Definitions 1.1, 1.2, 1.5; Sections 3–4 deterministic invariants; Section 5 Conjecture 5.1 | `Papers/arxiv-2411.13767/Defs.lean` | `frobeniusNat`, `frobeniusNat_eq_sSup_aperySet_sub`, `frobeniusNat_closure_two_mul_consecutive`, `boxModelMeasure`, `erSemigroupMeasure`, `unconstrainedErSemigroupMeasure`, `aperyScale`, `eventD1`, `eventD2`, `eventD3`, `eventAperyBounded`, `BogartMoralesConjecture` |
| **Section 1**: Infinite-cutoff expectation limits ($M \to \infty$, lines 184–186) & moment integrability | `Papers/arxiv-2411.13767/DeLoeraBounds.lean` | `integrable_frobeniusNat_unconstrained`, `integrable_numericalGenus_unconstrained`, `integrable_embeddingDimension_unconstrained`, `tendsto_integral_frobeniusNat_erSemigroup`, `tendsto_integral_numericalGenus_erSemigroup`, `tendsto_integral_embeddingDimension_erSemigroup` |
| **Section 1**: Theorem 1.4 (`thm:ermodel:constantp`, lines 163–170) | `Papers/arxiv-2411.13767/DeLoeraConstantProb.lean` | `integral_numericalGenus_unconstrained_eq_mul_embeddingDimension`, `integral_embeddingDimension_unconstrained_bounds`, `integral_numericalGenus_unconstrained_bounds`, `integral_frobeniusNat_unconstrained_bounds`, `deLoera_constant_prob_unconstrained_bounds`, `deLoera_constant_prob_bounds` |
| **Section 1**: Theorem 1.3 (lines 148–158, threshold regimes for $\mathcal{S}(M, p(M))$) | `Papers/arxiv-2411.13767/DeLoeraThresholds.lean` | `deLoera_threshold_subcritical`, `deLoera_threshold_supercritical`, `deLoera_threshold_pos_limit`, `deLoera_threshold_pos_ciInf`, `deLoera_threshold_theorem` |
| **Section 2**: Theorem 2.1 (`thm:sumsets`, lines 214–228) & Remark 2(2) | `Papers/arxiv-2411.13767/Sumsets.lean` | `distinctSubsetSums`, `uniformSubsetsMeasure`, `integral_targetSumSubsetCount`, `measureReal_nsmul_sumset_ne_univ_le`, `measureReal_distinctSubsetSums_ne_univ_le`, `measureReal_sumset_ne_univ_le`, `measureReal_distinctSubsetSums_ceil_ne_univ_le` |
| **Section 3**: Proposition 3.1 (`prop:notD1`), Lemma 3.2 (`lem:expectedG`), Proposition 3.3 (`prop:notD2`) | `Papers/arxiv-2411.13767/AperyProcess.lean` | `tendsto_card_primeWindow_div`, `measureReal_compl_eventD1_isLittleO`, `integral_cond_selectedBelowCount_eq`, `integral_cond_eventD1_selectedBelowCount_eq`, `measureReal_cond_compl_eventD2_isBigO`, `measureReal_cond_compl_eventD2_isLittleO_rpow`, `eventD3Floor` |
| **Section 3**: Proposition 3.4 (`prop:notD3`) & Corollary 3.5 (`cor:notD3`) | `Papers/arxiv-2411.13767/AperyFailureBound.lean` | `measureReal_cond_compl_eventD3Floor_isLittleO`, `measureReal_cond_compl_eventD3_isLittleO`, `measureReal_compl_eventD3Floor_isLittleO`, `measureReal_compl_eventD3_isLittleO`, `measureReal_compl_eventAperyBounded_isLittleO`, `unconstrainedErSemigroupMeasure_real_frobeniusNat_gt_isLittleO` |
| **Section 4**: Equation (5) & Lemma 4.1 (`lem:unlikelycase`, lines 420–435) | `Papers/arxiv-2411.13767/TailBound.lean` | `measureReal_frobeniusNat_ge_pos`, `setIntegral_frobeniusNat_ge_le`, `integral_cond_frobeniusNat_ge_le`, `integral_cond_frobeniusNat_ge_lt` |
| **Sections 1, 4, 5**: Theorem 1.6 (`thm:main`, lines 188–194, 465–481), Section 5 sandwich bounds (lines 486–490), & benchmarks | `Papers/arxiv-2411.13767/MainTheorem.lean` | `integral_embeddingDimension_unconstrained_isBigO`, `integral_numericalGenus_le_integral_frobeniusNat_unconstrained`, `integral_frobeniusNat_unconstrained_isBigO`, `bogart_morales_main_theorem`, `exists_pos_frobeniusNat_sandwich`, `exists_pos_embeddingDimension_sandwich`, `eventually_aperyEvents_pos_and_expectations_pos` |
