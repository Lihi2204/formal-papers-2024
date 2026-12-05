# On the Structure of the Schur Squares of Twisted Generalized Reed-Solomon Codes and Application to Cryptanalysis (`arXiv:2412.15160v2`)

Lean 4 formalization of all definitions, constructions, lemmas, propositions, theorems,
corollaries, and proofs in `arXiv:2412.15160v2`, strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with sharp repairs and concrete counterexamples for
local statement discrepancies logged in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the structure of the Schur squares of Twisted Generalized Reed-Solomon codes and application to cryptanalysis*
- **Author(s)**: Alain Couvreur, Rakhi Pratihar, Nihan Tanısalı, Ilaria Zappatore
- **Copyright**: Copyright © 2024 Alain Couvreur, Rakhi Pratihar, Nihan Tanısalı, Ilaria Zappatore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15160 (`arXiv:2412.15160v2`); arXiv cs.IT / math.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness & Local Repairs**: All formal mathematical definitions, intermediate lemmas,
  propositions, theorems, corollaries, and proof arguments in `One_file.tex` (Sections 2–6,
  including Figures 0–5 inclusion/partition diagrams and Table 1 parameter comparison) are
  formalized in full. Local statement discrepancies in the preprint (tight-length random
  Schur-square failure at fixed $q$, missing boundary hypotheses, an arithmetic coefficient in the
  general distinguisher range, a shortened Section 5.1 diagram codimension collapse,
  `small gcd probability lemma` boundary equality, and Step 2 domain/hook restrictions) are
  resolved via sharp repaired theorems alongside explicit finite-field and asymptotic
  counterexamples in [Errata.lean](Papers/arxiv_2412_15160/Errata.lean) and [Formalization Notes](#formalization-notes).
  For Theorem 4 and Remark `recoveringE` (`One_file.tex:L1137-1143`,
  `L1830-1832`), `thm_main_star` and `rem_recoveringE_union_bound` formalize the $(k - 3)$-round
  union bound ($1$ initial accepted triple plus $k - 4$ independent accepted append draws from
  $\mathcal{E}^3 \sqcup \Gamma_0$) underlying Corollary `algorithm.polynomial prop`; fixing a
  single initial pair $(b_1, b_2)$ across append rounds breaks uniform marginals (for example,
  at $(b_1, b_2) = (1, x)$ every $f_3 \in \mathcal{R}$ passes $\dim(\langle 1, x, f_3\rangle
  \mathcal{R}) \le 2k + 2$). Section 5.3 asymptotic complexity ($O(q^3 n^4)$ field operations) and
  Section 5.5 implementation timings are discussed in prose rather than a machine-cost model.

## Module Map

### Paper Modules (`Papers.arxiv_2412_15160`)

- [../arxiv-2412.15160.lean](Papers/arxiv_2412_15160/) — Top-level umbrella module exporting the
  full paper formalization.
- [QuasiGRS.lean](Papers/arxiv_2412_15160/QuasiGRS.lean) — Section 3: $\ell$-quasi-GRS codes (`IsQuasiGRS`,
  `IsPolyQuasiGRS`), TGRS inclusion (`isQuasiGRS_tgrsCode_of_injective`), closure under Euclidean
  duality (`isQuasiGRS_euclideanDual`), super-GRS shortening lemma (`lem_short_superGRS`),
  shortening theorem (`prop_shorten_qGRS`), and `[6, 3, 4]_{13}` / `[4, 2]_5` witnesses.
- [PolynomialSubspaces.lean](Papers/arxiv_2412_15160/PolynomialSubspaces.lean) — Sections 5.2.1 & 6: triple
  multiplication bound (`prop_algorithm1_tgrs`, `prop_algorithm1_shorten_tgrs`), shortened
  polynomial subspaces (`shortenedPolySubspace`), high-degree projections (`highDegreeProj`,
  `highDegreeMulSubspace`), and `f_1, f_2, f_3` dimension lower bounds (`finrank_triple_mul_E_ge`).
- [PolynomialCounting.lean](Papers/arxiv_2412_15160/PolynomialCounting.lean) — Section 6: gcd-condition partition,
  counting & small-gcd lemmas (`lem_counting`, `lem_small_gcd_prob`, `remark_reduction`),
  unconditional main gcd-density bound for `k, t ≥ 17` (`lem_main_gcd_density`), subspace density
  transfer (`lem_subspace_density_transfer`), acceptance probabilities (`thm_main_triple_prob`,
  `cor_append_poly_prob`), `(k - 3)`-round union bound (`rem_recoveringE_union_bound`), combined
  Theorem 4 (`thm_main_star`), and `ZMod 2` / `ZMod 5` witnesses.
- [Distinguisher.lean](Papers/arxiv_2412_15160/Distinguisher.lean) (re-exporting
  [DistinguisherPoly.lean](Papers/arxiv_2412_15160/DistinguisherPoly.lean),
  [DistinguisherSchur.lean](Papers/arxiv_2412_15160/DistinguisherSchur.lean),
  [DistinguisherBounds.lean](Papers/arxiv_2412_15160/DistinguisherBounds.lean), and
  [DistinguisherWitnesses.lean](Papers/arxiv_2412_15160/DistinguisherWitnesses.lean)) — Sections 2.1.1 & 4: Schur-square
  dimension bounds (`prop_randomsquare`, `prop_randomsquaredim_repaired`), maximal polynomial
  degree (`polyMaxDeg`), general $\ell$-qGRS and TGRS square bounds (`prop_dim_sq_qGRS`,
  `thm_dimCI2_repaired`, `cor_sq_TGRS_repaired`), repaired general distinguisher range
  (`thm_distinguisher_range_repaired`), single-twist $3k - 1$ / $2k + t$ bounds and $n - k \ge 10$
  distinguisher (`lem_one_twist_sq_bound`, `thm_one_twist_distinguisher_range`), and `ZMod 13` /
  `ZMod 17` / `ZMod 19` witnesses.
- [Cryptanalysis.lean](Papers/arxiv_2412_15160/Cryptanalysis.lean) — Sections 2.2–2.4, 3, 5.1 & 5.2.1: GRS Schur-product
  and shortening bridges, polynomial/shortening evaluation isomorphisms
  (`shorten_eval_eq_map_shortenedPolySubspace`), Lemma 3 for general codimension-1 polynomial
  subspaces (`lem_codim1_shortened`), Section 5.1 codimension diagrams
  (`sec51_unshortened_diagram`, `sec51_shortened_diagram`), and faithful Step 1 code-level
  probability transfer (`step1_case1_code_transfer`, `step1_case2_shorten_transfer`).
- [KeyRecovery.lean](Papers/arxiv_2412_15160/KeyRecovery.lean) (re-exporting
  [KeyRecoverySteps.lean](Papers/arxiv_2412_15160/KeyRecoverySteps.lean) and
  [KeyRecoveryRegime.lean](Papers/arxiv_2412_15160/KeyRecoveryRegime.lean)) — Sections 5.2.1–5.5: Step 1 reconstruction
  from `k - 1` shortenings (`step1_case2_reconstruct_from_shortenings`), Step 2 characterization
  and Sidelnikov–Shestakov recovery including `h = 0, k - 1` (`step2_square_monomial_subcode_eq`,
  `step2_recover_eval_multiplier`, `step2_hook_pred_recover`, `step2_hook_zero_recover`), Step 3
  hook/twist/coefficient recovery and unit-multiplier scaling invariance (`step3_recover_hook`,
  `step3_recover_twist_and_coeff`, `tgrsCode_smul_multiplier`), Table 1 `[LR] ⊆ [CPTZ]` for
  `n ≥ 78` (`lr_in_cptz_range`), small-`t` dual codimension-`≤ 1` GRS subcode structure
  (`small_t_schurSquare_codim_le_one`), and a `[51, 17]_{53}` end-to-end key-recovery witness.
- [Errata.lean](Papers/arxiv_2412_15160/Errata.lean) (re-exporting
  [ErrataRandomSquare.lean](Papers/arxiv_2412_15160/ErrataRandomSquare.lean) and
  [ErrataDistinguisher.lean](Papers/arxiv_2412_15160/ErrataDistinguisher.lean)) — Explicit counterexamples and disproof
  theorems under standing paper hypotheses for every statement discrepancy recorded in
  [Formalization Notes](#formalization-notes).

### Reusable Foundation Modules (`PaperLib/`)

- [../../PaperLib/InformationTheory/Coding/TwistedReedSolomonExt.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/TwistedReedSolomonExt.lean) —
  Monomial-omitted subspaces (`monomialOmit`), TGRS polynomial subspaces (`tgrsPolySubspace`),
  `tgrsCode`, `trsCode`, and `[6, 3, 4]_{13}` non-GRS MDS witnesses.
- [../../PaperLib/InformationTheory/Coding/RandomSchurBounds.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/RandomSchurBounds.lean) —
  Asymptotic full Schur-square dimension probability bound for random systematic codes
  (`tendsto_prob_finrank_schurSquare_systematicCode`).
- [../../PaperLib/InformationTheory/Coding/SidelnikovShestakov.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/SidelnikovShestakov.lean) —
  Möbius equivalence (`IsMobiusEquivalent`) and the Sidelnikov–Shestakov rigidity theorem for
  GRS codes (`mobius_of_eq_grsCode`, `eq_grsCode_iff_mobius`).
- [../../PaperLib/FieldTheory/Finite/PolynomialCoprimality.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/Finite/PolynomialCoprimality.lean) —
  Exact polynomial coprimality probability and gcd-degree pair counts over finite fields.

## Formalization Notes

This section records local mathematical statement discrepancies identified while formalizing
Alain Couvreur, Rakhi Pratihar, Nihan Tanısalı, and Ilaria Zappatore, *On the structure of the
Schur squares of Twisted Generalized Reed-Solomon codes and application to cryptanalysis*
(`arXiv:2412.15160v2`, source file `One_file.tex`). Each item
below is accompanied by a verified counterexample under standard Lean axioms in
[Errata.lean](Papers/arxiv_2412_15160/Errata.lean) and a repaired formalization in the paper and coding-theory modules.

1. **Random Schur-square dimension at tight length (`prop:randomsquaredim`,
   `One_file.tex:L367-372`)**
   - *Discrepancy*: Proposition 2 (`One_file.tex:L367-372`) states that for $k, n \ge 0$ with
     $\binom{k+1}{2} < n$ and a random $[n, k]$ code $\mathcal{A}$,
     $\mathrm{Prob}[\dim \mathcal{A}^2 < \binom{k+1}{2}] = o(1)$. Over a fixed finite field
     $\mathbb{F}_q$, the bare inequality $\binom{k+1}{2} < n$ without either a dimension slack or
     a diverging gap $n - \binom{k+1}{2} \to \infty$ does not force the failure probability to
     vanish as $k \to \infty$: at the tight length schedule $n(k) = \binom{k+1}{2} + 1$ (which
     satisfies $\binom{k+1}{2} < n(k)$ for every $k$), a uniformly random systematic parity block
     $\boldsymbol{R} \in \mathbb{F}_q^{k \times (n(k) - k)}$ satisfies
     $\dim(\mathcal{A}^2) < \binom{k+1}{2}$ with probability at least $((q - 1)/q^2)^2 > 0$ for
     every $k \ge 2$, so the failure probability does not tend to $0$.
   - *Counterexample*: `Papers.arxiv_2412_15160.erratum_randomsquaredim_v2_tight_length`.
   - *Repair*: Formalized with the CCMZ-style slack threshold $\binom{k+1}{2}(1 - \alpha
     k^{-\varepsilon})$ ($\alpha > 0$, $\varepsilon < 1$) under $\forall^\infty k,\,
     \binom{k+1}{2} \le n(k)$ in `Papers.arxiv_2412_15160.prop_randomsquaredim_repaired` (backed
     by `CodingTheory.tendsto_prob_finrank_schurSquare_systematicCode`).

2. **Monomial-omitted polynomial subspace index set (`eq:monCod1Space`, `One_file.tex:L315-318`,
   and proof of `prop:TGRS=qGRS`, `One_file.tex:L633-639`)**
   - *Discrepancy*: Equation `eq:monCod1Space` defines
     $\mathrm{Mon}_{<k, \hat{\boldsymbol{h}}}$ as the span of $\{x^i : i \in [n] \setminus
     \{h_1, \dots, h_\ell\}\}$ where $[n] = \{1, \dots, n\}$, omitting $x^0 = 1$ and including
     higher degrees $x^k, \dots, x^n$.
   - *Counterexample*: `Papers.arxiv_2412_15160.erratum_monCod1Space_index_set`.
   - *Repair*: Uses the intended index set $\{0, \dots, k - 1\} \setminus \{h_1, \dots, h_\ell\}$
     in `Polynomial.monomialOmit` and proves `isPolyQuasiGRS_tgrsPolySubspace_of_injective` and
     `isQuasiGRS_tgrsCode_of_injective`.

3. **Missing shortening-size hypothesis $|I| \le k - \ell$ in `thm:dimCI2`
   (`One_file.tex:L845-855`)**
   - *Discrepancy*: Theorem `thm:dimCI2` assumes only $|I| < k$ and $\dim \mathcal{C}_I = k - |I|$
     without $|I| \le k - \ell$ (required by `prop:shorten_qGRS` so that $\ell' \le \ell \le
     k - |I|$ remains valid). When $k - |I| < \ell$, the first upper bound $(\ell + 2)(k - |I|) -
     1 - \ell(\ell - 1)/2$ can be negative: for a $[9, 5]_{11}$ $4$-qGRS code with $|I| = 4$ and
     $\dim \mathcal{C}_I = 1$, the bound evaluates to $-1 < 1 = \dim(\mathcal{C}_I^2)$.
   - *Counterexample*: `Papers.arxiv_2412_15160.erratum_thm_dimCI2_missing_bound`.
   - *Repair*: Adds the standing hypothesis `I.card ≤ k - ℓ` in
     `Papers.arxiv_2412_15160.thm_dimCI2_repaired`.

4. **Missing $|I| \le k - \ell$ hypothesis in `cor:sq_TGRS` (`One_file.tex:L877-887`)**
   - *Discrepancy*: Corollary `cor:sq_TGRS` inherits $\dim \mathcal{C}_I = k - |I|$ from the
     Section 4 standing assumption (`One_file.tex:L782-786`) and $\ell \le k$ from `def:TGRS`
     (`One_file.tex:L443-444`), yet assumes only $|I| < k$ and omits $|I| \le k - \ell$ (inherited
     from `thm:dimCI2`). On the $[9, 5]_{11}$ $4$-TGRS code with $I = \{0, 1, 2, 3\}$
     ($|I| = 4 > k - \ell = 1$), $\dim \mathcal{C}_I = 5 - |I| = 1$ holds yet the first bound
     evaluates to $-1 < 1 = \dim(\mathcal{C}_I^2)$.
   - *Counterexample*: `Papers.arxiv_2412_15160.erratum_cor_sq_TGRS_missing_bound`.
   - *Repair*: Adds `I.card ≤ k - Fintype.card κ` alongside the standing hypotheses in
     `Papers.arxiv_2412_15160.cor_sq_TGRS_repaired`.

5. **Distinguisher range inequalities (`One_file.tex:L931-936` and `One_file.tex:L992-997`)**
   - *Discrepancy (general $\ell$, `One_file.tex:L931-936`)*: The theorem omits the lower bound
     $2(\ell + 2) \le k$ (used at `eq:simple_a`, `One_file.tex:L923-925`) and understates the linear
     term in $n - k \ge \frac{3}{2}\ell^2 + \frac{5}{2}\ell + 4$ (comparing $(\ell + 2)(2\ell + 4) -
     \frac{\ell(\ell - 1)}{2}$ against $n - k + 2(\ell + 2)$ requires $\frac{13}{2}\ell$ instead
     of $\frac{5}{2}\ell$, i.e., $n - k \ge \frac{3}{2}\ell^2 + \frac{13}{2}\ell + 4$). For $\ell =
     1$, the stated arithmetic bound holds at $(k, n) = (4, 12)$ and even at $(k, n) = (6, 14)$
     (where $2(\ell + 2) \le k$ holds), yet no $a < k$ makes the first upper bound smaller than
     $\min\{n - a, \binom{k - a + 1}{2}\}$; a concrete $[10, 2]_{11}$ $1$-TGRS code with $n - k = 8$
     likewise fails to be distinguishable at any $|I| < k$.
   - *Discrepancy ($\ell = 1$, `One_file.tex:L992-997`)*: The range $n - k \ge 10$ requires
     $5 \le k$ (implicit in $|I| \le k - 5$ at `One_file.tex:L993`); for instance, a $[12, 2]_{13}$
     $1$-TGRS code has $n - k = 10$ yet is indistinguishable for all $|I| < 2$.
   - *Counterexamples*: `Papers.arxiv_2412_15160.erratum_distinguisher_range_arith`,
     `Papers.arxiv_2412_15160.erratum_distinguisher_range_arith_ge`,
     `Papers.arxiv_2412_15160.erratum_distinguisher_range_code`,
     `Papers.arxiv_2412_15160.erratum_one_twist_range_small_k`.
   - *Repairs*: `Papers.arxiv_2412_15160.thm_distinguisher_range_repaired` (requiring
     `2 * (ℓ + 2) ≤ k` and `3 * ℓ ^ 2 + 13 * ℓ + 8 ≤ 2 * (Fintype.card ι - k)`) and
     `Papers.arxiv_2412_15160.thm_one_twist_distinguisher_range` (requiring `5 ≤ k` and
     `10 ≤ Fintype.card ι - k`).

6. **Step 2 outer hooks and domain restrictions (`One_file.tex:L1024, L1214-1225, L1306, L1347`)**
   - *Discrepancy*:
     - *Outer boundary hooks $h = 0$ and $h = k - 1$ (`L1217-1225, L1306, L1347`)*: Section 5.2.2
       states that $\mathcal{M}^2 = \mathbb{F}_q[x]_{<2k - 1}$ whenever $h \ne 1, k - 2$. At $h = 0$
       and $h = k - 1$, however, $\mathcal{M}^2$ has dimension $2k - 3$ (omitting $\{1, x\}$ when
       $h = 0$, or $\{x^{2k-3}, x^{2k-2}\}$ when $h = k - 1$), so equality with $\mathrm{GRS}_{2k-1}$
       holds if and only if $2 \le h \le k - 3$.
     - *Boundary length $n = 2k$ (`L1024, L1215-1221`)*: Section 5.1 states $k \le n / 2$, which
       allows $n = 2k$ where $2k - 1 = n - 1$ violates Sidelnikov–Shestakov's strict $2k + 1 \le n$
       threshold and fails Möbius rigidity (e.g. on $[10, 5]_{11}$).
     - *Small dimension $k = 2$ (`L1217-1225`)*: When $k = 2$ (even with $2k + 1 \le n$, e.g.
       $[5, 2]_7$), the dimension $2k - 3 = 1$ square at $h \in \{0, 1\}$ has GRS dimension $1 < 2$
       and loses Möbius rigidity.
     - *Zero evaluation point at $h = 0$ (`L1217-1225`)*: When $h = 0$ and $0 \in \operatorname{range}(\alpha)$,
       every codeword in $\mathrm{ev}(\mathcal{M})^2$ vanishes identically at that coordinate, so
       $\mathrm{ev}(\mathcal{M})^2$ cannot equal any GRS code on all $n$ coordinates.
   - *Counterexamples*: `Papers.arxiv_2412_15160.erratum_step2_hook_zero_and_pred`,
     `Papers.arxiv_2412_15160.erratum_step2_boundary_n_eq_two_k`,
     `Papers.arxiv_2412_15160.erratum_step2_small_k_two`,
     `Papers.arxiv_2412_15160.erratum_step2_hook_zero_alpha_zero`.
   - *Repairs*: `Papers.arxiv_2412_15160.step2_square_monomial_subcode_eq` ($2 \le h \le k - 3$),
     `Papers.arxiv_2412_15160.step2_recover_eval_multiplier` ($2k + 1 \le n$),
     `Papers.arxiv_2412_15160.step2_hook_pred_recover` ($3 \le k$ and $2k - 1 \le n$), and
     `Papers.arxiv_2412_15160.step2_hook_zero_recover` ($3 \le k$, $2k - 1 \le n$, and
     `∀ i, α i ≠ 0`).

7. **Boundary degree cases in polynomial coprimality counting (`gcd theorem`, `Counting lemma`,
   and `small gcd probability lemma`, `One_file.tex:L1658-1683`)**
   - *Discrepancy*: Theorem `gcd theorem` (`One_file.tex:L1658-1660`) excludes $s = u = 0$ but
     also requires $s, u \ge 1$: when one polynomial has degree $0$ (a nonzero constant), it is
     coprime to every polynomial with probability $1 \ne 1 - 1/q$. Consequently, item 3 of
     `Counting lemma` (`One_file.tex:L1668`) holds only for $i < \min\{s, u\}$; at
     $i = \min\{s, u\}$ (with $\max\{s, u\} \ge 1$), $|\mathcal{B}(s, u, \min\{s, u\})| =
     (q - 1)^2 q^{\max\{s, u\}}$ rather than $(q - 1)^3 q^{\max\{s, u\} - 1}$. Likewise,
     `small gcd probability lemma` (`One_file.tex:L1679-1683`) claims
     $|\mathcal{B}_j(s, u)| / |\mathcal{A}(s, u)| = 1 - q^{-(j+1)}$ for *"any positive integers
     $s, u$ and $j \le s, u < k$"*, which fails at $j = \min\{s, u\}$ where $\mathcal{B}_j(s, u) =
     \mathcal{A}(s, u)$ and the ratio is $1$ (e.g., $1 \ne 3/4$ for $\mathbb{F}_2$, $s = 1$, $u = 2$,
     $j = 1$).
   - *Counterexamples*: `Papers.arxiv_2412_15160.erratum_gcd_theorem_zero_deg`,
     `Papers.arxiv_2412_15160.erratum_counting_lemma_boundary`,
     `Papers.arxiv_2412_15160.erratum_small_gcd_prob_boundary`.
   - *Repairs*: `Polynomial.prob_isCoprime_polysOfExactDegree` (`1 ≤ s`, `1 ≤ u`),
     `Polynomial.prob_isCoprime_polysOfExactDegree_zero_left` (`1` when `s = 0`),
     `Polynomial.card_gcdDegreeEqPairs_of_lt` (`i < min s u`),
     `Polynomial.card_gcdDegreeEqPairs_min` (`i = min s u`), and
     `Papers.arxiv_2412_15160.lem_small_gcd_prob` (`1 - q^{-(j+1)}` for `j < min s u` and `1`
     for `min s u ≤ j`). Section 6's `lem_main_gcd_density` and `lem_subspace_density_transfer` are
     unaffected because `lem_main_gcd_density` evaluates degree cutoffs strictly satisfying
     `j < min s u` for `k, t ≥ 17`.

8. **Section 5.1 shortened codimension diagram (`One_file.tex:L1050-1069`, compiled figure
   `One_file-figure1.pdf` included at `One_file.tex:L1061`)**
   - *Discrepancy*: The right-hand inclusion diagram in Section 5.1 (`One_file-figure1.pdf`,
     included at `One_file.tex:L1061`) labels the right-hand inclusion
     $\mathcal{M}_{p_I(x)} \subseteq \mathcal{P}_{p_I(x)}$ unconditionally with `codim = 1`. Even
     when $k \le n/2$ and $\dim \mathcal{C}_I = k - |I|$ hold, shortening can collapse
     $\mathcal{M}_{p_I(x)}$ and $\mathcal{P}_{p_I(x)}$ to equal dimension (`codim = 0`), as occurs
     on the $[6, 3]_7$ $1$-TGRS code with $k = 3 \le 6/2$, $t = 1$, $h = 0$, $\eta = 1$, and
     $I = \{0\}$ (where $\dim \mathcal{C}_I = 2$ and $\dim \mathcal{M}_{p_I} = \dim \mathcal{P}_{p_I}
     = 2$).
   - *Counterexample*: `Papers.arxiv_2412_15160.erratum_sec51_shortened_diagram`.
   - *Repair*: `Papers.arxiv_2412_15160.sec51_shortened_diagram` proves `codim = 0` or `1` in
     general and strict `codim = 1` under the non-degeneracy conditions
     `Module.finrank F Mp + 1 = k - I.card` and `Module.finrank F Pp = k - I.card`.
