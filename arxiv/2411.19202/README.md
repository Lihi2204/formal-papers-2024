# Points Below a Parabola in Affine Planes of Prime Order

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sam Adriaensen and Zsuzsa Weiner, *Points below a parabola in affine
planes of prime order* (`arXiv:2411.19202v2`, DOI `10.36045/j.bbms.241203`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Notes on four minor statement/proof discrepancies observed while formalizing Sam Adriaensen and
Zsuzsa Weiner, *Points below a parabola in affine planes of prime order* (`arXiv:2411.19202v2`,
`main.tex`). All counterexamples below are formalized and verified in
`Papers/arxiv_2411_19202/Errata.lean`.

### 1. Omitted Divisibility Hypothesis $p \mid |\mathcal{S}|$ in Result 1.1 (`main.tex` line 186)

- **Source statement**: In Section 1 (`main.tex` lines 168–169), Kiss and Somlai's setting is
  introduced under the standing condition $p \mid |\mathcal{S}|$, where equidistribution means
  constant line intersection size. However, the second sentence of Result 1.1 (`main.tex` line
  186, citing `[KS24, Theorem 1.1]`) states without repeating $p \mid |\mathcal{S}|$ that every
  set of $\mathrm{AG}(2, p)$ having exactly $3$ special directions is equivalent up to affine
  transformation to either $\mathcal{S}_0 = \{(x, y) \in \mathbb{F}_p^2 \mid y < x\}$ or its
  complement.
- **Note**: Without $p \mid |\mathcal{S}|$, a direction $(d)$ is equidistributed with
  respect to $\mathcal{S}$ whenever all lines of slope $d$ meet $\mathcal{S}$ in
  $\lfloor |\mathcal{S}| / p \rfloor$ or $\lceil |\mathcal{S}| / p \rceil$ points (`main.tex`
  line 164). At $p = 5$, the non-collinear triangle
  $\mathcal{S} = \{(0, 0), (1, 0), (0, 1)\} \subseteq \mathrm{AG}(2, 5)$ has cardinality
  $|\mathcal{S}| = 3$ ($5 \nmid 3$), so $\lfloor 3/5 \rfloor = 0$ and $\lceil 3/5 \rceil = 1$.
  Thus a direction is special for $\mathcal{S}$ if and only if $\mathcal{S}$ determines it, giving
  exactly $3$ special directions $\{(0), (4), (\infty)\}$, whereas $|\mathcal{S}_0| = 10$ and
  $|\mathbb{F}_5^2 \setminus \mathcal{S}_0| = 15$, precluding any affine equivalence. Under the
  standing divisibility assumption $p \mid |\mathcal{S}|$, the uniqueness classification holds for
  every prime $p > 2$.
- **Lean verification**:
  - Counterexamples: `Papers.arxiv_2411_19202.not_kissSomlaiThreeSpecialDirectionsClassification_five`
    and `Papers.arxiv_2411_19202.counterexample_kissSomlai_classification_without_dvd_five`
    (`Papers/arxiv_2411_19202/Errata.lean`).
  - Amended theorem: `Papers.arxiv_2411_19202.kissSomlai_three_special_directions_classification`
    (`Papers/arxiv_2411_19202/KissSomlaiClassification.lean`, assuming `p ∣ S.card`).

### 2. Divisibility of $|\mathcal{S}|$ by $p$ at $p = 3$ (Theorem 3.3, `main.tex` lines 396, 406, 422)

- **Source statement**: Theorem 3.3 assumes $p > 2$ is prime and asserts that $|\mathcal{S}|$ is a
  multiple of $p$, arguing in the proof that $\sum_{x \in \mathbb{F}_p} (\alpha x^2 + \gamma) = 0$
  in $\mathbb{F}_p$.
- **Note**: For $p = 3$, $\sum_{x \in \mathbb{F}_3} x^2 = 0^2 + 1^2 + 2^2 = 2 \neq 0$ in
  $\mathbb{F}_3$. Taking $\alpha = 1 \neq 0$ and $\beta = \gamma = 0$ over $\mathbb{F}_3$ gives
  $\mathcal{S} = \{(x, y) \in \mathbb{F}_3^2 \mid y < x^2\}$ of cardinality $|\mathcal{S}| = 2$,
  which is not divisible by $p = 3$. The divisibility holds for every prime $p > 3$.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2411_19202.counterexample_size_s_dvd_prime_three`
    (`Papers/arxiv_2411_19202/Errata.lean`).
  - Amended theorem: `Papers.arxiv_2411_19202.card_belowParabola_dvd_prime`
    (`Papers/arxiv_2411_19202/Parabola.lean`, assuming `3 < p`).

### 3. Omitted $p \sqrt{p} \ln(p)$ Factor in Intermediate Bound (Theorem 3.3 proof, `main.tex` line 438)

- **Source statement**: In the proof of Theorem 3.3, the intermediate estimate derived from
  Corollary 2.5 is printed as
  $$\left| 2 \sum_{y \in Q} \nu(y) - \binom{p}{2} \right| \leq c_p - 1,$$
  omitting the factor $p \sqrt{p} \ln(p)$ (which is restored in the theorem statement itself and
  in Remark 3.4 at line 451).
- **Note**: At $p = 7$ ($7 \equiv -1 \pmod 8$, so $c_7 = 2$ and $c_7 - 1 = 1$), the
  non-zero squares are $Q = \{1, 2, 4\}$ with $\sum_{y \in Q} \nu(y) = 7$, so
  $|2 \sum_{y \in Q} \nu(y) - \binom{7}{2}| = |14 - 21| = 7 > 1 = c_7 - 1$, whereas the intended
  bound $(c_7 - 1) p \sqrt{p} \ln(p) = 7 \sqrt{7} \ln(7) > 7$ holds.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2411_19202.counterexample_size_s_proof_step_seven`
    (`Papers/arxiv_2411_19202/Errata.lean`).
  - Amended bound: `Papers.arxiv_2411_19202.card_belowParabola_bound`
    (`Papers/arxiv_2411_19202/Parabola.lean`).

### 4. Omitted Value Condition in Cross-Isomorphism Criterion (Remark 3.7, `main.tex` line 561)

- **Source statement**: For $f, g \in \mathcal{F}$ and prime $p \geq 97$, Remark 3.7 states
  that $\mathcal{S} = \{(x, y) \in \mathbb{F}_p^2 \mid y < f(x)\}$ and
  $T = \{(x, y) \in \mathbb{F}_p^2 \mid y \leq g(x)\}$ are affinely isomorphic if and only if
  $f(X) = g(X) + 1$ and $f(X)$ never takes the value $-1$.
- **Note**: Comparing vertical line intersections $\mathrm{pr}_{\mathcal{S}, \infty}(-x) = \nu(f(x))$
  and $\mathrm{pr}_{T, \infty}(-x) = \nu(g(x)) + 1$ shows that $\mathcal{S}$ and $T$ are
  isomorphic if and only if $f(X) = g(X) + 1$ and $g(X)$ never takes the value $-1$, which is
  equivalent to $f(X) = g(X) + 1$ and $f(X)$ never takes the value $0$ (rather than $-1$). At
  $p = 101 \geq 97$ with non-square $\alpha_0 = 2$, the polynomials $f(X) = 2 X^2$ and
  $g(X) = 2 X^2 - 1$ satisfy $f(X) = g(X) + 1$ and $f(x) \neq -1$ for all $x \in \mathbb{F}_{101}$
  (since $-1$ is a square modulo $101$ while $2$ is not), yet $f(0) = 0$ and $g(0) = -1$, yielding
  $|\mathcal{S}| = 5050 \neq 5151 = |T|$ and hence no affine equivalence between $\mathcal{S}$ and
  $T$. (Note that the final count $3p + 1$ of isomorphism classes in Remark 3.7 remains unchanged,
  as $p + 1$ polynomials in $\mathcal{F}$ take the value $0$.)
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2411_19202.counterexample_remark_isomorphism_cross_101`
    (`Papers/arxiv_2411_19202/Errata.lean`).
  - Repaired equivalence: `Papers.arxiv_2411_19202.strict_nonStrict_parabola_affineEquiv_iff`
    and `Papers.arxiv_2411_19202.card_combinedParabolaFamily`
    (`Papers/arxiv_2411_19202/Classification.lean`).

## Source & Attribution

- **Title**: *Points below a parabola in affine planes of prime order*
- **Author(s)**: Sam Adriaensen, Zsuzsa Weiner
- **Copyright**: Copyright © 2024 Sam Adriaensen, Zsuzsa Weiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19202 (`arXiv:2411.19202v2`); DOI:
  https://doi.org/10.36045/j.bbms.241203; Published (`math.CO`, DOI `10.36045/j.bbms.241203`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2411_19202` and depend strictly on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Unconditionally proved background & paper theorems**: Every theorem, lemma, proposition,
  corollary, and remark in Sections 1–3 of `main.tex` is proved
  unconditionally from Mathlib under standard Lean axioms, including self-contained proofs of
  the Pólya–Vinogradov character-sum bound (`polya_vinogradov_bound`), Csikvári's lower bound
  (`csikvari_lower_bound`), Lebesgue's sum of quadratic residues (`lebesgue_sum_squares` and
  `lebesgue_sum_squares_bound`), Jacobsthal's consecutive quadratic-residue count
  (`jacobsthal_consecutive_squares` and `quadratic_image_consecutive_pairs`), and both halves of
  the Kiss–Somlai theorem (`kissSomlai_special_directions` and
  `kissSomlai_three_special_directions_classification`).
- **Source discrepancies**: Four minor statement/proof discrepancies in `main.tex` are
  documented in `## Formalization Notes`, with compiling counterexamples in `Errata.lean` and
  amended statements proved in `KissSomlaiClassification.lean`, `Parabola.lean`, and
  `Classification.lean`.

## Module Structure

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_19202.lean` | Root export | Re-exports all modules below |
| `Papers/arxiv_2411_19202/AffineDirections.lean` | Section 1 (Result 1.1, Definition 1.2) | `affineLine`, `projFn`, `IsEquidistributed`, `IsSpecialDirection`, `kissSomlaiSet`, `kissSomlai_special_directions` |
| `Papers/arxiv_2411_19202/KissSomlaiClassification.lean` | Section 1 (Result 1.1, `[KS24, Theorem 1.1]`) | `kissSomlai_three_special_directions_classification` |
| `Papers/arxiv_2411_19202/CharacterSums.lean` | Section 2 (Results 2.1–2.2, Notation 2.3) | `nu`, `nonZeroSquares`, `nonSquares`, `quadChar`, `polya_vinogradov_bound`, `csikvari_lower_bound` |
| `Papers/arxiv_2411_19202/QuadraticResidueSums.lean` | Section 2 (Result 2.4, Corollary 2.5, Lemma 2.6) | `lebesgue_sum_squares`, `lebesgue_sum_squares_bound`, `jacobsthal_consecutive_squares`, `quadratic_image_consecutive_pairs` |
| `Papers/arxiv_2411_19202/Parabola.lean` | Section 3 (Theorem 3.1, Remark 3.2, Theorem 3.3, Remark 3.4) | `belowParabola`, `belowOrOnParabola`, `projFn_belowParabola_cyclic_shift`, `projFn_belowParabola_interval`, `card_belowParabola_dvd_prime`, `card_belowParabola_bound` |
| `Papers/arxiv_2411_19202/Symmetry.lean` | Section 3 (Theorem 3.5) | `pglAct`, `embedAG2Set`, `verticalReflectionPGL`, `pglAct_fixes_dirPoint_zero_and_none`, `thm_sym` |
| `Papers/arxiv_2411_19202/Classification.lean` | Section 3 (Lemma 3.6, Remark 3.7) | `lm_equiv_ineq`, `affineReflectY`, `AreAffineEquiv`, `strict_parabola_affineEquiv_iff`, `nonStrict_parabola_affineEquiv_iff`, `strict_nonStrict_parabola_affineEquiv_iff`, `card_combinedParabolaFamily` |
| `Papers/arxiv_2411_19202/Errata.lean` | Source discrepancies | `not_kissSomlaiThreeSpecialDirectionsClassification_five`, `counterexample_kissSomlai_classification_without_dvd_five`, `counterexample_size_s_dvd_prime_three`, `counterexample_size_s_proof_step_seven`, `counterexample_remark_isomorphism_cross_101` |
