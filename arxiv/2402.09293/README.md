# On the Monogenity of Totally Complex Pure Octic Fields (`arXiv:2402.09293v1`)

Lean 4 formalization of the mathematical definitions, propositions, lemmas, Thue–LLL reduction bounds, and an explicit non-principal ideal class counterexample for István Gaál, *"On the monogenity of totally complex pure octic fields"*, `arXiv:2402.09293v1` (2024).

## Formalization Notes

- **Paper**: István Gaál, *"On the monogenity of totally complex pure octic fields"*, `arXiv:2402.09293v1` (2024).

### 1. Non-Unit Conic Scale Factor `S` and Non-`Z = 0` Relative Monogenizers When `h_M > 1` (`main.tex:318-346` and `main.tex:500-510`, `arXiv:2402.09293v1`)

### Source Claim

In Section 4 (`main.tex:318-336`, Equations (13)–(15)), for a relative power-integral-basis generator $\delta = X \alpha + Y \alpha^2 + Z \alpha^3$ ($X, Y, Z \in \mathbb{Z}_M$, $Z \ne 0$) satisfying the pure octic relative index equations
$$Q_1(X, Y, Z) = X^2 - \sqrt{m}\, Z^2 = \varepsilon \in H, \qquad Q_2(X, Y, Z) = Y^2 - X Z = 0,$$
the author clears denominators in the rational conic parametrization
$$S X = -P^2 + 2 P Q - Q^2, \qquad S Y = -P Q + Q^2, \qquad S Z = -Q^2$$
with $S, P, Q \in \mathbb{Z}_M$, observes that the $3 \times 3$ coefficient matrix of $(P^2, P Q, Q^2)$ has determinant $-1$, and concludes (`main.tex:324-336`):

> *"Moreover $S \in \mathbb{Z}_M$ divides the determinant of the matrix $\begin{pmatrix} -1 & 2 & -1 \\ 0 & -1 & 1 \\ 0 & 0 & -1 \end{pmatrix}$ ... Therefore we obtain that $S$ is a units in $M$."*

From `IsUnit S`, the author deduces (`main.tex:337-346`, Equation (15)) that $(A, B) = (P - Q, Q) \in \mathbb{Z}_M^2$ solves the unit-right-hand-side quartic relative Thue equation $A^4 - \sqrt{m}\, B^4 = \rho$ with $\rho = S^2 U \in H$, and concludes in Section 4.3 (`main.tex:500-510`) that for every considered $m \in (-5000, 0)$ with $m \ne -1$, all bounded solutions have $Z = 0$ (so every bounded relative power-integral-basis generator $\delta$ of $K$ over $M$ is $\mathbb{Z}_M$-equivalent to $\alpha$).

### Mathematical Counterexample (`m = -5`)

In a general imaginary quadratic ring of integers $\mathbb{Z}_M = \mathbb{Z}[\sqrt{m}]$ ($m < 0$, $m$ square-free, $m \not\equiv 1 \pmod 4$) with class number $h_M > 1$, $\mathbb{Z}_M$ is not a principal ideal domain, so $P, Q \in \mathbb{Z}_M$ cannot in general be scaled within $\mathbb{Z}_M$ to become coprime up to units. Instead, if $\mathfrak{a} = (P, Q)$ is a non-principal ideal of $\mathbb{Z}_M$ whose square $\mathfrak{a}^2 = (S)$ is principal (for instance, any ideal of order $2$ in the ideal class group of $M$), then $\mathfrak{a}^2 = (P^2, P Q, Q^2) = (S)$ allows $(X, Y, Z) = S^{-1}(-P^2 + 2 P Q - Q^2,\, -P Q + Q^2,\, -Q^2)$ to lie in $\mathbb{Z}_M^3$ and generate the unit ideal $(1)$ even though $S$ is **not** a unit in $\mathbb{Z}_M$. (In I. Gaál and M. Pohst, *J. Number Theory* **85** (2000), 201–219, $S$ must range over a finite set of non-associate generators of principal ideals dividing squares of representatives of the ideal classes of $M$.)

Concretely, take $m = -5$:
1. $-5 \in (-5000, 0)$ satisfies condition $(*)$ ($-5 \ne 0, 1$, square-free, $(-5) \bmod 4 = 3 \ne 1$), so $\mathbb{Z}_M = \mathbb{Z}[\sqrt{-5}]$ and $\mathcal{O}_K = \mathbb{Z}[\alpha]$ where $\alpha = \sqrt[8]{-5}$.
2. Set $X = 2 + \sqrt{-5}$, $Y = -1 + \sqrt{-5}$, and $Z = -2 \in \mathbb{Z}[\sqrt{-5}]$, and consider
   $$\delta = (2 + \alpha^4)\alpha + (-1 + \alpha^4)\alpha^2 - 2\alpha^3 \in \mathcal{O}_K.$$
   Every coordinate of $\delta$ in $(1, \alpha, \dots, \alpha^7)$ has absolute value $\le 2 < 10^{200}$.
3. Direct computation in $\mathbb{Z}[\sqrt{-5}]$ gives
   $$X^2 - \sqrt{-5}\, Z^2 = (4 + 4\sqrt{-5} - 5) - 4\sqrt{-5} = -1 \in \mathbb{Z}[\sqrt{-5}]^\times, \qquad Y^2 - X Z = (-4 - 2\sqrt{-5}) - (-4 - 2\sqrt{-5}) = 0.$$
   Hence the $4 \times 4$ relative transition matrix of $(1, \delta, \delta^2, \delta^3)$ in $(1, \alpha, \alpha^2, \alpha^3)$ has determinant $F(-1, 0) = (-1)^3 = -1 \in \mathbb{Z}[\sqrt{-5}]^\times$, so $\delta$ genuinely generates a relative power integral basis $\mathcal{O}_K = \mathbb{Z}[\sqrt{-5}][\delta]$.
4. Yet $Z = -2 \ne 0$, so $\delta$ is **not** $\mathbb{Z}[\sqrt{-5}]$-equivalent to $\alpha$, and **no** unit $S \in \mathbb{Z}[\sqrt{-5}]^\times = \{\pm 1\}$ and $P, Q \in \mathbb{Z}[\sqrt{-5}]$ can satisfy $S Z = -Q^2$, because taking norms in $\mathbb{Z}[\sqrt{-5}]$ would give $4 = N(Q)^2 = (q_1^2 + 5 q_2^2)^2$, i.e., $q_1^2 + 5 q_2^2 = 2$, which has no solution in $\mathbb{Z}^2$.
5. Here the non-principal prime ideal $\mathfrak{p} = (3, 1 + \sqrt{-5}) = (4 + \sqrt{-5}, 1 + \sqrt{-5})$ has $\mathfrak{p}^2 = (-2 + \sqrt{-5})$, corresponding to the non-unit scale $S = -2 + \sqrt{-5}$ ($N(S) = 9$), $P = 4 + \sqrt{-5}$, $Q = 1 + \sqrt{-5}$, $A = P - Q = 3$, and $B = Q = 1 + \sqrt{-5}$, which satisfies the non-unit quartic Thue equation
   $$A^4 - \sqrt{-5}\, B^4 = S^2 (-1) = 1 + 4\sqrt{-5} \notin \mathbb{Z}[\sqrt{-5}]^\times.$$

*(Note: For this particular relative generator $\delta$ at $m = -5$, no shift $y_0 \sqrt{-5} \pm \delta$ has absolute index $\pm 1$, so Conjecture 3 (`main.tex:189-193`) itself is not refuted by $\delta$; however, the proof of Theorem 2 (`main.tex:177-182`) relies directly on the unit-scale reduction `IsUnit S` across all $2024$ fields in $(-5000, 0)$, the majority of which have $h_M > 1$.)*

### Formalized Disproof and Non-Vacuity Theorems

- Standing-hypothesis non-vacuity witness: `Papers.arxiv_2402_09293.exists_pureOcticField_neg_five` (`Papers/arxiv_2402_09293/Counterexample.lean`).
- Non-principality of $(3, 1 + \sqrt{-5})$ and non-unit Thue identity: `Papers.arxiv_2402_09293.not_isPrincipal_ideal_three_one_add_omega`, `Papers.arxiv_2402_09293.counterexample_nonunit_scale_and_thue`.
- Disproof of unit-scale conic parametrization (`main.tex:318-346`): `Papers.arxiv_2402_09293.not_forall_unit_scale_parametrization`.
- Disproof of Section 4.3 relative generator $Z = 0$ classification (`main.tex:500-510`): `Papers.arxiv_2402_09293.not_forall_relative_monogenizer_Z_eq_zero`.
- Downstream results not formalized (depend on the refuted unit-scale reduction): Theorem 2 (`main.tex:177-182`).

## Source & Attribution

- **Title**: *On the monogenity of totally complex pure octic fields*
- **Author(s)**: István Gaál
- **Copyright**: Copyright © 2024 István Gaál (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09293 (`arXiv:2402.09293v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

All formalized declarations in this directory and in the companion general module `PaperLib/NumberTheory/IndexForm/PureOctic.lean` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

During formalization of Section 4 (`main.tex:318-346`) and Section 4.3 (`main.tex:500-510`), we identified a mathematical error in the conic-parametrization reduction when the quadratic subfield $M = \mathbb{Q}(\sqrt{m})$ has class number $h_M > 1$: clearing denominators in $S X = -P^2 + 2 P Q - Q^2$, $S Y = -P Q + Q^2$, $S Z = -Q^2$ does **not** force $S \in \mathbb{Z}_M$ to be a unit in $M$ when $(P, Q)$ generates a non-principal ideal whose square is $(S)$. At $m = -5$ ($h_M = 2$), $\delta = (2 + \alpha^4)\alpha + (-1 + \alpha^4)\alpha^2 - 2\alpha^3 \in \mathcal{O}_K$ has coordinates bounded by $2 < 10^{200}$ and generates a relative power integral basis of $K = \mathbb{Q}(\sqrt[8]{-5})$ over $M = \mathbb{Q}(\sqrt{-5})$, yet $Z = -2 \ne 0$ and no unit $S \in \mathbb{Z}[\sqrt{-5}]^\times = \{\pm 1\}$ satisfies $S Z = -Q^2$. Accordingly:

- Every sound definition, algebraic reduction, proposition, parameter census, $Z = 0$ degree-$16$ index classification, Section 4.1 Thue conjugate estimate, and Section 4.2 LLL reduction lemma (Lemma 5) is formalized and proved under standard Lean axioms.
- The open Conjecture 3 (`main.tex:189-193`) is formalized as the `Prop` definition `NumberField.PureOcticMonogenityConjecture` in `PaperLib/NumberTheory/IndexForm/PureOctic.lean`, with its specialization to $-5000 < m < 0$ proved in `Papers.arxiv_2402_09293.conjecture_implies_canonical_on_neg5000`.
- Public disproof theorems (under all standing and local hypotheses) and a standing-hypothesis non-vacuity witness on `PureOcticField (-5)` are proved in `Papers/arxiv_2402_09293/Counterexample.lean`, while the downstream Theorem 2 (`main.tex:177-182`) whose proof depends on the refuted unit-scale reduction is omitted (see `## Refuted Key Results` below and `## Formalization Notes`).
- Section 5 (`main.tex:529-535`, *"Computational remarks"*) consists solely of Maple runtime notes and carries no mathematical claims beyond the earlier sections.

## Refuted Key Results

- **Equation (13) / Section 4 unit-scale conic parametrization (`main.tex:318-346`)** (unit-scale conic parametrization identity in Equations (13)–(15) of `arXiv:2402.09293v1`, claiming `IsUnit S` in $\mathbb{Z}_M$): Disproved under all standing and local hypotheses by `Papers.arxiv_2402_09293.not_forall_unit_scale_parametrization` (standing-hypothesis non-vacuity witness: `Papers.arxiv_2402_09293.exists_pureOcticField_neg_five`); see `## Formalization Notes`.
- **Section 4.3 relative monogenizer $Z = 0$ claim (`main.tex:500-510`)** (relative power-integral-basis $Z = 0$ classification claim for $m \ne -1$ in `arXiv:2402.09293v1`): Disproved under all standing and local hypotheses by `Papers.arxiv_2402_09293.not_forall_relative_monogenizer_Z_eq_zero` (standing-hypothesis non-vacuity witness: `Papers.arxiv_2402_09293.exists_pureOcticField_neg_five`); see `## Formalization Notes`.

Downstream results not formalized (depend on the refuted Equation (13) unit-scale conic parametrization (`main.tex:318-346`) and Section 4.3 relative monogenizer $Z = 0$ claim (`main.tex:500-510`)): Theorem 2 (`main.tex:177-182`, `arXiv:2402.09293v1`); see `## Formalization Notes`.

## Module Map

| File | Contents & Source Correspondence (`main.tex`, `arXiv:2402.09293v1`) |
| :--- | :--- |
| `PaperLib/NumberTheory/IndexForm/PureOctic.lean` | Universal Gaál–Pohst relative quartic index form factorization (`NumberField.det_quarticRelativeTransitionMatrix_eq_quarticResolventCubic`), power expansion (`NumberField.quarticRelativeTransitionMatrix_pow_eq`), pure octic monogenicity predicate `NumberField.IsPureOcticMonogenicParam`, generator equivalence `NumberField.PureOcticGeneratorEquiv`, and `NumberField.PureOcticMonogenityConjecture` (`main.tex:137-193, 238-274`). |
| `Papers/arxiv_2402_09293/PureOcticBasis.lean` | Irreducibility of $X^8 - m$ over $\mathbb{Z}$ and $\mathbb{Q}$, concrete number field model `PureOcticField m`, Proposition 1 (`main.tex:137-142`: `isRingMonogenizer_iff_isPureOcticMonogenicParam`), exact census of $2024$ fields in $(-5000, 0)$ (`card_pureOcticMonogenicParamsNeg5000`), power integral basis `pureOcticIntBasis` and split coordinates (Equations (1)–(2)), and pairwise inequivalent canonical generators $\alpha, \alpha^5, \alpha^3, \alpha^7$ at $m = -1$ (`main.tex:130-193`). |
| `Papers/arxiv_2402_09293/RelativeQuartic.lean` | Quadratic integer subalgebra $\mathbb{Z}[\alpha^4] \simeq \mathbb{Z}[\sqrt{m}] \simeq \mathcal{O}_{\mathbb{Q}(\sqrt{m})}$, unit group $H$ of $\mathbb{Z}[\sqrt{m}]$, relative power integral bases (`IsRelativeMonogenizer`, `relIntBasis`), Lemma 4 (`main.tex:252-266`: `quartic_relative_index_norm_eq_pos_or_neg_one`), pure octic $V = 0$ reduction (`isRelativeMonogenizer_pureOctic_iff`), conic identities (Equations (12)–(13)), universal quartic Thue identity (Equations (14)–(15)), and unit-scale coordinate height bound $< 10^{101}$ (Equation (16), `main.tex:197-367`). |
| `Papers/arxiv_2402_09293/AbsoluteZZero.lean` | Exact $8 \times 8$ transition matrix `zZeroAbsMatrix` and closed-form degree-$16$ determinant $4096 m^6 y_0^{16} + 2176 m^3 y_0^8 + 1$ (`det_zZeroAbsMatrix`), proving $y_0 = 0$ and classifying all absolute monogenizers in the $Z = 0$ branch (`isPureOcticCanonicalGenerator_of_Z_eq_zero`) and the $(X, Y) = (0, 0)$ branch at $m = -1$ (`isPureOcticCanonicalGenerator_neg_one_of_XY_eq_zero`) (`main.tex:289-293, 503-524`). |
| `Papers/arxiv_2402_09293/Counterexample.lean` | Standing-hypothesis non-vacuity witness `exists_pureOcticField_neg_five`, non-principality of $(3, 1 + \sqrt{-5})$ in $\mathbb{Z}[\sqrt{-5}]$, explicit relative monogenizer $\delta = (2 + \alpha^4)\alpha + (-1 + \alpha^4)\alpha^2 - 2\alpha^3$ at $m = -5$, and public disproofs `not_forall_unit_scale_parametrization` and `not_forall_relative_monogenizer_Z_eq_zero` (`main.tex:318-346, 500-510`). |
| `Papers/arxiv_2402_09293/ThueReduction.lean` | Complex embedding of $\mathbb{Z}[\sqrt{m}]$, relative conjugates $\alpha^{(j)}$ over $\mathbb{Q}(\sqrt{m})$, conjugate separation product $\prod_{j \ne j_0} |\alpha^{(j)} - \alpha^{(j_0)}| = 4 |\sqrt[8]{m}|^3$, Section 4.1 Thue conjugate estimates (`thue_min_conjugate_le_symbolic`, `thue_min_conjugate_le_of_norm_B_ge_ten`: $\le 0.4564 C^{-3}$ for $|B| \ge 10$), general LLL first-vector bound `lll_first_vector_norm_sq_le`, and Section 4.2 Lemma 5 (`main.tex:460-471`: `gaal_lll_bound_reduction`). |
| `Papers/arxiv_2402_09293.lean` | Root umbrella re-exporting all five modules of `Papers.arxiv_2402_09293`. |
