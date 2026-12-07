# Solovay Reducibility Implies S2a-Reducibility

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ivan Titov**, *Solovay reducibility implies S2a-reducibility* (`arXiv:2408.04074v1`).

## Formalization Notes

The following two statement discrepancies were identified in the compiled LaTeX source (`main.tex`) of Ivan Titov, *Solovay reducibility implies S2a-reducibility* (`arXiv:2408.04074v1`, 2024-08-07). Both are repaired cleanly in `Papers/arxiv-2408.04074/MainTheorem.lean`, and neither compromises the unparametrized implication $\alpha \le_{\mathrm{S}} \beta \implies \alpha \le_{S_{2a}} \beta$ for positive c.a. targets $\beta \in (0, 1)$, exact-constant preservation for computable/left-c.e. constants $c$, or the strict separation result.

### 1. Missing Positivity Guard $\beta > 0$ under the $[0, 1)$ Solovay Reducibility Definition

- **Source location**: `arXiv:2408.04074v1`, Section 1, Proposition 1.4 (`main.tex` lines 173–175) and Section 2, Theorem 2.1 (`main.tex` lines 204–208), under the standing $[0, 1)$ convention (`main.tex` line 136) and Definition 1.3 (`main.tex` lines 158–163).
- **Note**: Under Definition 1.3, the witnessing partial computable function $g \colon \subseteq \mathbb{Q} \cap [0, 1) \to \mathbb{Q} \cap [0, 1)$ is constrained to satisfy $0 < \alpha - g(q) < c(\beta - q)$ only for rationals $q \in \mathbb{Q} \cap [0, 1)$ with $q < \beta$. At the left endpoint $\beta = 0 \in [0, 1)$ (which is rational, hence left-c.e. and computably approximable), the unit-interval left cut $LC(0) \cap [0, 1)$ is empty. Consequently, the nowhere-defined partial computable map witnesses $\alpha \le_{\mathrm{S}}^c 0$ vacuously for every $\alpha \in [0, 1)$ and every $c \in \mathbb{R}$, including real numbers $\alpha \in [0, 1)$ that are neither left-c.e. nor computably approximable (by countability of computable approximations). Notice also that at $\beta = 0$, the citation in `main.tex` line 215 to Zheng and Rettinger [Theorem 3.2(2)] relies on $\beta > 0$ (or unrestricted $\mathbb{Q}$ in the domain of $g$).
- **Lean witness**: `Papers.arxiv_2408_04074.solovayReducible_zero_of_mem_Ico`, `Papers.arxiv_2408_04074.closure_of_left_ce_fails_at_zero`, and `Papers.arxiv_2408_04074.the_theorem_fails_at_zero` (`Papers/arxiv-2408.04074/MainTheorem.lean`) construct explicit $\alpha, \beta \in [0, 1)$ ($\beta = 0$) satisfying all stated hypotheses of Proposition 1.4 and Theorem 2.1 while $\alpha$ is not computably approximable (and hence not left-c.e.).
- **Amended statements**: `Papers.arxiv_2408_04074.unitLeftComputable_of_solovayReducible` and `Papers.arxiv_2408_04074.unitLeftComputable_of_solovayReducibleWith` (requiring `0 < β`), together with the positive-$\beta$ forms of Theorem 2.1 below.

### 2. Exact Solovay-Constant Preservation in Theorem 2.1 for Non-Left-c.e. Constants $c$

- **Source location**: `arXiv:2408.04074v1`, Section 2, Theorem 2.1 (`main.tex` lines 204–208) and the strict-inequality search condition (`main.tex` lines 244–248).
- **Note**: Theorem 2.1 asserts that for every c.a. real $\beta \in [0, 1)$ and every $\alpha \in [0, 1)$ such that $\alpha \le_{\mathrm{S}} \beta$ with Solovay constant $c \in \mathbb{R}$, one obtains $\alpha \le_{S_{2a}} \beta$ with the *exact same* $S_{2a}$-constant $c$. In the proof (`main.tex` lines 244–248), the parallel search for step $n$ checks whether $g(q_{m_\ell}) - g(q_{m_k}) < c\,(q_{m_\ell} - q_{m_k} + 2^{-n-2})$, which is semi-decidable for arbitrary rational inputs when $c$ is left-c.e. (and unnecessary when $\beta$ itself is left-c.e.), but need not be semi-decidable when $c \in \mathbb{R}$ is not left-c.e. Indeed, the exact-constant statement fails even when $0 < \beta < 1$: let $\tau \in (0, 1/2]$ be Turing's ternary halting real for the diagonal halting set (left-c.e., not right-c.e.), and set
  $$\beta = \frac{3}{4} - \frac{1}{4}\tau \in \left[\frac{5}{8}, \frac{3}{4}\right], \qquad \alpha = \beta^2 \in (0, 1), \qquad c = 2\beta.$$
  Then $\beta$ is right-c.e. (hence c.a.) and not left-c.e., and $g(q) = q^2$ maps $\mathbb{Q} \cap [0, 1)$ into itself while satisfying $0 < \beta^2 - q^2 = (\beta + q)(\beta - q) < 2\beta(\beta - q)$ for all $q \in \mathbb{Q} \cap [0, \beta)$, so $\alpha \le_{\mathrm{S}}^c \beta$. However, if computable rational approximations $a_n \to \beta^2$ and $b_n \to \beta$ satisfied $|\beta^2 - a_n| \le 2\beta(|\beta - b_n| + 2^{-n})$ for all $n$, then whenever $b_n \ge \beta$ expanding $(b_n - \beta)^2$ would give $(b_n - \beta)^2 \le \max(0, b_n^2 - a_n) + 2 \cdot 2^{-n} =: d_n \to 0$, yielding a computable lower sequence $b_n - r_n \le \beta$ converging to $\beta$ (with $r_n \ge \sqrt{d_n}$ computable, $r_n \to 0$) and forcing $\beta$ to be left-c.e., a contradiction.
- **Lean witness**: `Papers.arxiv_2408_04074.the_theorem_exact_const_counterexample` (`Papers/arxiv-2408.04074/MainTheorem.lean`) constructs $\alpha, \beta \in (0, 1)$ and $c = 2\beta \in \mathbb{R}$ satisfying $\beta$ c.a. and $\alpha \le_{\mathrm{S}}^c \beta$ on $[0, 1)$ while $\neg (\alpha \le_{S_{2a}}^c \beta)$.
- **Amended statements**: Under `0 < β`, exact preservation $\alpha \le_{S_{2a}}^c \beta$ holds whenever $c$ is left-computable (`Papers.arxiv_2408_04074.unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputableConst`, covering all rational/computable constants) or $\beta$ is left-c.e. (`Papers.arxiv_2408_04074.unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputable`); without any computability assumption on $c$, $\alpha$ is c.a. and $\alpha \le_{S_{2a}}^{c'} \beta$ holds for every real $c' > c$ (`Papers.arxiv_2408_04074.unitS2aReducibleWith_of_solovayReducibleWith_lt`), giving the unparametrized implication `Papers.arxiv_2408_04074.unitS2aReducible_of_solovayReducible`.

## Source & Attribution

- **Title**: *Solovay reducibility implies S2a-reducibility*
- **Author(s)**: Ivan Titov
- **Copyright**: Copyright © 2024 Ivan Titov (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2408.04074](https://arxiv.org/abs/2408.04074) (`arXiv:2408.04074v1`, posted 2024-08-07; arXiv math.LO)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2408.04074.lean` and `Papers/arxiv-2408.04074/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, and counterexamples are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions.

- **Unit-interval setting (`Definitions.lean`)**: Following the paper's standing convention (`main.tex`, Section 1), rational approximations, left cuts, Solovay translation functions, and $S_{2a}$ approximations are modeled on $\mathbb{Q} \cap [0, 1)$ and $\mathbb{R} \cap [0, 1)$ (while Solovay and $S_{2a}$ constants range over $\mathbb{R}$). Equivalence bridges relate these `[0, 1)` predicates directly to the unrestricted $\mathbb{R}$-line infrastructure in `PaperLib.Computability.ComputableAnalysis.SolovayReducibility`.
- **Main results (`MainTheorem.lean`)**:
  - Downward closure of left-c.e. reals under Solovay reducibility for positive targets $\beta > 0$ (`unitLeftComputable_of_solovayReducible`, repairing Proposition 1.4).
  - Exact-constant implication $\alpha \le_{\mathrm{S}}^c \beta \implies \alpha \le_{S_{2a}}^c \beta$ for positive c.a. targets $\beta > 0$ when either $c$ is left-computable (`unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputableConst`) or $\beta$ is left-c.e. (`unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputable`); unconditional implication for every strictly larger constant $c' > c$ (`unitS2aReducibleWith_of_solovayReducibleWith_lt`) and in unparametrized form (`unitS2aReducible_of_solovayReducible`).
  - Strict separation ($1 - \alpha \le_{S_{2a}}^1 \alpha$ and $1 - \alpha \not\le_{\mathrm{S}} \alpha$) for left-c.e. non-right-c.e. $\alpha \in [0, 1)$ (`unitS2a_and_not_solovay_complement`), instantiated on Turing's diagonal halting ternary real (`exists_unit_s2a_and_not_solovay`), together with a strictly positive Solovay-to-$S_{2a}$ benchmark witness (`exists_strictly_positive_solovay_s2a_witness`).
  - Constructive disproofs of the unguarded $\beta = 0$ case and the general exact-constant claim when both $\beta$ and $c$ fail to be left-c.e. (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2408.04074v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv-2408.04074.lean`](Papers/arxiv_2408_04074/) | Re-exports `Definitions` and `MainTheorem` |
| §1 Introduction & background (`[0, 1)` Defs 1.1–1.3, 1.5) | [`Definitions.lean`](Papers/arxiv_2408_04074/Definitions.lean) | `IsUnitCompApprox`, `IsUnitComputablyApproximable`, `IsUnitLeftComputable`, `IsUnitRightComputable`, `isUnitLeftComputable_one_sub_iff`, `unitLeftCut`, `UnitSolovayReducibleWith`, `UnitSolovayReducible`, `UnitS2aReducibleWith`, `UnitS2aReducible`, `unitSolovayReducibleWith_iff_isSolovayReducibleWith`, `unitS2aReducibleWith_iff_isS2aReducibleWith` |
| §1 Prop 1.4 & §2 Theorem 2.1, Prop 2.2 | [`MainTheorem.lean`](Papers/arxiv_2408_04074/MainTheorem.lean) | `unitLeftComputable_of_solovayReducible`, `closure_of_left_ce_fails_at_zero`, `unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputableConst`, `unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputable`, `unitS2aReducibleWith_of_solovayReducibleWith_lt`, `unitS2aReducible_of_solovayReducible`, `the_theorem_exact_const_counterexample`, `the_theorem_fails_at_zero`, `unitS2a_and_not_solovay_complement`, `exists_unit_s2a_and_not_solovay` |

See `## Formalization Notes` for the two statement discrepancies noted during formalization of `arXiv:2408.04074v1`.
