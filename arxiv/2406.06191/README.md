# Formalization of `arXiv:2406.06191v1` (Hilgart & Ziegler)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Tobias Hilgart and Volker Ziegler, *"On the unique solvability of the simultaneous Pell equations $x^2-a\, y^2 = 1$ and $z^2 - b\, x^2 = 1$"* (`arXiv:2406.06191v1`).

## Mathematical Overview

For positive integers $a, b$, the paper studies the simultaneous Pell system

$$x^2 - a y^2 = 1, \qquad z^2 - b x^2 = 1$$

in positive integers $(x, y, z) \in \mathbb{Z}_{\ge 1}^3$:

1. **Theorem 1.2 (`exists_a0_atMostOneSolution`)**: For every fixed integer $b \ge 2$, there exists an effectively computable constant $a_0 > b$ depending only on $b$ such that for all $a \ge a_0$, the simultaneous Pell equations have at most one solution $(x, y, z)$ in positive integers.
2. **Implementation Procedure (`Procedure.lean`)**: For a fixed nonsquare $b \ge 2$, the paper replaces the fundamental Pell solution by the fundamental unit $\varepsilon > 1$ of the quadratic field $\mathbb{Q}[\sqrt{b}]$, proves irrationality of $\mu = \log\sqrt{b} / \log\varepsilon$ (`irrational_cfMu`), bounds the smaller exponent $n_1 \le c_{n_1}$ via continued fractions of $\mu$, decomposes $x_n^2 - 1$ using its square-free part $\Pi$ to bound the exponent $l$ in $\gamma_n = \delta_a^l$, reduces the second-exponent bound $c_{n_2}$ via Baker–Davenport reduction, and tests whether $(x_{n'}^2 - 1)/(x_n^2 - 1) = (y'/y)^2$ is a rational square.
3. **Theorem 1.3 (`brun_range_atMostOneSolution`)**: For $1 \le b \le 10000$ and all $a \ge b$, the simultaneous Pell equations have at most one positive integer solution, proved unconditionally via a kernel-checked Algorithm 1 certificate over $2 \le b \le 10000$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Conjecture 1.1 | `Papers/arxiv_2406_06191/Auxiliary.lean` | `IsSimultaneousSol`, `AtMostOneSolution`, `CipuMignotteYuanConjecture`, `SimultaneousPellUniqueConjecture` |
| Section 2 | `Papers/arxiv_2406_06191/Auxiliary.lean` | `pellOneUnit`, `exists_pos_pellOne_power`, `two_mul_sqrt_lt_pellOneUnit`, `exists_not_continuedFractionLowerBound_at_eq`, `one_div_add_two_mul_lt_abs_sub_mul_of_lt`, `one_div_add_two_succ_mul_lt_abs_sub_mul_of_le`, `bakerDavenportReduction`, `exists_not_matveevLiteralBound` |
| Section 3 (Eqs. (4)–(8)) | `Papers/arxiv_2406_06191/MainTheorem.lean` | `cOne`, `simultaneousSol_power_params`, `exists_not_line301_point52_bound`, `matveevCoeffConst`, `single_solution_matveev_bound`, `single_solution_m_bound_of_n1` |
| Section 3 (Eqs. (9)–(11), Theorem 1.2) | `Papers/arxiv_2406_06191/MainTheoremProof.lean` | `isMulIndepPair_pellOneUnit_sqrt`, `two_solutions_linearForm_noDelta`, `exists_n1_bound_of_two_solutions`, `exists_a0_atMostOneSolution` |
| Section 4, Remarks 4.1–4.2 | `Papers/arxiv_2406_06191/Procedure.lean` | `quadFieldUnit`, `irrational_cfMu`, `exists_quadFieldUnit_power_of_pell_one`, `cfBoundN1`, `smaller_exp_le_cfBoundN1`, `squarefreePart`, `exists_not_line408_cl_bound`, `exp_le_floor_log_gamma_div_log_two_sqrt_squarefreePart`, `linearForm_gamma_of_second_sol`, `second_exp_le_bd_reduced_bound`, `isSquare_rat_sub_one_div_iff`, `atMostOneSolution_of_no_square_ratio`, `lt_two_mul_mul_log_of_lt_mul_log`, `goldenRatio_pow_sub_one_le_den_convergent`, `not_isSimultaneousSol_self` |
| Section 4 Algorithm 1 Soundness & Certificates | `Papers/arxiv_2406_06191/CertDefs.lean`, `CertMatveev.lean`, `CertLog.lean`, `CertPQA.lean`, `CertCheb.lean`, `CertSoundness.lean`, `CertPart01.lean`–`CertPart38.lean` | `checkSingleB`, `verifyNode`, `two_simultaneousSol_quadFieldUnit_bounds`, `fpLnBounds_sound`, `pqaMinPellFour_sound`, `pellUkFast_lt_pow`, `cheb_candidate_exponent_cases`, `checkSingleB_sound`, `verifyNode_sound` |
| Theorem 1.3 | `Papers/arxiv_2406_06191/RangeSearch.lean` | `brun_range_atMostOneSolution` |

## Axioms

All 1708 declarations under `Papers.arxiv_2406_06191` rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the `PaperLib` Matveev linear-form megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (also tracked in `formalization.yaml` under `status.axioms`).

## Formalization Notes

All items below refer to the compiled text of `arXiv:2406.06191v1`.

### 1. Missing `B ≥ 1` Hypothesis in Theorem 2.1 (Matveev's Theorem)

- **Source statement**: Theorem 2.1 chooses any $B \ge \max_{1 \le j \le 3} |b_j| A_j / A_1$ without requiring $B \ge 1$ (and without the standard $\max\{|\log \alpha_j|, 0.16\}$ lower floor in $A_j$), concluding $\log |\Lambda| > -c_{\text{Mat}} D^2 A_1 A_2 A_3 \log(1.5 e D \log(1.5 e D) B)$.
- **Note**: When $B < 1/(1.5 e D \log(1.5 e D))$, the logarithmic factor $\log(1.5 e D \log(1.5 e D) B)$ is strictly negative, making the right-hand side strictly positive while $\log |\Lambda|$ can be negative.
- **Counterexample (`Papers.arxiv_2406_06191.exists_not_matveevLiteralBound`)**: Over $E = \mathbb{Q}$ ($D = 1$) with $(\alpha_1, \alpha_2, \alpha_3) = (3, 5, 2)$, $(b_1, b_2, b_3) = (0, 0, 1)$, $(A_1, A_2, A_3) = (1000, 2, 1)$, and $B = 1/1000$, all stated hypotheses hold while $\log |\log 2| < 0$ violates the inequality.
- **Repair (`Papers.arxiv_2406_06191.single_solution_matveev_bound`)**: Imposing $B \ge 1$ (and $A_j \ge \max\{D h(\alpha_j), |\log \alpha_j|, 0.16\}$) restores validity.

### 2. Boundary Case $q = q_\ell$ in Lemma 2.3 (Continued-Fraction Lower Bound)

- **Source statement**: Lemma 2.3 states that for irrational $\mu = [a_0; a_1, a_2, \dots]$, $\ell \ge 1$, $A = \max_{1 \le j \le \ell} a_j$, and any rational $p/q$ with $q \le q_\ell$, $\frac{1}{(2+A) q_\ell} < |p - q \mu|$.
- **Note**: At equality $q = q_\ell$ and $p = p_\ell$, the convergent error satisfies $|p_\ell - q_\ell \mu| < \frac{1}{a_{\ell+1} q_\ell}$, which violates $\frac{1}{(2+A) q_\ell} < |p_\ell - q_\ell \mu|$ whenever $a_{\ell+1} \ge A + 2$.
- **Counterexample (`Papers.arxiv_2406_06191.exists_not_continuedFractionLowerBound_at_eq`)**: Take $\mu = (100 + \sqrt{2}^{-1})/(101 + \sqrt{2}^{-1})$ and $\ell = 1$, where $a_1 = 1$, $q_1 = 1$, $A = 1$, and $(p, q) = (1, 1)$ gives $|1 - \mu| = 1/(101 + \sqrt{2}^{-1}) < 1/3 = 1/((2+A) q_1)$.
- **Repair (`Papers.arxiv_2406_06191.one_div_add_two_mul_lt_abs_sub_mul_of_lt` & `one_div_add_two_succ_mul_lt_abs_sub_mul_of_le`)**: The bound holds for all $1 \le q < q_\ell$ with $A = \max_{1 \le j \le \ell} a_j$, and for all $1 \le q \le q_\ell$ when $A' = \max_{1 \le j \le \ell+1} a_j$ includes $a_{\ell+1}$.

### 3. Constant $0.52$ in the Parameter $B$ (Section 3, Display Between Eqs. (7) and (8))

- **Source statement**: In Section 3 (display between Eq. (7) and Eq. (8)), the preprint claims $m + \frac{\log(c_1 \sqrt{b})}{\log(2\sqrt{b})} < m + 0.52 = B$ for $b \ge 2$ and $\epsilon \ge 2\sqrt{b}$.
- **Note**: Because $c_1 > 1$, $\frac{\log(c_1 \sqrt{b})}{\log(2\sqrt{b})} > \frac{\log \sqrt{b}}{\log(2\sqrt{b})}$, which equals $0.5$ at $b = 4$ and exceeds $0.52$ for all $b \ge 5$ (and even at $b = 3$ with $\epsilon = 2 + \sqrt{3}$, $\frac{\log(c_1 \sqrt{3})}{\log(2\sqrt{3})} \approx 0.5391$, while $|b_3| A_3 / A_1 = \frac{\log b}{\log \delta_a} > m + 0.52$ for small $(a, b)$).
- **Counterexample (`Papers.arxiv_2406_06191.exists_not_line301_point52_bound`)**: At $b = 3$ with $\epsilon = 2 + \sqrt{3}$, $\frac{\log(c_1 \sqrt{3})}{\log(2\sqrt{3})} > 0.52$, and at $(a, b, x, y, z) = (120, 119, 11, 1, 120)$ ($m = n = 1$), $|b_3| A_3 / A_1 = \frac{\log 119}{\log(11 + \sqrt{120})} > 1.54 > m + 0.52$.
- **Repair (`Papers.arxiv_2406_06191.single_solution_m_bound_of_n1`)**: Taking $B = m + 1$ (since $\frac{\log(c_1 \sqrt{b})}{\log(2\sqrt{b})} < 1$) satisfies $B \ge \max_{1 \le j \le 3} |b_j| A_j / A_1$ for all $a > b \ge 2$ and replaces $\log(m + 0.52)$ by $\log(m + 1)$ without affecting the asymptotic bound on $c_m$.

### 4. Omitted Logarithm in Denominator of $c_l$ (Section 4, Display Before Eq. (13))

- **Source statement**: In Section 4 (display just before Eq. (13)), the preprint writes $c_l = \left\lfloor \frac{\log \gamma_n}{2\sqrt{\Pi}} \right\rfloor$ as an upper bound for the exponent $l$ in $\gamma_n = \delta_a^l$, where $\Pi$ is the square-free part of $x_n^2 - 1$.
- **Note**: Comparing $\gamma_n = \delta_a^l$ with $\delta_a \ge 2\sqrt{a} \ge 2\sqrt{\Pi}$ takes logarithms of both sides and yields $l \le \frac{\log \gamma_n}{\log(2\sqrt{\Pi})}$, as written in Algorithm 1 (line 22), rather than dividing by $2\sqrt{\Pi}$ without a logarithm.
- **Counterexample (`Papers.arxiv_2406_06191.exists_not_line408_cl_bound`)**: At $(a, b, x, y, z) = (14, 3, 15, 4, 26)$, $(15, 4, 26)$ is a simultaneous solution with $\gamma_n = 15 + 4\sqrt{14} = \delta_{14}^1$ ($l = 1$) and $\Pi = 14$, whereas $\left\lfloor \frac{\log(15 + \sqrt{224})}{2\sqrt{14}} \right\rfloor = 0 < 1 = l$.
- **Repair (`Papers.arxiv_2406_06191.exp_le_floor_log_gamma_div_log_two_sqrt_squarefreePart`)**: Using $c_l = \left\lfloor \frac{\log \gamma_n}{\log(2\sqrt{\Pi})} \right\rfloor$ (matching Algorithm 1, line 22) proves $l \le c_l$ for all $x \ge 2$.

## Source & Attribution

- **Title**: On the unique solvability of the simultaneous Pell equations $x^2-a\, y^2 = 1$ and $z^2 - b\, x^2 = 1$.
- **Authors**: Tobias Hilgart, Volker Ziegler
- **Source**: [https://arxiv.org/abs/2406.06191](https://arxiv.org/abs/2406.06191) (`arXiv:2406.06191v1`)
- **Copyright**: Copyright (c) 2024 the authors
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Provided as-is without warranties (see Section 5 of CC BY 4.0).
- **Adaptation Notice**: AI-generated Lean 4 formalization adapted from the source preprint; statements and proofs were translated into Lean 4 and minor algebraic/bounding slips documented in `## Formalization Notes` were repaired.
- **Non-Endorsement**: The original authors do not endorse this adapted work.
