# On the polynomial equation $P(Q(x_1,\ldots,x_m))=Q(P(x_1),\ldots,P(x_m))$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arseny Mingajev's preprint classifying nondegenerate polynomial pairs
$(P, Q) \in \mathbb{C}[x] \times \mathbb{C}[x_1, \ldots, x_\nu]$ ($\nu \ge 2$, $\deg P > 1$)
satisfying $P(Q(x_1, \ldots, x_\nu)) = Q(P(x_1), \ldots, P(x_\nu))$.

## Source & Attribution

- **Title**: *On the polynomial equation $P(Q(x_1,\ldots,x_m))=Q(P(x_1),\ldots,P(x_m))$*
- **Author(s)**: Arseny Mingajev
- **Copyright**: Copyright © 2024 Arseny Mingajev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10465 (`arXiv:2412.10465v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `main.tex` (`arXiv:2412.10465v1`, submitted `2024-12-12`).
- **Axioms**: Every definition, theorem, lemma, corollary, remark, repair, non-vacuity check, and counterexample in `Papers.arxiv_2412_10465` is proved **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external axiomatized theorems.
- **Main classification (`Theorem 1.2`) and remarks**: `Papers.arxiv_2412_10465.main_theorem` formalizes Theorem 1.2 in full generality for all $\nu \ge 2$ without additional hypotheses, together with non-vacuity witness `Papers.arxiv_2412_10465.main_theorem_nonvacuity` (in $\nu = 3$ variables with non-monic $P$ and $P(0) \neq 0$) and both parts of Remark 1.3 (`monomial_mem_commPairSet_iff` and `chebyshev_mem_commPairSet_not_monomial`).
- **Repaired preliminary statements**: Minor statement and proof-step discrepancies in Lemma 1.1, Lemma 2.2, Equation (3.1), Lemma 3.3, and two intermediate proof steps (lines 265–270 and lines 448–452 of `main.tex`) are resolved via sharp repaired statements in `Defs.lean`, `TwoVariable.lean`, and `InductiveStep.lean`, accompanied by formal counterexamples under standard Lean axioms in `ErrataCounterexamples.lean` and [Formalization Notes](#formalization-notes).

## Canonical Lean Carriers Used

All results are stated on shared canonical carriers rather than custom wrappers:
- Univariate complex polynomials: `Polynomial ℂ` and `Polynomial.Chebyshev.T ℂ`.
- Multivariate complex polynomials: `MvPolynomial (Fin ν) ℂ`, homogeneous grading `MvPolynomial.IsHomogeneous` / `MvPolynomial.homogeneousComponent`, and coordinate-splitting equivalences `MvPolynomial.finSuccEquiv' ℂ i` and `MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)`.
- Complex affine group $\mathrm{Aff}(\mathbb{C})$: `ℂ ≃ᵃ[ℂ] ℂ` (`AffineEquiv ℂ ℂ`).

## Module Map

- [Papers/arxiv_2412_10465.lean](Papers/arxiv_2412_10465/) — root export re-exporting all submodules in `Papers.arxiv_2412_10465`.
- [Defs.lean](Papers/arxiv_2412_10465/Defs.lean) — `polyCommEq`, `commPairSet` ($\mathscr{S}_\nu$), `mkAff`, `affToPoly`, `conjPoly`, `conjMvPoly`, `NotUnivariate`, conjugation invariance (`polyCommEq_conj_iff`, `mem_commPairSet_conj_iff`), repaired Lemma 1.1 (`exists_conjPoly_eval_zero_of_ne_one`, `exists_conjPoly_eval_zero_of_natDegree_gt_one`, `exists_conjPoly_eval_zero_and_monic`), and Remark 1.3 (`monomial_mem_commPairSet_iff`, `chebyshev_mem_commPairSet_not_monomial`).
- [Homogeneous.lean](Papers/arxiv_2412_10465/Homogeneous.lean) — univariate equation $Q(x^n) = Q(x)^n$ (`eq_C_mul_X_pow_of_comp_X_pow`), Corollary 2.3 (`bivariate_isHomogeneous_eq_sum`, `eq_C_mul_X_pow_mul_X_pow_of_isHomogeneous`), Lemma 2.4 (`eq_C_of_coeff_zero_ne_zero`), Lemma 2.5 (`isHomogeneous_of_bind_pow_eq_pow`), and Lemma 3.1 (`eq_C_mul_monomial_of_bind_pow_eq_pow`).
- [TwoVariable.lean](Papers/arxiv_2412_10465/TwoVariable.lean) — unified Lemma 2.1 / Lemma 3.2 (`leadCoeff_finSuccEquiv'_not_const`, `lemma_2_1_bivariate`), Equation (2.1) (`eq_two_one_mv`, `eq_two_one`), repaired Lemma 2.2 (`lemma_2_2_repaired`), and Theorem 1.2 for $\nu = 2$ (`main_theorem_two`).
- [InductiveStep.lean](Papers/arxiv_2412_10465/InductiveStep.lean) — Lemma 3.2 (`lemma_3_2`), Equation (3.1) (`eq_three_one`), repaired Lemma 3.3 (`lemma_3_3_repaired`), Theorem 1.2 for arbitrary $\nu \ge 2$ (`main_theorem`), and non-vacuity (`main_theorem_nonvacuity`).
- [ErrataCounterexamples.lean](Papers/arxiv_2412_10465/ErrataCounterexamples.lean) — formal counterexamples under standard Lean axioms for every statement and proof-step discrepancy listed in [Formalization Notes](#formalization-notes).
- [Formalization Notes](#formalization-notes) — detailed list of discrepancies in `main.tex` (`arXiv:2412.10465v1`), corresponding repairs, and counterexample declarations.

## Source Correspondence

| Source item (`main.tex`) | Formalization (`Papers.arxiv_2412_10465.*`) |
| :--- | :--- |
| Section 1, eq. `\eqref{main}` & $\mathscr{S}_\nu$ (lines 176–180) | `polyCommEq`, `commPairSet` (`Defs.lean`) |
| Section 1, $\mathrm{Aff}(\mathbb{C})$ & conjugation invariance (lines 183–198) | `mkAff`, `conjPoly`, `conjMvPoly`, `mem_commPairSet_conj_iff` (`Defs.lean`) |
| Section 1, Lemma 1.1 (`\label{lemma: 11}`, lines 200–209) | `exists_conjPoly_eval_zero_of_ne_one`, `exists_conjPoly_eval_zero_of_natDegree_gt_one`, `exists_conjPoly_eval_zero_and_monic` (`Defs.lean`); `lemma_1_1_counterexample` (`ErrataCounterexamples.lean`) |
| Section 1, eq. `\eqref{nondeg}` (lines 223–225) | `NotUnivariate` (`Defs.lean`) |
| Section 1, Theorem 1.2 (`\label{th: main}`, lines 222–230) | `main_theorem_two` (`TwoVariable.lean`), `main_theorem`, `main_theorem_nonvacuity` (`InductiveStep.lean`) |
| Section 1, Remark 1.3(a)–(b) (`\label{rem: main}`, lines 233–239) | `monomial_mem_commPairSet_iff`, `chebyshev_mem_commPairSet_not_monomial` (`Defs.lean`) |
| Section 2, Lemma 2.1 (lines 261–291) | `leadCoeff_finSuccEquiv'_not_const`, `lemma_2_1_bivariate` (`TwoVariable.lean`); `proof_gap_line269_counterexample` (`ErrataCounterexamples.lean`) |
| Section 2, eq. `\eqref{1}` (lines 294–301) | `eq_two_one_mv`, `eq_two_one` (`TwoVariable.lean`) |
| Section 2, Lemma 2.2 (lines 304–339) | `lemma_2_2_repaired` (`TwoVariable.lean`); `lemma_2_2_multiplicity_counterexample`, `lemma_2_2_nonmonic_counterexample` (`ErrataCounterexamples.lean`) |
| Section 2, univariate $Q(x^n) = Q(x)^n$ (lines 345–354) | `eq_C_mul_X_pow_of_comp_X_pow` (`Homogeneous.lean`) |
| Section 2, Corollary 2.3 (`\label{cor: 23}`, lines 356–357) | `bivariate_isHomogeneous_eq_sum`, `eq_C_mul_X_pow_mul_X_pow_of_isHomogeneous` (`Homogeneous.lean`) |
| Section 2, Lemma 2.4 (`\label{lemma: 24}`, lines 365–385) | `eq_C_of_coeff_zero_ne_zero` (`Homogeneous.lean`) |
| Section 2, Lemma 2.5 (`\label{lemma: 25}`, lines 388–393) | `isHomogeneous_of_bind_pow_eq_pow` (`Homogeneous.lean`) |
| Section 3, Lemma 3.1 (`\label{lemma: 3.1}`, lines 406–418) | `eq_C_mul_monomial_of_bind_pow_eq_pow` (`Homogeneous.lean`) |
| Section 3, Lemma 3.2 (`\label{lemma: 3.2}`, lines 423–429) | `lemma_3_2` (`InductiveStep.lean`) |
| Section 3, eq. `\eqref{3.1}` (lines 431–455) | `eq_three_one` (`InductiveStep.lean`); `proof_gap_eq31_deg_zero_counterexample` (`ErrataCounterexamples.lean`) |
| Section 3, Lemma 3.3 (`\label{lemma: 3.3}`, lines 457–482) | `lemma_3_3_repaired` (`InductiveStep.lean`); `lemma_3_3_counterexample_one`, `lemma_3_3_counterexample_two` (`ErrataCounterexamples.lean`) |

## Formalization Notes

All references below refer to the compiled manuscript
`main.tex` (`arXiv:2412.10465v1`, submitted `2024-12-12`).
All counterexamples and repaired theorems are formalized strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

The main classification theorem (`\label{th: main}`, Theorem 1.2) holds as stated without
additional hypotheses and is formalized unconditionally in
`Papers.arxiv_2412_10465.main_theorem`. The items below record local statement and proof-step
discrepancies encountered in preliminary lemmas during formalization, together with their formal
counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2412_10465/ErrataCounterexamples.lean) and repairs in
[Defs.lean](Papers/arxiv_2412_10465/Defs.lean), [TwoVariable.lean](Papers/arxiv_2412_10465/TwoVariable.lean), and
[InductiveStep.lean](Papers/arxiv_2412_10465/InductiveStep.lean).

### 1. Lemma 1.1 (`\label{lemma: 11}`, `main.tex` lines 200–209)

- **Discrepancy**: The first sentence of Lemma 1.1 states that every polynomial
  $P(x) \in \mathbb{C}[x]$ with $\deg P > 0$ is affinely conjugate to a polynomial vanishing at
  $0$, arguing that $P(x) - x = 0$ has a root. When $\deg P = 1$ and the coefficient of $x$ is
  $1$ (i.e., $P(x) = x + b$ with $b \neq 0$), the difference $P(x) - x = b$ has no root and
  $C_e(P)(x) = x + a b$ never vanishes at $0$ for any $e(z) = a z + b' \in \mathrm{Aff}(\mathbb{C})$.
- **Counterexample**: `Papers.arxiv_2412_10465.lemma_1_1_counterexample`
  (`ErrataCounterexamples.lean`) proves that $P(x) = x + 1$ satisfies `0 < P.natDegree` yet
  `(conjPoly e P).eval 0 ≠ 0` for all `e : ℂ ≃ᵃ[ℂ] ℂ`.
- **Repair**: `Papers.arxiv_2412_10465.exists_conjPoly_eval_zero_of_ne_one` adds the sufficient
  hypothesis `P.coeff 1 ≠ 1` (covering $\deg P \ge 1$ whenever $P$ does not have leading linear
  term $x + c$, and in particular the sharp condition among polynomials not already vanishing at
  $0$), while `Papers.arxiv_2412_10465.exists_conjPoly_eval_zero_of_natDegree_gt_one` and
  `Papers.arxiv_2412_10465.exists_conjPoly_eval_zero_and_monic` (`Defs.lean`) prove both parts
  of Lemma 1.1 whenever `1 < P.natDegree`, which suffices for every downstream application in
  Sections 2 and 3.

### 2. Lemma 2.1 Proof Decomposition (`main.tex` lines 265–270)

- **Discrepancy**: In the proof by contradiction of Lemma 2.1, `main.tex` writes
  $Q(x, y) = f(x) + g(y) + x y q(x, y)$ with $\deg_x q < \deg f - 1$,
  $\deg_y q < \deg g - 1$, and $\min(\deg f, \deg g) > 1$. This implicitly assumes that both
  leading coefficients $Q_m(y)$ and $R_\ell(x)$ are simultaneously constant and that the pure
  univariate parts have degree $> 1$; when only $Q_m(y)$ is constant, both conditions can fail.
- **Counterexample**: `Papers.arxiv_2412_10465.proof_gap_line269_counterexample`
  (`ErrataCounterexamples.lean`) exhibits $Q(x_0, x_1) = x_0^2 + x_1 + x_0 x_1$, which is
  nondegenerate and has constant leading coefficient $1$ in $x_0$, yet admits no decomposition
  $f(x_0) + g(x_1) + x_0 x_1 q$ satisfying `1 < min f.natDegree g.natDegree` or
  `MvPolynomial.degreeOf 1 q < g.natDegree - 1`.
- **Repair**: `Papers.arxiv_2412_10465.leadCoeff_finSuccEquiv'_not_const` (`TwoVariable.lean`)
  proves nonconstancy of the leading coefficient in a single coordinate `i` at a time (unifying
  Lemma 2.1 and Lemma 3.2) by extracting the constant-in-other-variables part $f(x_i)$ and
  comparing coefficients of $(n - 1) N + M$, where $M = \deg_{x_i}(Q - f(x_i)) < N$.

### 3. Lemma 2.2 (`main.tex` lines 312–339)

- **Discrepancy**: Lemma 2.2 states that $Q_m$ has a single root $r_0$ of multiplicity $m$
  (where $m = \deg_x Q$) and that $P(y) = (y - r_0)^n + r_0$. Two adjustments are needed when $P$
  has not yet been normalized to be monic: (a) the multiplicity of the unique root $r_0$ of
  $Q_m$ is $\deg Q_m$, which need not equal $m = \deg_x Q$; and (b) Equation `\eqref{1}` retains
  the leading coefficient $a_n = P.\mathrm{leadingCoeff}$ in $a_n^{m - 1}$, so without monicity
  one obtains $P(y) = a_n (y - r_0)^n + r_0$ rather than $(y - r_0)^n + r_0$.
- **Counterexamples**:
  - `Papers.arxiv_2412_10465.lemma_2_2_multiplicity_counterexample` (`ErrataCounterexamples.lean`):
    $(x^2, x_0^3 x_1^5) \in \mathscr{S}_2$ has $m = 3$, whereas $Q_3(x_1) = x_1^5$ has unique root
    $0$ of multiplicity $5 \neq 3$.
  - `Papers.arxiv_2412_10465.lemma_2_2_nonmonic_counterexample` (`ErrataCounterexamples.lean`):
    $(2 x^2, 2 x_0 x_1) \in \mathscr{S}_2$ is nondegenerate and has $Q_1(x_1) = 2 x_1$ vanishing
    uniquely at $r_0 = 0$, yet $P(y) = 2 y^2 \neq y^2$.
- **Repair**: `Papers.arxiv_2412_10465.lemma_2_2_repaired` (`TwoVariable.lean`) establishes that
  $Q_m$ has a unique root $r_0$ of multiplicity `Q_m.natDegree`, that
  $P(y) = a_n (y - r_0)^n + r_0$ (specializing to $(y - r_0)^n + r_0$ under `P.Monic`), and that
  $P$ is affinely conjugate to $x^n$.

### 4. Equation `\eqref{3.1}` Edge Case $\deg_{x_\nu} Q = 0$ (`main.tex` lines 448–452)

- **Discrepancy**: Equation `\eqref{3.1}` is derived by equating the highest powers of $x_\nu$ on
  both sides of $P(Q) = Q(P)$, assuming implicitly that $m = \deg_{x_\nu} Q \ge 1$. When
  $m = 0$, $Q$ does not depend on $x_\nu$ and its $x_\nu$-leading term is $Q_0$, which satisfies
  $P(Q_0) = Q_0(P(x_1), \ldots, P(x_{\nu-1}))$ rather than $Q_0^n = Q_0(P(x_1), \ldots, P(x_{\nu-1}))$.
  (In addition, line 451 misprints the right-hand side of `\eqref{3.1}` as
  $Q_m(P(x_1, \ldots, x_{\nu - 1}))$ instead of $Q_m(P(x_1), \ldots, P(x_{\nu - 1}))$.)
- **Counterexample**: `Papers.arxiv_2412_10465.proof_gap_eq31_deg_zero_counterexample`
  (`ErrataCounterexamples.lean`) shows that for $\nu = 3$, $P(x) = x^2 + 2x$ and
  $Q(x_0, x_1, x_2) = (x_0 + 1)(x_1 + 1) - 1$ satisfy all standing hypotheses of Theorem 1.2 and
  Lemma 1.1 (`(P, Q) ∈ commPairSet 3`, `NotUnivariate Q`, `P.eval 0 = 0`, `P.Monic`,
  `1 < P.natDegree`), with $m = \deg_{x_2} Q = 0$ and nonconstant $Q_0$, yet
  $Q_0^2 \neq Q_0(P(x_0), P(x_1))$.
- **Repair**: `Papers.arxiv_2412_10465.eq_three_one` (`InductiveStep.lean`) includes the sharp
  hypothesis `1 ≤ (MvPolynomial.finSuccEquiv' ℂ (Fin.last m) Q).natDegree` with the intended
  componentwise substitution, while `Papers.arxiv_2412_10465.main_theorem` handles the $m = 0$
  branch directly by reducing to the inductive hypothesis in $\nu - 1$ variables.

### 5. Lemma 3.3 (`\label{lemma: 3.3}`, `main.tex` lines 457–482)

- **Discrepancy**: Lemma 3.3 states that if $Q \in \mathbb{C}[x_1, \ldots, x_k]$ is nonconstant,
  $P(0) = 0$, $\deg P = n > 1$, and $Q$ satisfies `\eqref{3.1}`, then $(P, Q)$ can only be solved
  by polynomials that are affinely conjugate to monomials. Under the affine conjugation action
  $C_e(Q)(x) = e(Q(e^{-1}(x_1), \ldots, e^{-1}(x_k)))$ defined in Section 1, Equation
  `\eqref{3.1}` ($Q^n = Q(P)$) is not invariant under translation or scaling of the outer output of
  $Q$: conjugating $P(y) = y^2$ by $e(z) = z - 1$ gives $P_1(y) = y^2 + 2y$ and shifted
  monomials such as $Q(x) = x + 1$ or $Q(x_0, x_1) = (x_0 + 1)(x_1 + 1)$, which solve
  `\eqref{3.1}` yet are not affinely conjugate to monomials via `conjMvPoly`.
- **Counterexamples**:
  - `Papers.arxiv_2412_10465.lemma_3_3_counterexample_one` (`ErrataCounterexamples.lean`):
    for $k = 1$, $P(y) = y^2 + 2y$ and $Q(x_0) = x_0 + 1$ satisfy all hypotheses of Lemma 3.3 yet
    `conjMvPoly e Q` is never a monomial `C c * monomial α 1`.
  - `Papers.arxiv_2412_10465.lemma_3_3_counterexample_two` (`ErrataCounterexamples.lean`):
    for $k = 2$, $P(y) = y^2 + 2y$ and $Q(x_0, x_1) = (x_0 + 1)(x_1 + 1)$ similarly satisfy all
    hypotheses of Lemma 3.3 yet `conjMvPoly e Q` is never a monomial.
- **Repair**: `Papers.arxiv_2412_10465.lemma_3_3_repaired` (`InductiveStep.lean`) proves the
  sharp conclusion needed for Theorem 1.2: there exist $e \in \mathrm{Aff}(\mathbb{C})$,
  $c \in \mathbb{C}$, and $\alpha \neq 0$ with $c^{n - 1} = 1$ such that
  `conjPoly e P = Polynomial.X ^ P.natDegree` and the coordinate substitution
  $Q(e^{-1}(x_1), \ldots, e^{-1}(x_k))$ equals $c x^\alpha$. (In the $c = 0$ branch at lines
  481–482, `InductiveStep.lean` implements the proof directly by factoring out the maximal monic
  univariate divisor $F(x_m) \in \mathbb{C}[x_m]$ of $Q$, proving $F^n \mid F \circ P$ in
  $\mathbb{C}[x]$, and comparing degrees.)

### 6. Minor Notational Typos (Non-Substantive)

- `main.tex` line 356 (Corollary 2.3): writes $H(\nu, 1)$ where $z = x/y$ instead of $H(z, 1)$.
- `main.tex` lines 412 and 416 (proof of Lemma 3.1): writes $x_{m+1}$ instead of $x_{\nu+1}$.
- `main.tex` line 451 (Equation `\eqref{3.1}`): writes $Q_m(P(x_1, \ldots, x_{\nu - 1}))$ instead
  of $Q_m(P(x_1), \ldots, P(x_{\nu - 1}))$.
