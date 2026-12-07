# Decomposition of Approximately Monotone and Convex Sequences (`arXiv:2404.15362v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Angshuman Robin Goswami, *Decomposition of Approximately Monotone and Convex Sequences* (`arXiv:2404.15362v1`).

## Formalization Notes

The notes below record mathematical discrepancies between compiled statements in
`main.tex` (`arXiv:2404.15362v1`, Angshuman Robin Goswami,
*Decomposition of Approximately Monotone and Convex Sequences*) and their Lean 4 formalizations.
Each item below includes a compiling Lean counterexample or obstruction proof on genuine
sequences or functions in `Papers/arxiv_2404_15362/Counterexamples.lean` together with the
amended theorem.

---

### 1. Proposition 2 (`P2`, `main.tex:168`): Forward Direction for Convex Sequences

- **Compiled statement (`arXiv:2404.15362v1`, `main.tex:168`)**:
  > Let $\langle u_n \rangle_{n=0}^{\infty}$ be a decreasing, convex sequence with positive terms
  > if and only if the reciprocal sequence $\langle v_n \rangle_{n=0}^{\infty}$ defined by
  > $v_n = \frac{1}{u_n}$ is positive, non-decreasing and concave.
- **Note**:
  The reverse implication ($\Leftarrow$) is valid: if $v_n > 0$ is non-decreasing and concave
  ($v_{n-1} + v_{n+1} \le 2 v_n$), then $u_n = 1 / v_n$ is positive, non-increasing, and convex.
  However, the forward implication ($\Rightarrow$) does not hold in general. In the proof
  (`main.tex:173`), from $u_n - u_{n-1} \le u_{n+1} - u_n \le 0$ and $0 < u_{n+1} \le u_{n-1}$ one
  obtains $(u_{n+1} - u_n) u_{n-1} \le (u_{n+1} - u_n) u_{n+1}$, which is in the opposite direction
  of the claimed inequality $(u_n - u_{n-1}) u_{n+1} \le (u_{n+1} - u_n) u_{n-1}$.
  Moreover, on all of $\mathbb{N}$, any positive concave sequence is automatically non-decreasing
  (`Papers.arxiv_2404_15362.prop2_pos_concaveSeq_monotone`), so an infinite positive,
  non-increasing, concave sequence must be constant; non-constant positive decreasing concave
  sequences exist only on finite prefixes $\{0, \dots, N\}$.
- **Counterexample (`Papers.arxiv_2404_15362.erratum1_counterexample_prop2`)**:
  Take $u_n = (1/2)^n$ for $n \in \mathbb{N}$. Then $u_n > 0$ for all $n$, $u_{n+1} < u_n$
  (strictly decreasing), and $2 u_n = (1/2)^{n-1} < (1/2)^{n-1} + (1/2)^{n+1} = u_{n-1} + u_{n+1}$
  (convex), whereas $v_n = 1 / u_n = 2^n$ satisfies $v_0 + v_2 = 1 + 4 = 5 > 4 = 2 v_1$ and is
  therefore convex rather than concave.
- **Amended formalization**:
  - `Papers.arxiv_2404_15362.prop2_inv_convexSeq_of_pos_concaveSeq` proves the valid converse
    (positive non-decreasing concave sequence $\implies$ positive non-increasing convex reciprocal).
  - `Papers.arxiv_2404_15362.prop2_inv_convexSeq_of_concaveSeq` proves the valid finite-prefix
    forward statement on $\{0, \dots, N\}$ when $u$ is positive, non-increasing, and *concave*
    (witnessed non-trivially by `witness_prop2_finite_concaveSeq_nondegenerate`).

---

### 2. Unnumbered Proposition after Proposition 8 (`main.tex:541`): Parity Under $f(x) + f(a + b - x) = 0$

- **Compiled statement (`arXiv:2404.15362v1`, `main.tex:541`)**:
  > Let $f : I \to \mathbb{R}$ satisfies the functional equation $f(x) + f(a + b - x) = 0$.
  > Then the function $g : I' \to \mathbb{R}$ defined by
  > $g(\theta) := f\left(\frac{a + b}{2} + \theta\right)$ is even.
- **Note**:
  Substituting $x = \frac{a + b}{2} - \theta$ for $\theta \in I' = [-\frac{b - a}{2}, \frac{b - a}{2}]$
  gives $f(\frac{a + b}{2} - \theta) + f(\frac{a + b}{2} + \theta) = 0$, i.e.
  $g(-\theta) = -g(\theta)$. Thus $g$ is *odd* rather than *even*.
- **Counterexample (`Papers.arxiv_2404_15362.erratum2_counterexample_unnumbered_prop`)**:
  On $[a, b] = [0, 1]$, the function $f(x) = x - \frac{1}{2}$ satisfies
  $f(x) + f(1 - x) = 0$ for all $x \in [0, 1]$, yet $g(\theta) = f(\frac{1}{2} + \theta) = \theta$
  has $g(-1/2) = -1/2 \ne 1/2 = g(1/2)$.
- **Amended formalization**:
  `Papers.arxiv_2404_15362.prop8b_oddOn_of_twistOp_add_eq_zero` proves that $g$ is odd on
  $[-\frac{b - a}{2}, \frac{b - a}{2}]$.

---

### 3. Theorem 11 (`T11`, `main.tex:547`): Subgradient Domain in Condition `(iii)`

- **Compiled statement (`arXiv:2404.15362v1`, `main.tex:547`)**:
  Condition `(iii)` of Theorem 11 states that there exists a function $\varphi : I \to \mathbb{R}$
  on the compact interval $I = [a, b]$ ($a < b$) such that
  $(\mathcal{T}_f)(u) + (x - u)\varphi(u) \le (\mathcal{T}_f)(x)$ for all $x, u \in I$.
- **Note**:
  For a convex function $f$ on the closed interval $[a, b]$ whose reflected function
  $(\mathcal{T}_f)(x) = f(a + b - x)$ has an infinite one-sided derivative at an endpoint
  $u \in \{a, b\}$, the supremum $\sup_{x < u} \frac{(\mathcal{T}_f)(u) - (\mathcal{T}_f)(x)}{u - x}$
  in the proof (`main.tex:582`) can be $+\infty$ (at $u = b$) or taken over an empty set (at $u = a$),
  so no finite slope $\varphi(u) \in \mathbb{R}$ exists on the entire closed interval $[a, b]$.
  Restricting $u$ in `(iii)` to the open interior $(a, b)$ restores full equivalence with `(i)`,
  `(ii)`, `(iv)`, and `(v)`.
- **Counterexample (`Papers.arxiv_2404_15362.erratum3_counterexample_thm11`)**:
  On $[a, b] = [0, 1]$, the function $f(x) = -\sqrt{x}$ is continuous and convex on $[0, 1]$,
  so conditions `(i)`, `(ii)`, `(iv)`, and `(v)` hold, yet $(\mathcal{T}_f)(x) = -\sqrt{1 - x}$
  has $(\mathcal{T}_f)(1) - (\mathcal{T}_f)(1 - \delta) = \sqrt{\delta}$, so any global slope
  function would require $\varphi(1) \ge \delta^{-1/2}$ for all $\delta \in (0, 1]$, which is
  impossible for $\varphi(1) \in \mathbb{R}$.
- **Amended formalization**:
  `Papers.arxiv_2404_15362.thm11_convexOn_twistOp_tfae` proves the full 5-way equivalence with
  condition `(iii)` quantified over interior points $u \in (a, b)$ and $x \in [a, b]$, and
  `Papers.arxiv_2404_15362.thm11_global_slope_imp_convexOn` records that existence of a global
  slope function on $[a, b]$ still implies convexity of $f$ on $[a, b]$.

---

### 4. Proposition 55 (`P55`, `main.tex:519-524`): Shift-Periodicity Domain on $[a, b]$

- **Compiled statement (`arXiv:2404.15362v1`, `main.tex:519-524`)**:
  The source defines a function $f : [a, b] \to \mathbb{R}$ to be periodic with period
  $0 < L < b - a$ via the existence, for every $x \in [a, b]$, of a (non-zero) integer $n$ such
  that $x + n L \in [a, b]$ and $f(x) = f(x + n L)$, and states that $\mathcal{T}_f$ is then
  periodic as well.
- **Note**:
  For $\frac{b - a}{2} < L < b - a$, the midpoint $x = \frac{a + b}{2} \in [a, b]$ has
  $x + n L \notin [a, b]$ for every non-zero integer $n \in \mathbb{Z} \setminus \{0\}$, so the
  existential shift-periodicity condition `IsShiftPeriodicOnIcc a b L f` is unsatisfiable in the
  upper half-range $\frac{b - a}{2} < L < b - a$. By contrast, the standard restricted
  periodicity condition `IsPeriodicOnIcc a b L f` ($\forall x \in [a, b],\, x + L \in [a, b] \implies f(x + L) = f(x)$)
  is non-vacuously satisfiable for all $0 < L < b - a$.
- **Obstruction (`Papers.arxiv_2404_15362.erratum4_unsat_shiftPeriodicOnIcc`)**:
  Whenever $a \le b$ and $(b - a) / 2 < L$, no function $f : \mathbb{R} \to \mathbb{R}$ satisfies
  `IsShiftPeriodicOnIcc a b L f`.
- **Amended formalization**:
  - `Papers.arxiv_2404_15362.prop55_periodicOnIcc_twistOp` proves Proposition 55 under
    `IsPeriodicOnIcc` for all $0 < L < b - a$ (non-vacuity witnessed by
    `witness_periodicOnIcc_nondegenerate`).
  - `Papers.arxiv_2404_15362.prop55_shiftPeriodicOnIcc_twistOp` proves the shift-periodic
    formulation on the exact satisfiable range $0 < L \le (b - a) / 2$.

---

### Typographical Notes in Source Presentation (Non-Substantive)

- **Equation `E44` (`main.tex:387`)**: The printed inequality $u_i - u_{i-1} \le u_j + u_{j-1} + \varepsilon$
  contains a sign typo (`+` instead of `-`) for $u_i - u_{i-1} \le u_j - u_{j-1} + \varepsilon$
  ($1 \le i < j$), which is stated accurately in the abstract (`main.tex:104`) and used throughout
  the proofs of Proposition 20000 and Theorem 9.
- **Theorem 9999 (`main.tex:464`)**: The statement refers to a "strictly non-decreasing convex
  sequence", whereas the proof (`main.tex:466`) and abstract (`main.tex:145`) assume only that the
  sequence is non-decreasing. `Papers.arxiv_2404_15362.thm9999_comp_convexSeq` is proved for all
  non-decreasing non-negative convex sequences.

## Source & Attribution

- **Title**: *Decomposition of Approximately Monotone and Convex Sequences*
- **Author(s)**: Angshuman Robin Goswami
- **Copyright**: Copyright © 2024 Angshuman Robin Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.15362 (`arXiv:2404.15362v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, theorems, corollaries, and counterexamples are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Páles's approximation theorem for `ε`-monotone functions (`main.tex:249`) is proved directly from Mathlib real analysis (`Papers.arxiv_2404_15362.pales_epsMonotoneOn_decomp`), and Theorem 9 (`thm9_epsConvexSeq_interp_and_decomp`) derives the `ε`-convex sequence decomposition directly from Theorem 3 applied to first differences, so no additional axioms or external theorem hypotheses are needed.
- Source discrepancies and domain restrictions in `arXiv:2404.15362v1` (the forward direction of Proposition 2, the parity conclusion of the unnumbered Proposition after Proposition 8, boundary endpoint quantification in Theorem 11 `(iii)`, and the shift-periodicity range in Proposition 55) are documented in `## Formalization Notes` and proved in `Papers.arxiv_2404_15362.Counterexamples`, alongside their amended theorems.

## Module Overview

- [`Papers/arxiv_2404_15362/Basic.lean`](Papers/arxiv_2404_15362/Basic.lean):
  - Sequential convexity (`IsConvexSeq`, `isConvexSeq_iff_monotone_diff`), sequential concavity (`IsConcaveSeq`), `ε`-monotonicity (`IsEpsMonotoneSeq`, `IsEpsMonotoneOn`), `ε`-convexity (`IsEpsConvexSeq`, `IsEpsConvexOn`), `ε`-Hölder sequences (`IsEpsHolderSeq`), Lipschitz sequences and modulus (`IsLipschitzSeq`, `seqLipModulus`), and continuous piecewise-linear interpolation (`pwlInterp`).
  - **Proposition 1 (`P1`)**: `prop1_convexSeq_of_le_sqrt`.
  - **Proposition 2 (`P2`, repaired)**: `prop2_inv_convexSeq_of_pos_concaveSeq`, `prop2_pos_concaveSeq_monotone`, and `prop2_inv_convexSeq_of_concaveSeq`.
  - **Proposition 4 (`P4`)**: `prop4_decomp_sub_monotone`.
  - **Lemma 22 (`L22`)**: `lemma22_mediant_le` (weighted mediant inequality).
- [`Papers/arxiv_2404_15362/ApproxMonotoneConvex.lean`](Papers/arxiv_2404_15362/ApproxMonotoneConvex.lean):
  - **Páles's `ε`-monotone approximation**: `pales_epsMonotoneOn_decomp`.
  - **Theorem 3 (`T3`)**: `thm3_epsMonotoneSeq_interp_and_approx`.
  - **Proposition 6 (`P6`)**: `prop6_cauchySeq_isEpsMonotoneSeq`.
  - **Corollary 33 (`C33`)**: `cor33_cauchySeq_monotone_tendsto`.
  - **Theorem 15 (`T15`)**: `thm15_convexSeq_iff_convexOn_interp`.
  - **Proposition 20000 (`P20000`)**: `prop20000_add_isEpsConvexSeq`.
  - **Theorem 9 (`T9`)**: `thm9_epsConvexSeq_interp_and_decomp`.
  - **Theorem 9999 (`T9999`)**: `thm9999_comp_convexSeq`.
- [`Papers/arxiv_2404_15362/TwistingOperator.lean`](Papers/arxiv_2404_15362/TwistingOperator.lean):
  - Twisting operator `twistOp a b f x = f (a + b - x)` and involution identities (`twistOp_involutive`, `twistOp_comp_self`).
  - **Proposition 7 (`P7`)**: `prop7_antitoneOn_twistOp`.
  - **Proposition 55 (`P55`)**: `prop55_periodicOnIcc_twistOp`, `prop55_shiftPeriodicOnIcc_twistOp`, `isShiftPeriodicOnIcc_of_isPeriodicOnIcc`.
  - **Proposition 8 (`P8`)**: `prop8_evenOn_of_twistOp_eq`.
  - **Unnumbered Proposition (`main.tex:541`, repaired)**: `prop8b_oddOn_of_twistOp_add_eq_zero`.
  - **Theorem 11 (`T11`, repaired)**: `thm11_convexOn_twistOp_tfae`, `thm11_global_slope_imp_convexOn`.
  - **Proposition 14 (`P14`)**: `prop14_monotoneOn_slope`.
- [`Papers/arxiv_2404_15362/Counterexamples.lean`](Papers/arxiv_2404_15362/Counterexamples.lean):
  - Compiling counterexamples and obstructions (`erratum1_counterexample_prop2`, `erratum2_counterexample_unnumbered_prop`, `erratum3_counterexample_thm11`, `erratum4_unsat_shiftPeriodicOnIcc`) and intended-domain non-vacuity checks (`witness_prop2_finite_concaveSeq_nondegenerate`, `witness_periodicOnIcc_nondegenerate`, `witness_epsConvexSeq_nondegenerate`, `witness_twistOp_convex_nondegenerate`).
- `## Formalization Notes`: Detailed mathematical notes on the source discrepancies and typographical formalization notes in `arXiv:2404.15362v1`.
