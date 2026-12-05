# Formalization of arXiv:2402.14517

Lean 4 formalization of Zaijiu Shang and Yang Xu,
*The elliptical invariant tori of nearly integrable Hamiltonian system through symplectic
algorithms* (`arXiv:2402.14517`, 2024-02-22), verified strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). All sound definitions and algebraic/analytic results
from Sections 1, 2, 4, and 5 are formalized, while all ten numbered theorems, lemmas, and
corollaries in the compiled preprint are formally refuted as stated under the paper's own standing
and local hypotheses (see `## Refuted Key Results` below and [Formalization Notes](#formalization-notes)).

## Scope & Summary

This formalization covers all sound definitions, algebraic reductions, normal-form matrix
properties, homological determinant identities, parameter recursions, small-$t$ asymptotics, and
series convergence results from Sections 1, 2, 4, and 5 of `main.tex`,
together with a joint non-vacuity proof for the standing hypotheses
(`Papers.arxiv_2402_14517.standing_hypotheses_nonvacuous`).

All ten numbered theorems, lemmas, and corollaries in the compiled paper are mathematically false
as stated under the paper's own standing and local hypotheses (primarily because the paper uses
the continuous-time Rüssmann non-degeneracy condition $\langle \omega, y \rangle \not\equiv 0$
rather than affine Rüssmann non-degeneracy for discrete-time symplectic mappings, alongside three
independent analytic discrepancies in Lemmas 5.1, 5.2, and 5.3 and an additional sign omission in
Corollary 3.2). Rather than assuming refuted statements or writing conditional wrappers, every
refuted result is formally disproved under standard Lean axioms using explicit counterexamples
satisfying all standing and local hypotheses of the paper; sharp repaired versions of Lemma 5.2
($m = 1, 2$) and the Remark 4.3 lower bound are also proved. Full mathematical explanations appear
in [Formalization Notes](#formalization-notes).

## Refuted Key Results

Every disproof below is proved with zero `sorry` under standard Lean axioms inside
`namespace Papers.arxiv_2402_14517`, with standing-hypothesis joint inhabitation verified by
`Papers.arxiv_2402_14517.standing_hypotheses_nonvacuous` (see [Formalization Notes](#formalization-notes) for
details):

- **Theorem 3.1** (`\label{t01}`, `main.tex:365-367`, `arXiv:2402.14517`) — refuted by
  `Papers.arxiv_2402_14517.refute_theorem_3_1` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 3.1): none beyond those individually
  refuted below.
- **Theorem 3.2** (`\label{t02}`, `main.tex:369-383`, `arXiv:2402.14517`) — refuted by
  `Papers.arxiv_2402_14517.refute_theorem_3_2` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 3.2): Corollary 3.1 and Corollary 3.2
  (also individually refuted below).
- **Corollary 3.1** (`\label{co1}`, `main.tex:386-413`, `arXiv:2402.14517`) — refuted by
  `Papers.arxiv_2402_14517.refute_corollary_3_1` using a single fixed ($t_0$- and
  $\varepsilon$-independent) real-analytic periodic perturbation (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Corollary 3.1): Corollary 3.2 (also
  individually refuted below).
- **Corollary 3.2** (`\label{co2}`, `main.tex:414-424`, `arXiv:2402.14517`) — refuted irreparably
  on the paper's resonant system by `Papers.arxiv_2402_14517.refute_corollary_3_2` (with the
  auxiliary missing-absolute-value remark recorded in
  `Papers.arxiv_2402_14517.corollary_3_2_sign_error`; see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Corollary 3.2): none.
- **Theorem 5.1** (`\label{t1}`, `main.tex:782-800`, `arXiv:2402.14517`) — refuted by
  `Papers.arxiv_2402_14517.refute_theorem_5_1` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 5.1): Theorem 5.3, Theorem 3.1,
  Theorem 3.2, Corollary 3.1, Corollary 3.2 (each also individually refuted).
- **Lemma 5.1** (`\label{l1}`, `main.tex:805-818`, `arXiv:2402.14517`) — refuted as printed
  (omitted $(u_0 + 1)$-st derivative in the upper bound) by
  `Papers.arxiv_2402_14517.refute_lemma_5_1` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Lemma 5.1): Theorem 5.1 (also individually
  refuted).
- **Theorem 5.2** (`\label{t2}`, `main.tex:887-902`, `arXiv:2402.14517`) — refuted by
  `Papers.arxiv_2402_14517.refute_theorem_5_2` (and its $0 < |k| \le K_0$ zero-measure sub-claim
  at `main.tex:1018-1025` is refuted by
  `Papers.arxiv_2402_14517.refute_theorem_5_2_small_k_claim`; see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 5.2): Theorem 5.3, Theorem 3.1,
  Theorem 3.2, Corollary 3.1, Corollary 3.2 (each also individually refuted).
- **Lemma 5.2** (`\label{le001}`, `main.tex:918-920`, `arXiv:2402.14517`) — refuted by
  `Papers.arxiv_2402_14517.refute_lemma_5_2` and
  `Papers.arxiv_2402_14517.refute_lemma_5_2_small_h` (with sharp repaired bounds proved in
  `Papers.arxiv_2402_14517.lemma_5_2_case_m_eq_one`,
  `Papers.arxiv_2402_14517.lemma_5_2_repaired_m_eq_two`, and
  `Papers.arxiv_2402_14517.lemma_5_2_repaired_m_eq_two_sharp`; see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Lemma 5.2): Lemma 5.3 and Theorem 5.2
  (each also individually refuted).
- **Lemma 5.3** (`\label{l2}`, `main.tex:926-945`, `arXiv:2402.14517`) — refuted by
  `Papers.arxiv_2402_14517.refute_lemma_5_3` and
  `Papers.arxiv_2402_14517.refute_lemma_5_3_of_pos_bound` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Lemma 5.3): Theorem 5.2 (also individually
  refuted).
- **Theorem 5.3** (`\label{t5}`, `main.tex:1044-1051`, `arXiv:2402.14517`) — refuted by
  `Papers.arxiv_2402_14517.refute_theorem_5_3` (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 5.3): Theorem 3.1, Theorem 3.2,
  Corollary 3.1, Corollary 3.2 (each also individually refuted).

## Module Map

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_14517.lean` | Umbrella module re-exporting all submodules. |
| `Papers/arxiv_2402_14517/Defs.lean` | Core definitions on canonical Mathlib carriers (`EuclideanSpace ℝ (Fin n)`, `AddCircle (2 * Real.pi)`, `Matrix.symplecticGroup`, `MeasureTheory.volume`, `AnalyticOnNhd`), API lemmas, and joint standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`). |
| `Papers/arxiv_2402_14517/NormalForm.lean` | Sound §2, §4, and §5 results: unperturbed normal-form solution, symplecticity of $\Omega$, elliptic rotation matrix and complex eigenvalues $e^{\pm i\theta_j^t}$, $2 \times 2$ homological determinant identity, matrix determinant entry bound, Remark 4.3 recursion (upper bound, repaired lower bound, and lower-step counterexample), small-$t$ asymptotics of $\arctan(t B_j)$, and §5 series convergence. |
| `Papers/arxiv_2402_14517/SublevelRefutations.lean` | Refutations of Lemmas 5.1, 5.2, and 5.3, plus sharp repaired bounds for Lemma 5.2 in orders $m = 1$ and $m = 2$. |
| `Papers/arxiv_2402_14517/MeasureRefutations.lean` | Resonant Hamiltonian model on $[-1, 1]^{n+1}$ satisfying all standing hypotheses, and refutations of Theorems 5.1, 5.2 (including the $0 < |k| \le K_0$ zero-measure sub-claim), and 5.3. |
| `Papers/arxiv_2402_14517/MainRefutations.lean` | Exact resonant symplectic map and refutations of Theorems 3.1 and 3.2 (with $t = 2\pi / N$ chosen before $\varepsilon, s, r$). |
| `Papers/arxiv_2402_14517/CorollaryRefutations.lean` | Fixed ($t_0$- and $\varepsilon$-independent) Poisson-kernel perturbation comparing the continuous-time integrable Hamiltonian flow and symplectic Euler scheme, refuting Corollaries 3.1 and 3.2 (plus auxiliary `corollary_3_2_sign_error`). |

## Source & Attribution

- **Title**: *The elliptical invariant tori of nearly integrable Hamiltonian system through symplectic algorithms*
- **Author(s)**: Zaijiu Shang, Yang Xu
- **Copyright**: Copyright © 2024 Zaijiu Shang, Yang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14517 (`arXiv:2402.14517`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source of Zaijiu Shang and Yang Xu,
*The elliptical invariant tori of nearly integrable Hamiltonian system through symplectic
algorithms* (`arXiv:2402.14517`, `main.tex`). Every refutation
and repair below is machine-verified under standard Lean axioms in `Papers/arxiv_2402_14517/`,
and joint satisfiability of the standing hypotheses is verified by
`Papers.arxiv_2402_14517.standing_hypotheses_nonvacuous`.

### 1. Continuous-Time vs. Affine Rüssmann Non-Degeneracy (Theorems 3.1, 3.2, 5.1, 5.2, 5.3; Corollaries 3.1, 3.2)

- **Locations**:
  - Theorem 3.1 (`\label{t01}`, `main.tex:365-367`)
  - Theorem 3.2 (`\label{t02}`, `main.tex:369-383`)
  - Corollary 3.1 (`\label{co1}`, `main.tex:386-413`)
  - Corollary 3.2 (`\label{co2}`, `main.tex:414-424`)
  - Theorem 5.1 (`\label{t1}`, `main.tex:782-800`, and rank claim at `main.tex:828`)
  - Theorem 5.2 (`\label{t2}`, `main.tex:887-902`)
  - Theorem 5.3 (`\label{t5}`, `main.tex:1044-1051`)
- **Discrepancy**: Remark 2.1 (`\label{re03}`, `main.tex:303-325`) defines Rüssmann's
  non-degeneracy condition for $\omega = h'$ as the linear (continuous-time) condition
  $\langle \omega(\xi), y \rangle \not\equiv 0$ for all $y \in \mathbb{R}^n \setminus \{0\}$,
  equivalently $\mathrm{rank}\{\partial_\xi^i \omega(\xi) : |i| \le \bar{n}\} = n$ and
  $\min_{\xi \in V} \max_{0 \le v \le \bar{n}} |D^v \langle k, \omega(\xi) \rangle| \ge \beta |k|$
  (eq. (2.6)). In the proof of Theorem 5.1 (`main.tex:828`), this is asserted to imply that the
  augmented discrete-time map $\widetilde{\omega}(\xi, \xi') = (\omega(\xi), -2\pi/t)$ satisfies
  $\mathrm{rank}\{\partial^i \widetilde{\omega} : |i| \le \bar{n} + 1\} = n + 1$. That
  implication fails whenever $\omega(V)$ lies in an affine hyperplane not passing through the
  origin (discrete-time symplectic mappings require affine Rüssmann non-degeneracy,
  $\mathrm{rank}\{\partial_\xi^i \omega(\xi) : 1 \le |i| \le \bar{n}\} = n$).
- **Counterexamples**: On $V = [-1, 1]^{n+1}$ ($n \ge 0$), $W = [-1, 1]^{m+1}$ ($m \ge 0$), with
  the entire Hamiltonian $h(y) = y_0 + \frac{1}{2} \sum_{j=1}^n y_j^2$ and frequency map
  $\omega(\xi) = (1, \xi_1, \dots, \xi_n)$ (which satisfies analyticity, linear Rüssmann
  non-degeneracy with $\bar{n} = 1$ and $\beta = \frac{1}{4(n+1)}$, and Lipschitz condition
  (2.3) with $\Theta = 1$), together with diagonal elliptic frequencies
  $\theta_j^t = \arctan(t(j+1))$ satisfying the elliptic non-resonance condition (2.2) for all
  $0 < t < \frac{1}{m+1}$:
  1. **Theorems 5.1 and 5.3**: For arbitrarily small $t = 2\pi / N$ ($N \in \mathbb{N}_{>0}$) and
     unperturbed $\omega_v = \omega$, choosing $k = (N, 0, \dots, 0)$ and $l = 1$ gives
     $\langle k, t\omega_v(\xi) \rangle - 2\pi l = 0$ identically on $V$, so $\bar{V} = \emptyset$
     and $V_\gamma = \emptyset$, hence $|V \setminus \bar{V}| = |V \setminus V_\gamma| = 2^{n+1} > 0$
     for every $\gamma > 0$. Formalized in `Papers.arxiv_2402_14517.refute_theorem_5_1` and
     `Papers.arxiv_2402_14517.refute_theorem_5_3`.
  2. **Theorem 5.2**: For arbitrarily large $N \ge 10$, the intermediate value theorem yields an
     arbitrarily small step size $t \in (0, 3\pi/N)$ satisfying $N t - \arctan(t) - 2\pi = 0$
     alongside (2.2). Choosing $k = (N, 0, \dots, 0)$, $l = 1$, and $j = 0$ gives
     $\langle k, t\omega_v(\xi) \rangle - \theta_0^{t,v} - 2\pi l = 0$ identically on $V$, so
     $\bar{\bar{V}} = \emptyset$ and $|V \setminus \bar{\bar{V}}| = 2^{n+1} > 0$ for every
     $\gamma > 0$. Formalized in `Papers.arxiv_2402_14517.refute_theorem_5_2`.
  3. **Theorems 3.1 and 3.2**: Choosing a resonant step $t = 2\pi / N \in (0, \min(t_0, \frac{1}{m+1}))$
     *before* $\varepsilon, s, r$, for every $\varepsilon > 0$ adding the arbitrarily small entire
     $2\pi$-periodic perturbation $P(x, u, \hat{y}, \hat{v}) = \delta \sin(N x_0)$ yields the
     exact implicit symplectic map (1.1) with iterates $x_0^{(k)} = x_0 + 2\pi k / N$ and
     $y_0^{(k)} = y_0 - 2\pi \delta k \cos(N x_0)$. Every orbit starting at a point with
     $\cos(N x_0) \neq 0$ drifts linearly to infinity, so no compact invariant torus meeting
     $\{\cos(N x_0) \neq 0\}$ (in particular, no conjugacy $\Psi$ close to the identity to a
     normal form preserving $\mathbb{T}_\xi$) exists. Formalized in
     `Papers.arxiv_2402_14517.refute_theorem_3_1` and
     `Papers.arxiv_2402_14517.refute_theorem_3_2`.
  4. **Corollary 3.1**: Fixing a single $t_0$- and $\varepsilon$-independent real-analytic
     $2\pi$-periodic perturbation $H_1(x, u, y, v) = g_\rho(x_0) := \frac{\rho \sin x_0}{1 - 2\rho\cos x_0 + \rho^2}$
     with $\rho = \frac{1}{2} e^{-s}$ (which is complex-analytic and uniformly bounded on the
     strip $T_s$ with $|H_1| \le 2$ and $|\partial_{x_0} H_1| \le 2$), the continuous flow (1.3)
     of $H_\varepsilon = H_0 + \varepsilon H_1$ preserves a full foliation of compact deformed
     invariant tori (`Papers.arxiv_2402_14517.poissonFlow_preserves_deformedTorus`). Yet for
     every $t_0 > 0$, at a resonant step $t = 2\pi / N \in (0, \min(t_0, \frac{1}{m+1}))$ and
     **every** $\varepsilon > 0$, the compatible symplectic Euler difference scheme (1.4)
     ($s = 1, P_1 \equiv 0$) satisfies
     $y_0^{(kN)} = y_0^{(0)} - k \cdot \frac{2\pi \varepsilon N \rho^N}{(1 - \rho^N)^2} \to -\infty$
     at $x_0 = 0$ (via $\sum_{j=0}^{N-1} g_\rho'(2\pi j / N) = \frac{N^2 \rho^N}{(1 - \rho^N)^2}$),
     destroying every compact invariant set meeting $\{x_0 = 0\}$. Formalized in
     `Papers.arxiv_2402_14517.refute_corollary_3_1`.
  5. **Corollary 3.2**: On the same fixed resonant system, for every $t_0 > 0$ there exist
     distinct arbitrarily small step sizes $t_2 < t_1 \in (0, \min(t_0, \frac{1}{m+1}))$ (both
     satisfying (2.2)) for which $V_{\gamma, t_1} \cap V_{\gamma, t_2} = \emptyset$ and
     $|V \setminus (V_{\gamma, t_1} \cap V_{\gamma, t_2})| = 2^{n+1} \not\to 0$ as
     $\gamma \to 0^+$, and neither symplectic Euler scheme admits a compact invariant set meeting
     $\{x_0 = 0\}$ for any $\varepsilon > 0$. Formalized in
     `Papers.arxiv_2402_14517.refute_corollary_3_2`.

### 2. Negative Right-Hand Sides in Corollary 3.2

- **Location**: Corollary 3.2 (`\label{co2}`, `main.tex:414-424`, and `main.tex:1095-1099`).
- **Discrepancy**: Independently of the irreparable empty-intersection failure in §1.5, the stated
  bounds $|\Psi_{\epsilon, t_1} - \Psi_{\epsilon, t_2}| \le c(t_1^{s/4} - t_2^{s/4})$ and
  $|\omega_{\epsilon, t_1} - \omega_{\epsilon, t_2}| \le c(t_1^{s/2} - t_2^{s/2})$ omit absolute
  values around the right-hand differences (and give no proof beyond "its proof is obvious"). For
  any $c > 0$, $s > 0$, and $0 < t_1 < t_2$, both right-hand sides are strictly negative and
  therefore cannot upper-bound nonnegative norms.
- **Formalization**: `Papers.arxiv_2402_14517.corollary_3_2_sign_error` (auxiliary remark
  accompanying the primary refutation `Papers.arxiv_2402_14517.refute_corollary_3_2`).

### 3. Omitted $(u_0 + 1)$-st Derivative in Lemma 5.1

- **Location**: Lemma 5.1 (`\label{l1}`, `main.tex:805-818`).
- **Discrepancy**: When quoting Lemma 4.9 of Ding and Shang (2018) (originating from Rüssmann
  (2001), Theorem 17.1), `main.tex:815` writes $\max_{0 < v \le u_0} |D^v g|_{\mathcal{B}}$
  instead of $\max_{0 < v \le u_0 + 1} |D^v g|_{\mathcal{B}}$ (even though `main.tex:809` assumes
  $g \in C^{u_0 + 1}$ and `main.tex:836` later applies it with $0 < v \le \bar{n} + 2$).
- **Counterexample**: For $n = 2$, $u_0 = 2$, $K = [0, 1]^2$, $\theta = 1$, $\beta = 1$, and
  $g_\delta(y_0, y_1) = 8 \delta^2 (\cos(y_0/\delta) + \cos(y_1/\delta) + \cos((y_0+y_1)/\delta))$,
  we have $g_\delta \in C^\infty$, $\|D^2 g_\delta(y)\| \ge 1$ everywhere, and uniform bounds
  $\|D^1 g_\delta\| \le 32$ and $\|D^2 g_\delta\| \le 48$ independent of $\delta \in (0, 1]$,
  while $|g_\delta(y)| \le 24\delta^2$ on all of $K$. For $\epsilon = 10^{-12} < \frac{1}{6}$ and
  $\delta = 10^{-7}$, $\{y \in K : |g_\delta(y)| \le \epsilon\} = K$ has measure $1$, strictly
  exceeding the right-hand side of `main.tex:815`.
- **Formalization**: `Papers.arxiv_2402_14517.refute_lemma_5_1`.

### 4. Sublevel-Set Constant in Lemma 5.2

- **Location**: Lemma 5.2 (`\label{le001}`, `main.tex:918-922`).
- **Discrepancy**: The lemma asserts $\mathrm{meas}(\{x \in I : |g(x)| < h\}) \le 2 (m! h / d)^{1/m}$
  whenever $|g^{(m)}(x)| \ge d > 0$ on an interval $I \subset \mathbb{R}$. The proof at
  `main.tex:922` assumes $I_h$ has at most one connected component and applies Cauchy's complex
  derivative inequality on a real interval. For $m = 2$, $d = 2$, any $h > 0$,
  $I = (-2\sqrt{h}, 2\sqrt{h})$, and $g(x) = x^2 - h/2$, we have $g''(x) = 2 \ge d$, yet
  $I_h = (-\sqrt{3h/2}, \sqrt{3h/2})$ has measure $2\sqrt{3h/2} = \sqrt{6h} > 2\sqrt{h} = 2(2! h / 2)^{1/2}$.
- **Formalization & Sharp Repairs**:
  - Disproofs: `Papers.arxiv_2402_14517.refute_lemma_5_2` and
    `Papers.arxiv_2402_14517.refute_lemma_5_2_small_h`.
  - Sharp repair for $m = 1$ (constant $2$ holds): `Papers.arxiv_2402_14517.lemma_5_2_case_m_eq_one`.
  - Sharp repair for $m = 2$ (sharp constant $4\sqrt{h/d} = 2\sqrt{2}(2!h/d)^{1/2}$ with equality
    witness): `Papers.arxiv_2402_14517.lemma_5_2_repaired_m_eq_two` and
    `Papers.arxiv_2402_14517.lemma_5_2_repaired_m_eq_two_sharp`.

### 5. Missing $t$-Scaling on $\theta_j^t$ in Lemma 5.3

- **Location**: Lemma 5.3 (`\label{l2}`, `main.tex:926-945`).
- **Discrepancy**: For $M(\xi) = \langle k, t\omega(\xi) \rangle I_N + \mathrm{diag}(\theta_1^t(\xi), \dots, \theta_N^t(\xi)) + P_t(\xi)$
  with $0 < t < 1$, Lemma 5.3 requires only $\|\theta_j^t\|_{C^L} \le \sigma$ with $\sigma > 0$
  independent of $t$ (rather than $O(t)$), while asserting $L, K_0, c$ independent of $t$. For
  $n = 1, N = 1$, $\Sigma = [1, 2]$, Kolmogorov-nondegenerate $\omega(\xi) = \xi$, $P_t \equiv 0$,
  and any $L, K_0 > 0, \sigma > 0, c \in \mathbb{R}$, taking $k = K_0 + 1$,
  $t = \min(\frac{1}{2}, \frac{\sigma}{4(K_0 + 1)}) \in (0, 1)$, and $\theta_0^t(\xi) = -k t \xi$
  satisfies $\|\theta_0^t\|_{C^L(\Sigma)} \le \sigma$ yet makes $M(\xi) \equiv 0$ on $\Sigma$,
  so $\mathrm{meas}(R_k^t(\alpha)) = 1$ for every $\alpha > 0$.
- **Formalization**: `Papers.arxiv_2402_14517.refute_lemma_5_3` and
  `Papers.arxiv_2402_14517.refute_lemma_5_3_of_pos_bound`.

### 6. Additional Proof-Step Discrepancies Noted in Sections 4–5

- **Theorem 5.2, $0 < |k| \le K_0$ zero-measure step (`main.tex:1018-1025`)**: The proof deduces
  $|V \setminus \bar{\bar{V}}''| = 0$ from $|R''_{k,v,l,j}| = 0$ (where $R''$ is the zero locus).
  Even for $\omega(\xi) = \xi$ on $[1, 2]$, $k = 1, l = 0, t = 1, \theta = 3/2$, the zero set
  $\{3/2\}$ has measure $0$, whereas $\{\xi \in [1, 2] : |\xi - 3/2| < \gamma\}$ has measure
  $2\gamma > 0$ for $0 < \gamma < 1/2$. Formalized in
  `Papers.arxiv_2402_14517.refute_theorem_5_2_small_k_claim`.
- **Remark 4.3 (`\label{re10}`, `main.tex:745-747`)**: The lower-bound step writes
  $2 - \sum_{i=0}^v 2^{-i} \ge 1/2$ for all $v \ge 1$, whereas for $v = 2$ this equals
  $1/4 < 1/2$ (`Papers.arxiv_2402_14517.remark_4_3_lower_step_counterexample`). Under the
  sharper hypothesis $c \epsilon_v \le 2^{-(v+2)}$, the intended bound
  $|B_t^v| \ge \frac{1}{2} |B_t^0|$ does hold (`Papers.arxiv_2402_14517.kam_B_lower_bound_repaired`).
