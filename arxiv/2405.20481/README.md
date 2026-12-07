# Formalization of `arXiv:2405.20481`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the randomized Euler scheme for SDEs with integral-form drift*
- **Author(s)**: Paweł Przybyłowicz, Michał Sobieraj
- **Copyright**: Copyright © 2025 Paweł Przybyłowicz, Michał Sobieraj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20481 (`arXiv:2405.20481v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization proves all mathematical results of Paweł Przybyłowicz and Michał Sobieraj,
*On the randomized Euler scheme for SDEs with integral-form drift* (`arXiv:2405.20481`), under
**standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and
no external axiomatized theorems.

All paper-specific declarations live in `namespace Papers.arxiv_2405_20481`, built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (including multidimensional Euler–Maruyama
convergence and ODE strong $O(n^{-1})$ Euler bounds proved directly under standard Lean axioms in
`PaperLib.Probability.StochasticDifferentialEquation.MultidimEuler`).

### Non-Theorem Sections & Figures

- **Section 3 (Connection with gradient descent algorithms)**: Formalizes the algebraic identity
  between the Perturbed Stochastic Gradient Descent (PSGD) update and the randomized Euler step
  (`psgdStep_eq_randomizedEulerStep` in `Scheme.lean`).
- **Section 5 (Numerical experiments, Figures 1–15, CUDA C Listings 1–2)** and **Section 6
  (Conclusions)**: Empirical GPU Monte Carlo simulations, optimizer comparison plots
  (`figure_1.png`–`figure_15.png`), CUDA C code listings, and discussion of open future directions
  (such as error lower bounds and Multilevel Monte Carlo); no mathematical theorems or proofs
  depend on these figures or listings.

## Module Map

### Paper Modules (`Papers/arxiv_2405_20481/`)

- `Papers/arxiv_2405_20481.lean`: Top-level re-export of all paper modules.
- `Papers/arxiv_2405_20481/Defs.lean`: $L^p$ norm `LpNorm`, integral-form drift `driftOf`,
  coefficient classes `InClassA`, `InClassA1`, `InClassA2`, `InLip`, `InLipBounded`, `InClassF`,
  `InClassFBounded`, `InClassF0`, `InClassF01`, `InClassF02`, **Fact 1 (i–iv)**
  (`fact_basic_properties_i`–`iv`), two-variable asymptotic relations and informational cost bounds
  (`standardEulerCost_isTheta`, `randomizedEulerCost_isTheta`), `RandomizationSetup`, and the
  enlarged filtration `enlargedFiltration`.
- `Papers/arxiv_2405_20481/DriftApproximation.lean`: Discrete BDG-based Monte Carlo $L^p$ error
  estimates for i.i.d. sums (`integral_rpow_norm_iid_mean_sub_le`), fixed-point and
  independent-state drift approximation bounds (`monteCarlo_fixed_x_LpNorm_bound`,
  `drift_mc_LpNorm_bound_of_indep`), and moment bounds for $H(\xi, X)$ when $\xi \perp X$
  (`LpNorm_H_comp_of_indep`, `integral_rpow_norm_H_comp_of_indep`).
- `Papers/arxiv_2405_20481/Scheme.lean`: Discrete and continuous randomized Euler schemes
  (`randomizedEulerGrid`, `randomizedEulerCont`), mesh agreement (`randomizedEulerCont_mesh`),
  zero-diffusion and subclass $\mathcal{A}_1/\mathcal{A}_2$ specializations, PSGD identification
  (`psgdStep_eq_randomizedEulerStep`), measurability and independence properties, **Fact 2**
  (`fact_finite_alg`), and **Lemma 3** (`lem_a_diff`).
- `Papers/arxiv_2405_20481/RandomizedError.lean`: Gronwall-based uniform $L^p$ moment bounds for
  the continuous randomized Euler scheme (**Lemma 1**: `lemma_finite_val` over `InClassFBounded`
  and `lemma_finite_val_zero_diff` over `InClassF0`) and $O(M^{-1/2})$ comparison with the standard
  Euler–Maruyama scheme (**Lemma 2**: `lemma_error` over `InClassFBounded` and
  `lemma_error_zero_diff` over `InClassF0`).
- `Papers/arxiv_2405_20481/MainTheorem.lean`: **Theorem 1** (`thm_upper_bound_E1`,
  `thm_upper_bound_E2`, `thm_upper_bound_E3`, `thm_upper_bound_E4`, and combined
  `thm_upper_bound`).
- `Papers/arxiv_2405_20481/Counterexamples.lean`: Genuine Wiener $\times$ Rademacher witness
  (`exists_randomizationSetup_witness`) and counterexamples showing that uniform constants fail
  without $\|b(0)\| \le K$ for **Lemma 1** (`counterexample_lemma_finite_val_unbounded_b0`),
  **Lemma 2** (`counterexample_lemma_error_unbounded_b0`), and **Theorem 1 (E4)**
  (`counterexample_thm_E4_unbounded_b0`).

### Supporting General Theory (`PaperLib/`)

- `PaperLib/Probability/StochasticDifferentialEquation/MultidimEuler/Basic.lean`: Integral
  Gronwall inequality, vector-valued Itô and simple-gain stochastic integrals with BDG bounds, and
  discrete/continuous matrix-diffusion multidimensional Euler–Maruyama schemes.
- `PaperLib/Probability/StochasticDifferentialEquation/MultidimEuler/MomentBounds.lean`:
  Uniform $L^p$ moment and increment bounds for the matrix-diffusion multidimensional
  Euler–Maruyama scheme and multidimensional Itô SDE solutions.
- `PaperLib/Probability/StochasticDifferentialEquation/MultidimEuler/Convergence.lean`: Strong
  $L^p$ convergence of the matrix-diffusion multidimensional Euler–Maruyama scheme
  (`multidimEuler_strong_lp_bound`, `multidimEuler_strong_lp_grid_bound`, corresponding to
  Kloeden–Platen Theorem 10.2.2) and $O(n^{-1})$ convergence in the deterministic zero-diffusion
  ODE regime (`multidimEuler_ode_lp_bound`, `multidimEuler_ode_lp_grid_bound`).

## Statement Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2405_20481`) | Notes |
|---|---|---|
| Fact 1 (i)–(iv) (`main.tex:924-950`) | `fact_basic_properties_i`, `_i_comp`, `_ii`, `_iii`, `_iv` | Verbatim |
| Cost $\Theta(n)$ / $\Theta(nM)$ (`main.tex:517, 555`) | `standardEulerCost_isTheta`, `randomizedEulerCost_isTheta` | Verbatim |
| PSGD equation (4) (`main.tex:486-494`) | `psgdStep_eq_randomizedEulerStep` | Verbatim |
| Fact 2 (`main.tex:952-974`) | `fact_finite_alg` | Verbatim |
| Lemma 3 (`main.tex:976-1064`) | `lem_a_diff` | Verbatim |
| Lemma 1 (`main.tex:544-550, 1066-1128`) | `lemma_finite_val`, `lemma_finite_val_zero_diff`; `counterexample_lemma_finite_val_unbounded_b0` | Repaired with $\|b(0)\| \le K$ (see Formalization Notes) |
| Lemma 2 (`main.tex:591-669`) | `lemma_error`, `lemma_error_zero_diff`; `counterexample_lemma_error_unbounded_b0` | Repaired with $\|b(0)\| \le K$ (see Formalization Notes) |
| Theorem 1 (E1) (`main.tex:569-572`) | `thm_upper_bound_E1` | Verbatim |
| Theorem 1 (E2) (`main.tex:573-576`) | `thm_upper_bound_E2` | Verbatim |
| Theorem 1 (E3) (`main.tex:577-580`) | `thm_upper_bound_E3` | Verbatim |
| Theorem 1 (E4) (`main.tex:581-585, 670-681`) | `thm_upper_bound_E4`; `counterexample_thm_E4_unbounded_b0` | Repaired with $\|b(0)\| \le K$ (see Formalization Notes) |
| Theorem 1 (combined) (`main.tex:561-587`) | `thm_upper_bound` | Combines (E1)–(E4) |

## Formalization Notes

### 1. Uniform Origin Bound $\|b(0)\| \le K$ in $\mathrm{Lip}(K)$ (`main.tex:349-353`, `arXiv:2405.20481`)

In Section 2 (`main.tex:349-353`), the diffusion class $\mathrm{Lip}(K)$ is defined solely by
the global Lipschitz condition

$$\|b(x) - b(y)\| \le K \|x - y\| \qquad \text{for all } x, y \in \mathbb{R}^d,$$

without bounding $\|b(0)\|$ uniformly by $K$. Consequently, every constant matrix $b \equiv c I$
belongs to $\mathrm{Lip}(K)$ for every $K \ge 0$, with arbitrarily large norm $\|b(0)\| = \|c I\|$.

In the proof of **Lemma 1** (`main.tex:1110`), the linear-growth constant $C_2$ from **Fact 1 (iv)**
(`main.tex:946`, $\|b(x)\| \le \max\{\|b(0)\|, K\}(1 + \|x\|)$) depends on $\|b(0)\|$ and is therefore
not uniform over $\mathcal{F}(L, K, p)$. Without a uniform bound on $\|b(0)\|$, the following three
compiled claims asserting a constant $C \in [0, +\infty)$ depending only on $\eta, T$ and the class
parameters $(L, K, p)$ do not hold as stated:

1. **Lemma 1** (`main.tex:544-550`, `arXiv:2405.20481`):
   $\sup_{0 \le t \le T} \mathbb{E}\|\tilde{X}_{n,M}^{RE}(t)\|^p \le C$ for all
   $(H, b) \in \mathcal{F}(L, K, p)$ and $n, M \in \mathbb{N}$.
   - Counterexample: taking $H \equiv 0$, $\eta = 0$, and constant diffusion $b(x) = c \in \mathbb{R}$
     gives $\mathbb{E}\|\tilde{X}_{n,M}^{RE}(T)\|^2 = c^2 T$, which is unbounded as $|c| \to \infty$
     while $b \in \mathrm{Lip}(0) \subseteq \mathrm{Lip}(K)$.
   - Formalized under standard Lean axioms in
     `Papers.arxiv_2405_20481.counterexample_lemma_finite_val_unbounded_b0`
     (`Papers/arxiv_2405_20481/Counterexamples.lean`).

2. **Lemma 2** (`main.tex:591-597`, `arXiv:2405.20481`):
   $\|X_n^E(T) - X_{n,M}^{RE}(T)\|_p \le C M^{-1/2}$ for all $(H, b) \in \mathcal{F}(L, K, p)$ and
   $n, M \in \mathbb{N}$.
   - Counterexample: with a symmetric Rademacher-valued drift kernel $H(t, x) = t x$
     ($\mathbb{E}[H(\xi, x)] = 0$, $L \equiv 1$, $K \ge 0$), constant diffusion $b(x) = c$,
     $n = 2$, $M = 1$, $T = 1$, and $\eta = 0$, the exact Euler–Maruyama iterate at $t_2 = 1$ is
     $X_2^E(1) = c W(1)$ whereas the randomized Euler iterate is
     $X_{2,1}^{RE}(1) = c W(1) + \frac{1}{2} \xi_1^2 \cdot c W(\tfrac{1}{2})$, so
     $\|X_2^E(1) - X_{2,1}^{RE}(1)\|_2 = \frac{|c|}{2\sqrt{2}}$, which is unbounded as
     $|c| \to \infty$.
   - Formalized under standard Lean axioms in
     `Papers.arxiv_2405_20481.counterexample_lemma_error_unbounded_b0`
     (`Papers/arxiv_2405_20481/Counterexamples.lean`).

3. **Theorem 1 (E4)** (`main.tex:581-585`, `arXiv:2405.20481`):
   $\|X(T) - X_{n,M}^{RE}(T)\|_p \le C (n^{-1/2} + M^{-1/2})$ for all
   $(H, b) \in \mathcal{F}(L, K, p)$ and $n, M \in \mathbb{N}$.
   - Counterexample: in the same construction ($H(t, x) = t x$, $a \equiv 0$, $b(x) = c$, $\eta = 0$),
     the exact SDE solution is $X(t) = c W(t)$, which agrees with $X_2^E(1)$ at $t = 1$, so
     $\|X(1) - X_{2,1}^{RE}(1)\|_2 = \frac{|c|}{2\sqrt{2}}$ is likewise unbounded as $|c| \to \infty$.
   - Formalized under standard Lean axioms in
     `Papers.arxiv_2405_20481.counterexample_thm_E4_unbounded_b0`
     (`Papers/arxiv_2405_20481/Counterexamples.lean`).

Non-vacuity of the underlying probability space, Brownian motion, and independent randomization
array used in these counterexamples is certified by
`Papers.arxiv_2405_20481.exists_randomizationSetup_witness`.

**Repair**: Adding the standard origin bound `(B1): ‖b(0)‖ ≤ K` to $\mathrm{Lip}(K)$ (formalized as
`Papers.arxiv_2405_20481.InLipBounded` and `Papers.arxiv_2405_20481.InClassFBounded`) yields
the uniform linear-growth bound $\|b(x)\| \le K(1 + \|x\|)$ and completely restores **Lemma 1**
(`Papers.arxiv_2405_20481.lemma_finite_val`), **Lemma 2**
(`Papers.arxiv_2405_20481.lemma_error`), and **Theorem 1 (E4)**
(`Papers.arxiv_2405_20481.thm_upper_bound_E4`). All remaining claims — **Fact 1 (i–iv)**,
**Fact 2**, **Lemma 3**, and **Theorem 1 (E1)–(E3)** (where $b \equiv 0$ automatically satisfies
$\|b(0)\| = 0 \le K$) — hold verbatim without adding `(B1)` and are proved directly over the
original classes.

### 2. Minor Notational Abbreviations

- In `main.tex:340, 387, 579` (`arXiv:2405.20481`), the subclasses $\mathcal{A}_2(L, K, p)$ and
  $\mathcal{F}_0^2(L, K, p)$ are abbreviated as $\mathcal{A}_2(L, p)$ and $\mathcal{F}_0^2(L, p)$,
  even though `main.tex:342` defines $\mathcal{A}_2(L, K, p) \subseteq \mathcal{A}(L, K, p)$ with
  the parameter $K$ still entering the origin bound $\int \|H(t, 0)\|^p\,\mu(\mathrm{d}t) \le K$
  and the uniform constant in **Theorem 1 (E3)**. The formalization keeps $K$ explicit in
  `InClassA2` and `InClassF02`.
- In `main.tex:546` (`arXiv:2405.20481`), $\mathcal{F}(L, K, P)$ denotes $\mathcal{F}(L, K, p)$.
- In `main.tex:1052` (`arXiv:2405.20481`), the displayed bound $\|L\|_p \|x\|^p$ at the end of the
  chain of inequalities stands for $\|L\|_p \|x\|$ (as used immediately afterward at `main.tex:1057`).
