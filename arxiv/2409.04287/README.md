# Formalization of `arXiv:2409.04287v2` (`Papers.arxiv_2409_04287`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record six mathematical discrepancies between the compiled text of Dinh Van Duong and Tuan Anh Dao, *Sharp higher-order $L^2$-asymptotic expansion of solutions to $\sigma$-evolution equations with different damping types* (`arXiv:2409.04287v2`, `main.tex`), and what holds mathematically under the paper's standing assumptions. All counterexamples below compile in Lean 4 on genuine `BesselPotentialSpace` / `EuclideanSpace` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. High-frequency profile bounds (Lemma 3.6) for $\mathcal{A}_0^k, \mathcal{A}_1^k$ require $\sigma_1 > 0$

- **Source location**: `arXiv:2409.04287v2`, `main.tex`, Lemma 3.6 (lines 593–602; proof lines 604–625), where the hypothesis states $0 \le \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$.
- **Mathematical issue**: While the $\mathcal{B}_0^k, \mathcal{B}_1^k$ estimates hold for all $0 \le \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$ (and Lemma 3.6 is only invoked for $\mathcal{A}_0^k, \mathcal{A}_1^k$ in Theorem 2.1 when $\sigma_1 > 0$), the $\mathcal{A}_0^k, \mathcal{A}_1^k$ estimates fail at $\sigma_1 = 0$ once $k \ge 1$ because $e^{\lambda_2^0(r, a, b) t}$ reduces to $e^{-t}$ without high-frequency spatial decay, while differentiation in $a$ introduces unbounded polynomial factors $r^{2(\sigma_2 - \sigma_1)}$.
- **Verified counterexamples**:
  - `lemma2_6_A0_sigma1_zero_unbounded` in [ExplicitProfiles.lean](Papers/arxiv_2409_04287/ExplicitProfiles.lean): for any $n \ge 1$, $\sigma \ge 1$, $s \ge 0$, $\sigma_2 \in \mathbb{R}$ at $\sigma_1 = 0, k = 1, t = 1$, $|\xi|^s |\mathcal{A}_0^1(1, |\xi|)| \chi_{\mathrm{H}}(|\xi|)$ is not essentially bounded on $\mathbb{R}^n$ (growing like $|\xi|^{s + 2\sigma} e^{-1}$).
  - `lemma2_6_A1_sigma1_zero_unbounded`, `lemma2_6_A1_sigma1_zero_two_unbounded`, and `lemma2_6_A1_sigma1_zero_s0_unbounded` in [ExplicitProfiles.lean](Papers/arxiv_2409_04287/ExplicitProfiles.lean): at $\sigma_1 = 0, t = 1$, $|\xi| |\mathcal{A}_1^1(1, |\xi|)| \chi_{\mathrm{H}}(|\xi|)$ ($s = 1$) and $|\xi|^s |\mathcal{A}_1^2(1, |\xi|)| \chi_{\mathrm{H}}(|\xi|)$ ($s \ge 0$, including $s = 0$ at $\sigma = 1, \sigma_2 = 1$) are not essentially bounded on $\mathbb{R}^n$.
- **Formalized sharp resolution**: `lemma2_6_A0` and `lemma2_6_A1` in [ProfileHighFreq.lean](Papers/arxiv_2409_04287/ProfileHighFreq.lean) are proved with $0 < \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$, while `lemma2_6_B0` and `lemma2_6_B1` hold for $0 \le \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$.

### 2. Origin exponential sum in Lemma 3.3 (equations (27) and (29)) at $(j, m) = (0, 0)$ requires $h = 0$

- **Source location**: `arXiv:2409.04287v2`, `main.tex`, Lemma 3.3 (lines 446–462; equations (27) on line 458 and (29) on line 460), which writes $\sum_{h=1}^{j+m} C^*_h (|\xi|^{2(\sigma - \sigma_1)} t)^h$ and $\sum_{h=1}^{j+m} C^*_h (|\xi|^{2\sigma_1} t)^h$ for all $j, m \ge 0$.
- **Mathematical issue**: When $(j, m) = (0, 0)$, the empty sum $\sum_{h=1}^{0}$ evaluates to $0$, whereas $\partial_a^0 \partial_b^0 e^{\lambda_1^0 t}\big|_{(0,0)} = e^{-|\xi|^{2(\sigma-\sigma_1)} t} > 0$ and $\partial_a^0 \partial_b^0 e^{\lambda_2^0 t}\big|_{(0,0)} = e^{-|\xi|^{2\sigma_1} t} > 0$ (corresponding to the $h = 0$ constant term $C^*_0 = 1$). Proposition 3.1 later uses the correct summation range $0 \le h \le j + m$.
- **Counterexample**: `lemma2_3_zero_zero_errata_counterexample` in [LowFreqEstimates.lean](Papers/arxiv_2409_04287/LowFreqEstimates.lean) proves explicitly at $(j, m) = (0, 0)$, $\sigma = 1$, $\sigma_1 = 1/4$, $\sigma_2 = 3/4$, $r = \varepsilon^*(1, 1/4, 3/4)$, and $t = 1$ that both origin derivatives are strictly nonzero while any sum over $h \in [1, 0]$ vanishes identically.
- **Formalized sharp resolution**: `lemma2_3_exp_charRoot1_zero` and `lemma2_3_exp_charRoot2_zero` formalize the $0 \le h \le j + m$ range for all $j, m \in \mathbb{N}$, while `lemma2_3_exp_charRoot1_zero_pos` and `lemma2_3_exp_charRoot2_zero_pos` prove the paper's exact $\sum_{h=1}^{j+m}$ formula whenever $1 \le j + m$.

### 3. Lower bounds in Theorems 2.1 and 2.2 (equations (8) and (11)) hold for large times $t \ge T_0$, not for all $t \ge 1$

- **Source location**: `arXiv:2409.04287v2`, `main.tex`, Theorems 2.1 and 2.2 (equation (8) on line 228 with $t \ge 1$ on line 230, and equation (11) on line 276 with $t \ge 1$ on line 278), where the lower inequalities are stated for all $t \ge 1$ even though Section 3.4 only derives a positive lower bound from Lemma 3.8 as $t \to \infty$.
- **Mathematical issue**: For any fixed initial data $(u_0, u_1) \in \mathcal{D}_s$ with $P_1 \ne 0$, the leading asymptotic term $\mathcal{J}_1(t)$ behaves like $c |P_1| t^{-\gamma}$ while the remainder terms $\mathcal{J}_2, \mathcal{J}_3, \mathcal{J}_4$ are $o(t^{-\gamma})$ as $t \to \infty$, yielding $C_1(u_0, u_1) (1 + t)^{-\gamma}$ only for $t \ge T_0(u_0, u_1) \ge 1$. At $t = 1$ (already at $k = 0$), non-zero Schwartz data $(u_0, u_1) \in \mathcal{D}_0$ with $P_1 = 1 \ne 0$ can match the fundamental solution profiles at $t = 1$ so closely that the $L^2$ residual vanishes identically at $t = 1$.
- **Verified counterexamples**:
  - `lowerEs2_1_t1_zero_residual`, `lowerEs2_1_t1_counterexample_concrete`, and `lowerEs2_1_t1_counterexample` in [LowerBoundCounterexamples.lean](Papers/arxiv_2409_04287/LowerBoundCounterexamples.lean) construct Schwartz data at $(n, \sigma, \sigma_1, \sigma_2, k, s) = (5, 4, 1, 3, 0, 0)$ with $P_1 = 1 \ne 0$ whose `errorFourierA` vanishes almost everywhere at $t = 1$.
  - `lowerEs2_2_t1_zero_residual`, `lowerEs2_2_t1_counterexample_concrete`, and `lowerEs2_2_t1_counterexample` in [LowerBoundCounterexamples.lean](Papers/arxiv_2409_04287/LowerBoundCounterexamples.lean) construct Schwartz data at $(n, \sigma, \sigma_1, \sigma_2, k, s) = (1, 1, 0, 1, 0, 0)$ with $P_1 = 1 \ne 0$ whose `errorFourierB` vanishes almost everywhere at $t = 1$.
- **Formalized sharp resolution**: `theorem2_1_lower`, `theorem2_2_lower_of_pos_lt`, and `theorem2_2_lower_of_sum_ne_zero` prove `∃ T₀ ≥ 1, ∃ C₁ > 0, ∀ t ≥ T₀, ...`.

### 4. Lower bound in Theorem 2.2 (equation (11), $\sigma_1 = 0$) requires $P_0 + P_1 \ne 0$ when $k = 0$ or $\sigma_2 = \sigma$

- **Source location**: `arXiv:2409.04287v2`, `main.tex`, Theorem 2.2 (lines 264–279; equation (11) on line 276), which states $P_1 \ne 0$ unconditionally across all $k \ge 0$ and $\sigma / 2 < \sigma_2 \le \sigma$.
- **Mathematical issue**: At $\sigma_1 = 0$, the leading low-frequency coefficients of $-\partial_a^j \partial_b^m \widehat{K_0^2}(t, r, 0, 0)$ and $\partial_a^j \partial_b^m \widehat{K_1^1}(t, r, 0, 0)$ behave differently in two sub-regimes:
  - When $k \ge 1$ and $\sigma / 2 < \sigma_2 < \sigma$, the $(k, 0)$ derivative of $-\widehat{K_0^2}$ has vanishing constant polynomial term $C_0^*(0) = 0$ (`prop2_1_neg_kernelHat02_zero_k0`), so $P_1 \ne 0$ alone drives the leading rate $t^{-n/(4\sigma) - s/(2\sigma) - k\sigma_2/\sigma}$.
  - However, when $k = 0$ (where $-\widehat{K_0^2}(t, r, 0, 0) = \widehat{K_1^1}(t, r, 0, 0) = e^{-r^{2\sigma} t}$) or when $\sigma_2 = \sigma$ (where the diagonal identity `prop2_1_neg_kernelHat02_zero_diag` forces the order-$k$ sum of $-\widehat{K_0^2}$ to equal $e^{-r^{2\sigma} t} r^{2k\sigma}$, matching $\widehat{K_1^1}$), the two leading terms carry $P_0$ and $P_1$ with identical signs and multiply to $(P_0 + P_1) e^{-r^{2\sigma} t} r^{2k\sigma_2}$. If $P_0 + P_1 = 0$ with $P_1 \ne 0$, the leading modes cancel completely for all $t$.
- **Verified counterexamples**:
  - `lowerEs2_2_sigma2_eq_sigma_counterexample` in [Theorem2Helpers.lean](Papers/arxiv_2409_04287/Theorem2Helpers.lean): for every $n \ge 1$, $\sigma \ge 1$, $s \ge 0$, and $k \in \mathbb{N}$ at $\sigma_2 = \sigma$, choosing $u_0 = -u_1$ with $P_1 = 1 \ne 0$ and $P_0 + P_1 = 0$ yields $\|\mathrm{errorFourierB}(t)\|_{L^2} \le C e^{-t}$ for all $t \ge 1$, contradicting any algebraic lower bound $C_1 (1 + t)^{-\gamma}$ for $t \ge T_0$.
  - `lowerEs2_2_k0_lt_counterexample` in [Theorem2Helpers.lean](Papers/arxiv_2409_04287/Theorem2Helpers.lean): at $(n, \sigma, \sigma_1, \sigma_2, s, k) = (1, 2, 0, 3/2, 0, 0)$ ($\sigma_2 < \sigma$), choosing $u_0 = -u_1$ with $P_1 = 1 \ne 0$ and $P_0 + P_1 = 0$ yields $\|\mathrm{errorFourierB}(t)\|_{L^2} = O((1 + t)^{-7/8}) = o((1 + t)^{-1/8})$, contradicting any $C_1 (1 + t)^{-1/8}$ lower bound for $t \ge T_0$.
- **Formalized sharp resolution**: `theorem2_2` separates the two sharp regimes cleanly: $P_1 \ne 0$ suffices when $1 \le k$ and $\sigma_2 < \sigma$ (`theorem2_2_lower_of_pos_lt`), while $P_0 + P_1 \ne 0$ is required and sufficient when $k = 0$ or $\sigma_2 = \sigma$ (`theorem2_2_lower_of_sum_ne_zero`).

### 5. Typographical omissions in Remark 2.1 (`main.tex` lines 241 and 247)

- **Source location**: `arXiv:2409.04287v2`, `main.tex`, Remark 2.1 (lines 232–262; equation (9) and formulas on lines 241 and 247).
- **Mathematical issue**:
  1. Line 241 displays $e^{-|\xi|^{2(\sigma - \sigma_1)}}$ in $\mathcal{A}_0^1(t, \xi)$ instead of $e^{-|\xi|^{2(\sigma - \sigma_1)} t}$ (omitting the time factor $t$).
  2. Line 247 displays $(1 + |\xi|^{\sigma - 2\sigma_1})$ inside $\mathcal{A}_0^2(t, \xi)$ instead of $(1 + |\xi|^{2(\sigma - 2\sigma_1)})$ (omitting the factor $2$ in the exponent).
- **Verified counterexamples**: `remark2_1_A0_one_typo_counterexample` and `remark2_1_A0_two_typo_counterexample` in [ExplicitProfiles.lean](Papers/arxiv_2409_04287/ExplicitProfiles.lean) show these exact syntactic discrepancies against the derived asymptotic formulas `remark2_1_asympProfileA0_one` and `remark2_1_asympProfileA0_two`.

### 6. Two-dimensional Faà di Bruno formula (Lemma 3.1) requires $1 \le j + m$ and $0 < b_{1,\rho} + b_{2,\rho}$

- **Source location**: `arXiv:2409.04287v2`, `main.tex`, Lemma 3.1 (lines 331–355), which states the two-dimensional composition formula for all $j, m \in \mathbb{N}$ with index set $\mathcal{S}_{\ell, h}^{j,m}(a, b)$ requiring $a_\rho > 0$ and strict lexicographic ordering of $(b_{1,\rho}, b_{2,\rho})$, but without explicitly excluding $(j, m) = (0, 0)$ or $(b_{1,\rho}, b_{2,\rho}) = (0, 0)$.
- **Mathematical issue**:
  1. When $(j, m) = (0, 0)$, the outer sum $\sum_{\ell=1}^{j+m} = \sum_{\ell=1}^{0}$ is empty and evaluates to $0$, whereas $\partial_{x_1}^0 \partial_{x_2}^0 (f \circ g)(x_1, x_2) = f(g(x_1, x_2))$ need not vanish. (In the proof of Lemma 3.3, the paper itself applies this formula with $h + m \ge 1$ and handles $(0, 0)$ separately.)
  2. In $\mathcal{S}_{\ell, h}^{j,m}(a, b)$, if $(b_{1,\rho}, b_{2,\rho}) = (0, 0)$ were permitted, a zero-order block with any $a_1 > 0$ would leave $\sum_{\rho} a_\rho b_{1,\rho} = j$ and $\sum_{\rho} a_\rho b_{2,\rho} = m$ unchanged while inflating $\ell = \sum_{\rho} a_\rho$ and introducing spurious terms.
- **Formalized sharp resolution**: In [FaaDiBruno.lean](Papers/arxiv_2409_04287/FaaDiBruno.lean), `faaDiBruno_2d` and `faaDiBruno_2d_on` explicitly require `1 ≤ j + m`, and `FaaDiBrunoIndex2D` includes `b_pos : ∀ ρ, 0 < b₁ ρ + b₂ ρ` (equivalently $(b_{1,\rho}, b_{2,\rho}) \ne (0, 0)$). The 1D formula (`faaDiBruno_1d`, `faaDiBruno_1d_at`) holds for all $m \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Sharp higher-order $L^2$-asymptotic expansion of solutions to $\sigma$-evolution equations with different damping types*
- **Author(s)**: Dinh Van Duong, Tuan Anh Dao
- **Copyright**: Copyright © 2024 Dinh Van Duong, Tuan Anh Dao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04287 (`arXiv:2409.04287v2`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Dinh Van Duong and Tuan Anh Dao's paper *Sharp higher-order $L^2$-asymptotic expansion of solutions to $\sigma$-evolution equations with different damping types* (`arXiv:2409.04287v2`) for the Cauchy problem

$$u_{tt} + (-\Delta)^\sigma u + (-\Delta)^{\sigma_1} u_t + (-\Delta)^{\sigma_2} u_t = 0, \qquad u(0, x) = u_0(x), \quad u_t(0, x) = u_1(x)$$

on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) with $1 \le \sigma$, $0 \le \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$, regularity $s \ge 0$, and expansion order $k \in \mathbb{N}$, carried on canonical `BesselPotentialSpace` (`H^{s}(EuclideanSpace ℝ (Fin n))`), $L^1 \cap L^2$ integrability, and `TauCeti` Plancherel/Bessel-inclusion/spherical-integration infrastructure under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2409_04287/Defs.lean) | Characteristic roots $\lambda_1^0, \lambda_2^0$, discriminant $G$, kernel multipliers $\widehat{K_0^j}, \widehat{K_1^j}, \widehat{K_0}, \widehat{K_1}$, mixed derivatives `mixedPartialAB`, asymptotic profile symbols $\mathcal{A}_0^k, \mathcal{A}_1^k, \mathcal{B}_0^k, \mathcal{B}_1^k$, smooth cutoffs $\chi_{\mathrm{L}}, \chi_{\mathrm{H}}$, data norm $\mathcal{D}_s$, initial momentum $P_1$, solution representation `solFourier`, and residuals `errorFourierA`, `errorFourierB`, plus Fourier-ODE verification. |
| [MixedPartial.lean](Papers/arxiv_2409_04287/MixedPartial.lean) | Calculus API for `mixedPartialAB`, Schwarz symmetry, 2D Leibniz product rules, directional derivatives along $(a, b) = (t, t)$, smooth box extensions (`exists_contDiff_eq_on_box`), and 2D Lagrange Taylor remainder (`taylor_2d_unit`). |
| [FaaDiBruno.lean](Papers/arxiv_2409_04287/FaaDiBruno.lean) | 1D and 2D iterated derivative composition laws (Lemma 3.1) and homogeneity/scaling lemmas. |
| [HighFreqAndLp.lean](Papers/arxiv_2409_04287/HighFreqAndLp.lean) | Fourier–$L^2$/$L^1$ bounds, Bessel potential space $H^s$ norm equivalence, high-frequency kernel multiplier bounds, and Lemma 3.5. |
| [RadialAndL1.lean](Papers/arxiv_2409_04287/RadialAndL1.lean) | Spherical-coordinate radial integral decay (Lemma 3.7), polynomial-exponential radial scaling and strict $L^2$ positivity, and Lemma 3.8 ($L^1$ Fourier concentration). |
| [LowFreqEstimates.lean](Papers/arxiv_2409_04287/LowFreqEstimates.lean) | Smoothness and uniform low-frequency bounds + origin expansions for $\Gamma_1, \Gamma_2$ (Lemma 3.2), $\lambda_1^0, \lambda_2^0, e^{\lambda_j^0 t}$ (Lemma 3.3), $G^{-1}$ (Lemma 3.4), and kernel components (Proposition 3.1), together with non-vanishing leading origin coefficients across all regimes of $\sigma_2 + \sigma_1$ versus $\sigma$. |
| [ExplicitProfiles.lean](Papers/arxiv_2409_04287/ExplicitProfiles.lean) | Explicit first- and second-order profiles (Remark 2.1, Remark 2.2) and $\sigma_1 = 0$ high-frequency unboundedness counterexamples for $\mathcal{A}_0^k, \mathcal{A}_1^k$ (Lemma 3.6 boundary). |
| [LowFreqRemainder.lean](Papers/arxiv_2409_04287/LowFreqRemainder.lean) | Taylor remainder bounds on $(0, \varepsilon^*]$ comparing $\widehat{K_0}, \widehat{K_1}$ against $\mathcal{A}_0^k, \mathcal{A}_1^k$ ($\sigma_1 > 0$) and $\mathcal{B}_0^k, \mathcal{B}_1^k$ ($\sigma_1 = 0$). |
| [ProfileHighFreq.lean](Papers/arxiv_2409_04287/ProfileHighFreq.lean) | High-frequency asymptotic profile bounds (Lemma 3.6) for $\mathcal{A}_0^k, \mathcal{A}_1^k$ ($\sigma_1 > 0$) and $\mathcal{B}_0^k, \mathcal{B}_1^k$ ($0 \le \sigma_1$), and high-frequency residual decay. |
| [UpperEstimates.lean](Papers/arxiv_2409_04287/UpperEstimates.lean) | $L^2$ membership and uniform upper asymptotic expansion estimates (Theorem 2.1 equation (7) in `theorem2_1_upper` and Theorem 2.2 equation (10) in `theorem2_2_upper`) for all $t \ge 1$. |
| [LowerBoundCore.lean](Papers/arxiv_2409_04287/LowerBoundCore.lean) | Plancherel $L^2$ isometric equivalence, physical-space solution `solPhysical`, radial polynomial-exponential $o(t^{-\gamma})$ concentration helpers, and asymptotic lower-bound extraction. |
| [LowerBoundCounterexamples.lean](Papers/arxiv_2409_04287/LowerBoundCounterexamples.lean) | Intended-domain non-vacuity witnesses (`exists_nondegenerate_sigma1_pos_regimes`, `exists_nondegenerate_sigma1_zero`) and $t = 1$ zero-residual counterexamples (`lowerEs2_1_t1_counterexample`, `lowerEs2_2_t1_counterexample`). |
| [Theorem1.lean](Papers/arxiv_2409_04287/Theorem1.lean) | Physical-space Plancherel bridges (`eLpNorm_errorFourierA_eq_fourierInv`, `fourier_solPhysical_errorA_ae`), large-time lower bound (`theorem2_1_lower`), combined **Theorem 2.1** (`theorem2_1`), and intended-domain non-vacuity (`theorem2_1_nonvacuous`). |
| [Theorem2Helpers.lean](Papers/arxiv_2409_04287/Theorem2Helpers.lean) | Initial momentum `initialMomentum0` ($P_0$), Plancherel bridges for `errorFourierB`, $\sigma_1 = 0$ cancellation/diagonal identities, and all-$t$ necessity counterexamples (`lowerEs2_2_sigma2_eq_sigma_counterexample`, `lowerEs2_2_k0_lt_counterexample`). |
| [Theorem2.lean](Papers/arxiv_2409_04287/Theorem2.lean) | Large-time lower bounds (`theorem2_2_lower_of_pos_lt`, `theorem2_2_lower_of_sum_ne_zero`), combined **Theorem 2.2** (`theorem2_2`), and intended-domain non-vacuity (`theorem2_2_nonvacuous`). |

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, and remark of Sections 2–3 of `main.tex` is formalized directly on canonical `Mathlib` and `TauCeti` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Both physical-space `L²` norms and weighted Fourier-space norms are connected via the Plancherel $L^2$ isometry theorems (`eLpNorm_errorFourierA_eq_fourierInv`, `eLpNorm_errorFourierB_eq_fourierInv`, `fourier_solPhysical_errorA_ae`, `fourier_solPhysical_errorB_ae`).
- Minor mathematical discrepancies verified in the source preprint (and their sharp formalized statements and counterexamples) are documented in `## Formalization Notes`.
