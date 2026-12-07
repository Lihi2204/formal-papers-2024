# Time-Asymptotic Bounds and Transitional Exponent for the Sublinear Fujita Problem (`arXiv:2411.07437v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on time-asymptotic bounds with a sharp algebraic rate and a transitional exponent for the sublinear Fujita problem*
- **Authors / Creators**: David John Needham (`D. J. Needham`) and John Christopher Meyer (`J. C. Meyer`), School of Mathematics, University of Birmingham
- **Source Preprint**: `arXiv:2411.07437v1` — <https://arxiv.org/abs/2411.07437>
- **Journal Publication**: *Proceedings of the Royal Society of Edinburgh Section A: Mathematics* (published 2026-01-08), DOI: [10.1017/prm.2025.10111](https://doi.org/10.1017/prm.2025.10111)
- **Copyright**: Copyright © 2026 David John Needham and John Christopher Meyer, retained under the license below.
- **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — canonical deed <https://creativecommons.org/licenses/by/4.0/> and full legal code <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: The Lean 4 modules under `Papers/arxiv-2411.07437/`, `Papers/arxiv-2411.07437.lean`, and `README.md` constitute an AI-generated formalization adapted from `arXiv:2411.07437v1`, translating the informal mathematical definitions, lemmas, theorems, and corollaries into machine-checked Lean 4 statements and proofs with explicit parabolic regularity and monotone Duhamel existence arguments.
- **Non-Endorsement**: Nothing in this formalization implies any endorsement by, or affiliation with, the original authors or publisher.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2411.07437v1` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Needham and Meyer investigate the classical one-dimensional parabolic Cauchy problem $[F(p)]$ with sublinear exponent $0 < p < 1$:

$$u_t = u_{xx} + [u^p]^+, \quad (x, t) \in D_T = \mathbb{R} \times (0, T], \qquad u(x, 0) = u_0(x), \quad x \in \mathbb{R},$$

for bounded classical solutions $u \in C(\overline{D}_T) \cap C^{2,1}(D_T)$ and nontrivial, nonnegative, compactly supported piecewise-$C^1$ initial data $u_0 \in K^+(\mathbb{R})$ with $\mathrm{supp}(u_0) \subseteq [-1, 1]$. Unlike the superlinear Fujita problem ($p > 1$, critical blow-up exponent $p_c^+(1) = 3$), the reaction $[u^p]^+$ is $p$-Hölder rather than Lipschitz at $u = 0$ and strictly concave on $(0, \infty)$, producing global-in-time solutions bounded below by the spatially homogeneous state $u_h(t) = ((1 - p)t)^{1 / (1 - p)}$.

The formalization establishes:

1. **Global Classical Well-Posedness, Comparison, and Qualitative Properties (Theorem 1.1)**:
   - Weak and strong parabolic comparison principles on slabs $\overline{D}_T$ and $\mathbb{R} \times [t_0, T]$, proved directly for the non-Lipschitz concave reaction $[u^p]^+$ via cosine spatial cutoff barriers and strict time-shift perturbations.
   - Global classical existence and uniqueness of $u : \overline{D}_\infty \to \mathbb{R}$ (`sublinearFujitaSol`), constructed via monotone Duhamel iteration above $u_h(t)$ together with $p$-Hölder spatial gradient and parabolic Schauder regularity estimates.
   - Strict interior ODE sandwich $((1 - p)t)^{1 / (1 - p)} < u(x, t) < (\|u_0\|_\infty^{1 - p} + (1 - p)t)^{1 / (1 - p)}$ for all $(x, t) \in D_\infty$, and uniform convergence $u(x, t) \to u_h(t)$ as $|x| \to \infty$ on $[0, T]$ for every $T > 0$.
2. **Preliminary Linear Diffusion and Linearized Evolutions (Section 2)**:
   - Classical existence, uniqueness, positivity, and Gaussian spatial decay for the linear heat equation `[IVP D]` ($\mathcal{D}(x, t; u_0)$) and the unit-time profile $\Delta(s, u_0) = \mathcal{D}(s, 1; u_0)$.
   - Positivity, smoothness, integrability, and $L^\infty$ bounds for the unit-time excess profile $\mathcal{E}(s; p, u_0) = ((1 - p) + \Delta(s, u_0)^{1 - p})^{1 / (1 - p)} - (1 - p)^{1 / (1 - p)}$, and classical well-posedness and algebraic-dispersive decay for the linearized evolution `[IVP W]` ($\mathcal{W}(x, t; p, u_0)$) on $\mathbb{R} \times [1, \infty)$.
3. **Subsolutions and Supersolutions (Section 3)**:
   - Direct proof that $\overline{u}^+(x, t) = ((1 - p)t + \mathcal{D}(x, t; u_0)^{1 - p})^{1 / (1 - p)}$ is a classical supersolution on $\overline{D}_T$ (Lemma 3.1) yielding the unit-time bound at $t = 1$ (eq. (3.4)).
   - Verification of the key subsolution $\underline{u}(x, t) = ((1 - p)t + (1 + \|u_0\|_\infty)^{-1}\mathcal{D}(x, t; u_0))^{1 / (1 - p)}$ (Lemma 3.2), its sharpened scaling $\lambda = (1 + \|u_0\|_\infty)^{-p}$, the key supersolution $\overline{u}(x, t) = ((1 - p)t)^{1 / (1 - p)} + \mathcal{W}(x, t; p, u_0)$ on $\mathbb{R} \times [1, T]$ (Lemma 3.3), and the global comparison sandwich $\underline{u}(x, t) \le u(x, t) \le \overline{u}(x, t)$ for $t \ge 1$ (Corollary 3.1).
4. **Sharp Algebraic Time-Asymptotics and Transitional Exponent $p = 1/3$ (Theorem 1.2, Corollary 1.1, Remarks 1.1–1.2)**:
   - Uniform two-sided bounds $c_-(x, t, p, u_0)((1 - p)t)^{(3p - 1)/(2(1 - p))} \le u(x, t) - u_h(t) \le c_+(x, t, p, u_0)((1 - p)t)^{(3p - 1)/(2(1 - p))}$ with positive, uniformly bounded Gaussian convolution coefficients $c_\pm$.
   - Exact $\Theta(((1 - p)t)^{(3p - 1)/(2(1 - p))})$ behavior of $\sup_{x \in \mathbb{R}}(u(x, t) - u_h(t))$ and the stability trichotomy across the transitional exponent $p = 1/3$: decay to $0^+$ for $0 < p < 1/3$ (asymptotic stability), eventual positive two-sided bounds $\overline{c}_-(u_0) \le \sup_{x \in \mathbb{R}}(u(x, t) - u_h(t)) \le \overline{c}_+(u_0)$ at $p = 1/3$ (Lyapunov stability), and divergence to $+\infty$ for $1/3 < p < 1$ (instability).
   - Higher-dimensional transitional exponent $p_c^-(N) = N / (N + 2)$, rate exponent $((N + 2)p - N) / (2(1 - p))$, and exact reciprocity $p_c^+(N)\,p_c^-(N) = 1$ with the superlinear Fujita critical blow-up exponent $p_c^+(N) = 1 + 2 / N$ (eq. (1.16)).
   - Concrete intended-domain instantiations on the piecewise-$C^1$ tent initial datum $u_0(x) = \max(0, 1 - |x|) \in K^+(\mathbb{R})$ at $p = 1/4$, $p = 1/3$, and $p = 1/2$.

For Remark 1.2 and the closing remark in Section 3, which sketch how the one-dimensional proofs adapt to $\mathbb{R}^N$ ($N \ge 2$) and to $C_0(\mathbb{R}) \cap L^1(\mathbb{R})$ initial data, the formalization covers the explicit $N$-dimensional transitional exponent $p_c^-(N)$, Fujita exponent $p_c^+(N)$, reciprocity identity (1.16), and rate-exponent sign trichotomy, while keeping the PDE analysis on the paper's primary domain $\mathbb{R}$ and initial data class $K^+(\mathbb{R})$.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2411.07437/Defs.lean` | Parabolic domains, sublinear reaction $[u^p]^+$ & Hölder/concavity properties, admissible data $K^+(\mathbb{R})$ (`IsSublinearInitialData` built on `TauCeti.IsPiecewiseC1On`) & `tentInitialData`, $u_h(t)$, and reciprocal exponents $p_c^\pm(N)$. |
| `Papers/arxiv-2411.07437/SublinearPDE.lean` | Classical $C^{2,1}$ regularity, nonlinear operator $\mathcal{N}$, classical solution/subsolution/supersolution predicates for $[F(p)]$, interoperability with `TauCeti.PDE.IsGlobalClassicalSolution`, and whole-line parabolic maximum principle. |
| `Papers/arxiv-2411.07437/HeatDiffusion.lean` | Section 2 linear diffusion `[IVP D]` (`heatDiffusionSol`), classical existence and uniqueness, strict positivity, and Gaussian spatial decay bounds. |
| `Papers/arxiv-2411.07437/ExcessProfile.lean` | Unit-time profile $\Delta$ (`unitTimeHeatProfile`), excess profile $\mathcal{E}$ (`excessInitialProfile`), and whole-line integral $I(p, u_0)$ (`excessIntegral`). |
| `Papers/arxiv-2411.07437/LinearizedEvolution.lean` | Section 2 linearized problem `[IVP W]` (`linearizedSublinearSol`) on $\mathbb{R} \times [1, \infty)$ with classical well-posedness and dispersive $L^\infty$ bounds. |
| `Papers/arxiv-2411.07437/Comparison.lean` | Universal homogeneous lower bound for nontrivial supersolutions, weak & strong parabolic comparison for $[F(p)]$, classical uniqueness, and strict ODE sandwich bounds (Theorem 1.1(1, 2, 4)). |
| `Papers/arxiv-2411.07437/Existence.lean` | Canonical global classical solution `sublinearFujitaSol` via monotone Duhamel iteration and parabolic Schauder regularity (Theorem 1.1(1)). |
| `Papers/arxiv-2411.07437/Barriers.lean` | Section 3 supersolution $\overline{u}^+$ (Lemma 3.1), unit-time sandwich (3.4), uniform spatial limit as $\lvert x \rvert \to \infty$ (Theorem 1.1(3)), key subsolution $\underline{u}$ (Lemma 3.2) & $\lambda$-scaled subsolution, key supersolution $\overline{u}$ (Lemma 3.3), and two-sided comparison on $t \ge 1$ (Corollary 3.1). |
| `Papers/arxiv-2411.07437/Asymptotics.lean` | Section 1 summary bundle (Theorem 1.1), coarse asymptotics (1.3) & (1.5), sharp Gaussian convolution bounds (Theorem 1.2), transitional exponent $p = 1/3$ trichotomy (Corollary 1.1), higher-dimensional rate exponent, and `tentInitialData` witnesses. |
| `Papers/arxiv-2411.07437.lean` | Top-level umbrella module publicly exporting all nine modules. |

## Source-to-Lean Correspondence

| Source Item (`arXiv:2411.07437v1`) | Principal Lean Declarations (`namespace Papers.arxiv_2411_07437`) |
|:--- |:--- |
| Section 1 problem `[F(p)]`, `(F1)`–`(F3)`, $K^+(\mathbb{R})$ | `sublinearReaction`, `IsPiecewiseC1`, `IsSublinearInitialData`, `supNorm`, `IsSublinearFujitaSolSlab`, `IsSublinearFujitaGlobalSol` |
| Theorem 1.1 (items 1–4) | `sublinearFujitaSol`, `existsUnique_isSublinearFujitaGlobalSol`, `mem_Ioo_of_isSublinearFujitaGlobalSol`, `tendstoUniformlyOn_sublinearFujitaGlobalSol_cocompact`, `weak_comparison_sublinearFujita`, `strong_comparison_sublinearFujita_of_ne_initial`, `sublinearFujita_wellPosedness_and_properties` |
| Equations (1.3) & (1.5) | `tendsto_div_homogeneousSublinearState_uniform`, `tendstoUniformly_div_homogeneousSublinearState`, `exists_sub_homogeneousSublinearState_sandwich`, `eventually_sub_homogeneousSublinearState_sandwich` |
| Theorem 1.2, equations (1.6)–(1.11) | `lowerAsymptoticCoeff`, `upperAsymptoticCoeff`, `unitTimeHeatProfile`, `excessInitialProfile`, `lowerAsymptoticCoeff_mul_le_sub_of_isSublinearFujitaGlobalSol`, `sub_le_upperAsymptoticCoeff_mul_of_isSublinearFujitaGlobalSol`, `sublinearFujita_sharp_asymptotic_bounds` |
| Corollary 1.1 & Remark 1.1 ($p = 1/3$ trichotomy) | `spatialSupExcess`, `criticalLowerConst`, `criticalUpperConst`, `tendsto_spatialSupExcess_nhdsWithin_zero_and_isTheta`, `tendsto_spatialSupExcess_atTop_and_isTheta`, `eventually_criticalLowerConst_le_spatialSupExcess_and_le`, `sublinearFujita_transitional_trichotomy` |
| Remark 1.2 & equation (1.16) ($p_c^+(N) p_c^-(N) = 1$) | `transitionalExponent`, `fujitaCriticalExponent`, `fujitaCriticalExponent_mul_transitionalExponent`, `higherDimRateExponent`, `higherDimRateExponent_neg_iff`, `higherDimRateExponent_eq_zero_iff`, `higherDimRateExponent_pos_iff` |
| Section 2 `[IVP D]`, equations (2.1)–(2.3) | `heatDiffusionSol`, `IsHeatDiffusionIVPSol`, `isHeatDiffusionIVPSol_heatDiffusionSol`, `eq_heatDiffusionSol_of_isHeatDiffusionIVPSol`, `heatDiffusionSol_pos`, `heatDiffusionSol_lt_integral`, `heatDiffusionSol_lt_gaussian_of_one_le_abs` |
| Section 2 `[IVP W]`, equations (2.4)–(2.6) | `excessInitialProfile_pos`, `excessInitialProfile_le`, `excessIntegral`, `linearizedSublinearSol`, `IsLinearizedSublinearIVPSol`, `isLinearizedSublinearIVPSol_linearizedSublinearSol`, `eq_linearizedSublinearSol_of_isLinearizedSublinearIVPSol`, `supNorm_linearizedSublinearSol_le_min` |
| Lemma 3.1 & equation (3.4) | `preliminarySupersol`, `sublinearFujitaOp_preliminarySupersol`, `isSublinearFujitaSupersol_preliminarySupersol`, `le_preliminarySupersol_of_isSublinearFujitaGlobalSol`, `unit_time_sandwich_of_isSublinearFujitaGlobalSol` |
| Lemma 3.2, equation (3.5) | `keySubsolution`, `scaledHeatSubsolution`, `sublinearFujitaOp_keySubsolution`, `isSublinearFujitaSubsol_keySubsolution`, `isSublinearFujitaSubsol_scaledHeatSubsolution_rpow_neg` |
| Lemma 3.3, equation (3.6) | `keySupersolution`, `sublinearFujitaOp_keySupersolution_nonneg`, `isSublinearFujitaSupersolFrom_keySupersolution` |
| Corollary 3.1, equation (3.7) | `keySubsolution_le_and_le_keySupersolution` |

## Verification

To build and verify this formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2411_07437'
```
