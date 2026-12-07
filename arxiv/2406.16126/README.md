# Solvability of Some Integro-Differential Equations with the Logarithmic Laplacian (`arXiv:2406.16126`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Solvability of some integro-differential equations with the logarithmic Laplacian*
- **Author(s)**: Vitali Vougalter, Vitaly Volpert
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2406.16126 (`arXiv:2406.16126v1`); arXiv math.AP (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, assumptions, auxiliary lemmas, and main theorems of Vitali Vougalter and Vitaly Volpert, *Solvability of some integro-differential equations with the logarithmic Laplacian* (`arXiv:2406.16126`). Every declaration is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

The equation studied in `arXiv:2406.16126` is the nonlocal semilinear integro-differential equation
$$-\frac{1}{2}\ln(-\Delta) u + a u + \int_{\mathbb{R}^d} G(x-y)\,F(u(y), y)\,dy = 0, \qquad x \in \mathbb{R}^d,\ d \ge 1,\ a \in \mathbb{R},$$
together with its approximating family
$$-\frac{1}{2}\ln(-\Delta) u_m + a u_m + \int_{\mathbb{R}^d} G_m(x-y)\,F(u_m(y), y)\,dy = 0, \qquad m \in \mathbb{N}.$$

Because the logarithmic Laplacian $\frac{1}{2}\ln(-\Delta)$ is defined on $L^2(\mathbb{R}^d)$ via the Fourier multiplier $\ln|p|$ (`(\ref{la})`, `(\ref{ess})`), its essential spectrum covers the entire real line $\mathbb{R}$ and the operator is non-Fredholm. Under Assumption 1 (Carathéodory measurability, linear-plus-$L^2$ growth `(\ref{ub1})`, and global Lipschitz continuity `(\ref{lk1})`) and resonant-sphere orthogonality conditions on the integral kernels $G, G_m$ at radius $|p| = e^a$, the formalization establishes:

1. **Appendix Lemma A1 (`lemmaA1_one`, `lemmaA1_high`)**: characterization of finiteness of the resonant-sphere Fourier quotient norm $N_a = \|\widehat{G}(p)/\ln(|p|/e^a)\|_{L^\infty(\mathbb{R}^d)}$ (`(\ref{Na})`) in terms of the orthogonality relations `(\ref{or1})` ($d = 1$) and `(\ref{or2})` ($d \ge 2$).
2. **Appendix Lemma A2 (`lemmaA2_one`, `lemmaA2_high`)**: continuity of the resonant-sphere quotients in $L^\infty(\mathbb{R}^d)$, convergence $N_{a,m} \to N_a$ (`(\ref{Gmpaibc})`), and persistence of the strict contraction margin $(2\pi)^{d/2} N_a l \le 1 - \varepsilon$ (`(\ref{Nabeps})`) under $L^1$ convergence $G_m \to G$ and $x G_m(x) \to x G(x)$.
3. **Theorem 1 (`theorem1_core`, `theorem1_one`, `theorem1_high`)**: well-definedness and strict contraction of the auxiliary solution map $t_a : L^2(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$ (`(\ref{ae1})`, `(\ref{f1})`, `(\ref{Tab})`), existence and uniqueness of the fixed point $v_a \in L^2(\mathbb{R}^d)$ solving `(\ref{id1})`, and nontriviality $v_a \ne 0$ whenever $\operatorname{supp}\widehat{F(0,\cdot)} \cap \operatorname{supp}\widehat{G}$ has positive Lebesgue measure.
4. **Theorem 2 (`theorem2_core`, `theorem2_one`, `theorem2_high`)**: existence and uniqueness of solutions $u_m \in L^2(\mathbb{R}^d)$ to `(\ref{id1m})` and $u \in L^2(\mathbb{R}^d)$ to `(\ref{id1})`, quantitative $L^2(\mathbb{R}^d)$ stability (`norm_integroDiffSol_sub_le`, `(\ref{umul2nub})`–`(\ref{umul2nbr})`), convergence $u_m \to u$ in $L^2(\mathbb{R}^d)$ (`(\ref{umuc})`), and nontriviality of both $u_m$ and $u$.
5. **Intended-Domain Witnesses (`mexicanHat_theorem1_witness`, `mexicanHat_theorem2_witness`)**: explicit instantiation in every dimension $d \ge 1$ and at every $a \in \mathbb{R}$ using radial difference-of-Gaussians (Mexican-hat) kernels and smooth bounded-Lipschitz nonlinearities, confirming joint consistency of all hypotheses with strictly nonzero solutions.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (`(\ref{id1})`, `(\ref{la})`, `(\ref{ess})`) & Section 2 (Assumption 1 `(\ref{ub1})`–`(\ref{lk1})`, `(\ref{ae1})`, `(\ref{ip})`, `(\ref{id1m})`) | `Papers/arxiv_2406_16126/Defs.lean` | `Eucl`, `l2Pairing`, `InLogLaplacianDomain`, `halfLogNegLaplacian`, `CaratheodoryLipschitzKernel`, `IsAuxEquationSol`, `IsIntegroDiffSol` |
| Section 4 (`(\ref{Na})`, `(\ref{Nam})`, `(\ref{or1})`–`(\ref{or4})`, Lemma A1, Lemma A2) | `Papers/arxiv_2406_16126/Defs.lean` | `resonantQuotientNorm`, `OrthogonalityCond1D`, `OrthogonalityCondHD`, `lemmaA1_one`, `lemmaA1_high`, `lemmaA2_one`, `lemmaA2_high` |
| Section 2 & Section 3 (`(\ref{hom})`, `(\ref{f1})`, `(\ref{Tab})`, Theorem 1) | `Papers/arxiv_2406_16126/Existence.lean` | `nemytskiiL2`, `norm_nemytskiiL2_sub_le`, `eq_zero_of_hom_logLaplacian`, `auxSolMap`, `norm_auxSolMap_sub_le`, `theorem1_core`, `theorem1_one`, `theorem1_high` |
| Section 2 & Section 3 (`(\ref{id1m})`, `(\ref{ump})`, `(\ref{umul2nub})`–`(\ref{umuc})`, Theorem 2, intended-domain witnesses) | `Papers/arxiv_2406_16126/SequentialExistence.lean` | `norm_integroDiffSol_sub_le`, `theorem2_core`, `theorem2_one`, `theorem2_high`, `mexicanHat_theorem1_witness`, `mexicanHat_theorem2_witness` |
| Umbrella export | `Papers/arxiv_2406_16126.lean` | Re-exports `Defs`, `Existence`, and `SequentialExistence` |
