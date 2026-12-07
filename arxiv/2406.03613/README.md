# Formalization of `arXiv:2406.03613`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Weighted Gelfand pairs, weighted spherical Fourier transform and multipliers* (`arXiv:2406.03613v2`, submitted 2024-06-05, updated 2024-06-07).

## Formalization Notes

The notes below record statement discrepancies and proof-step subtleties encountered while formalizing *Weighted Gelfand pairs, weighted spherical Fourier transform and multipliers* (`arXiv:2406.03613v2`, submitted 2024-06-05, updated 2024-06-07, `main.tex`). Every item below is reflected directly in the Lean formalization with verified counterexamples where applicable.

### 1. Omitted Weight Normalization $\omega(e) = 1$ in Theorem 3.14 (`main.tex`, lines 473–479)

- **Source statement**: For a weighted Gelfand pair $(G, K, \omega)$ and a continuous $K$-bi-invariant function $\varphi : G \to \mathbb{C}$, Theorem 3.14 (`main.tex`, lines 473–479) asserts that $\varphi$ is $\omega$-spherical if and only if (1) $\varphi(e) = 1$ and (2) for each $f \in C_c(K \setminus G / K)$, there exists a scalar $\chi_{\varphi,\omega}(f)$ such that $f \ast_\omega \varphi = \chi_{\varphi,\omega}(f) \varphi$.
- **Note**: The hypothesis $\omega(e) = 1$ is omitted from the theorem statement, whereas line 482 of the proof explicitly uses *"the condition $\omega(e) = 1$"* to deduce $\varphi(e) = 1$ from $\int_K \mathcal{M}_\omega\varphi(xke)\,dk = \mathcal{M}_\omega\varphi(x)\mathcal{M}_\omega\varphi(e)$. Without $\omega(e) = 1$:
  - An $\omega$-spherical function actually satisfies $\mathcal{M}_\omega\varphi(e) = 1$, i.e., $\varphi(e) = \omega(e)^{-1}$.
  - Both directions of the literal unnormalized equivalence fail when $\omega(e) \neq 1$.
- **Verified counterexamples (on `(Multiplicative ℝ, ⊥, ω ≡ 2)`)**:
  - `Papers.arxiv_2406_03613.exists_counterexample_spherical_apply_one_without_weight_one` ([`SphericalFourier.lean`](Papers/arxiv_2406_03613/SphericalFourier.lean)): taking $G = \mathbb{R}$ (multiplicative), $K = \bot$, constant $K$-bi-invariant weight $\omega \equiv 2$, and constant $\varphi \equiv \tfrac{1}{2}$, we have $\mathcal{M}_\omega\varphi \equiv 1$, so $\varphi$ is $\omega$-spherical yet $\varphi(e) = \tfrac{1}{2} \neq 1$.
  - `Papers.arxiv_2406_03613.exists_counterexample_conv_eigenfunction_without_weight_one` ([`SphericalFourier.lean`](Papers/arxiv_2406_03613/SphericalFourier.lean)): on the same triple $(G, K, \omega)$ with $\omega \equiv 2$, the constant function $\psi \equiv 1$ satisfies $\psi(e) = 1$ and $f \ast_\omega \psi = \bigl(2 \int_G f\,d\mu\bigr)\psi$ for all $f \in C_c(K \setminus G / K)$, yet $\psi$ is not $\omega$-spherical (since $\mathcal{M}_\omega\psi(e) = 2 \neq 1$).
- **Resolution in Lean**:
  - `isWeightedSpherical_iff_apply_one_eq_inv_and_weightedConvFun` proves the exact unnormalized characterization ($\varphi(e) = \omega(e)^{-1}$ together with the convolution eigenfunction condition) for arbitrary weights $\omega$.
  - `isWeightedSpherical_iff_apply_one_and_weightedConvFun` and `isWeightedSpherical_iff_apply_one_and_weightedConvFun_character` formalize the amended theorem under the explicit hypothesis `(hω1 : ω 1 = 1)`.

### 2. Globally Non-Vanishing Spherical Fourier Transform in Proof of Theorem 3.20 (`main.tex`, line 615)

- **Source proof step**: Inside the $(1) \Rightarrow (2)$ direction of Theorem 3.20 (`main.tex`, lines 597–620), line 615 writes: *"Let us choose $g$ in $\mathcal{L}^1_\omega(K \setminus G / K)$ such that for all weighted spherical functions $\varphi$, $\mathcal{F}^\omega(g)(\varphi) \neq 0$."*
- **Note**: While Theorem 3.20 itself holds unconditionally in full generality, no single element $g \in \mathcal{L}^1_\omega(K \setminus G / K)$ with everywhere-nonzero $\mathcal{F}^\omega(g)$ need exist on a general locally compact weighted Gelfand pair without second-countability (for instance, on uncountable compact abelian groups, where the dual group is uncountable discrete and the Fourier transform of any $L^1$ function vanishes outside a countable set).
- **Counterexample (on `(ℝ → Multiplicative (ZMod 2), ⊥, 1)`)**:
  - `Papers.arxiv_2406_03613.exists_counterexample_no_global_nonvanishing_fourier` ([`Multiplier.lean`](Papers/arxiv_2406_03613/Multiplier.lean)): on the compact Hausdorff abelian weighted Gelfand pair $G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{R}}$, $K = \bot$, $\omega \equiv 1$ with normalized Haar measure $\mu$, every $g \in \mathcal{L}^1_1(K \setminus G / K)$ vanishes at some bounded spherical function $\varphi \in S^b_1(G, K)$ (explicitly, at some coordinate character $\chi_r$ for $r \in \mathbb{R}$).
- **Resolution in Lean**:
  - Theorem 3.20 is proved unconditionally in `isPairMultiplier_iff_existsUnique_symbol` ([`Multiplier.lean`](Papers/arxiv_2406_03613/Multiplier.lean)) by selecting a test function $g_\varphi \in \mathcal{L}^1_\omega(K \setminus G / K)$ for each $\varphi \in S^b_\omega(G, K)$ via `exists_weightedSphericalFourier_ne_zero`.

### 3. Grammatical Omission of Continuity in Definition 3.12 (`main.tex`, line 427)

- **Source text**: Definition 3.12 (`main.tex`, line 427) reads *"Let $\varphi$ be a non-zero $K$-bi-invariant."* (omitting the noun *"continuous function"*), whereas the preceding classical definition (line 422), Theorem 3.13 (line 434), and Theorem 3.14 (line 474) explicitly specify a continuous $K$-bi-invariant function.
- **Resolution in Lean**: `IsWeightedSpherical` ([`SphericalFourier.lean`](Papers/arxiv_2406_03613/SphericalFourier.lean)) includes `Continuous φ` directly, matching lines 422, 434, and 474.

## Source & Attribution

- **Title**: *Weighted Gelfand pairs, weighted spherical Fourier transform and multipliers*
- **Author(s)**: Assèkè Y. Tissinam, Abudulaï Issa, Yaogan Mensah
- **Copyright**: Copyright © 2024 Assèkè Y. Tissinam, Abudulaï Issa, Yaogan Mensah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03613 (`arXiv:2406.03613v2`, submitted 2024-06-05, updated 2024-06-07); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: Formalizes Sections 2.1, 2.2, 3.1, 3.2, and 3.3 of `main.tex` (lines 1–710 up to `\end{document}`).
- **Formalization notes**:
  - In Section 3.2 (Definition 3.12, `main.tex` line 427), the displayed definition of an $\omega$-spherical function omits the noun *"continuous function"* (`"Let \varphi be a non-zero K-bi-invariant."`), whereas lines 422, 434 (Theorem 3.13), and 474 (Theorem 3.14) explicitly require $\varphi$ to be continuous; `IsWeightedSpherical` includes `Continuous φ`.
  - In Section 3.2 (Theorem 3.14, `main.tex` lines 473–479), the eigenfunction characterization omits the normalization hypothesis $\omega(e) = 1$ used on line 482 of the proof. Both the unnormalized general characterization ($\varphi(e) = \omega(e)^{-1}$) and the amended theorem assuming `ω 1 = 1` are formalized, together with verified counterexamples on `(Multiplicative ℝ, ⊥, ω ≡ 2)`.
  - In Section 3.3 (`main.tex` line 615), the proof of Theorem 3.20 selects a single $g \in \mathcal{L}^1_\omega(K \setminus G / K)$ whose spherical Fourier transform vanishes nowhere on $S^b_\omega(G, K)$. Theorem 3.20 itself holds unconditionally and is proved without this step by choosing a test element $g_\varphi$ per $\varphi$, while an explicit counterexample on `(ℝ → Multiplicative (ZMod 2), ⊥, 1)` shows no global non-vanishing $g$ exists in general without second-countability. See `## Formalization Notes`.

## Module Overview

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| [`Weights.lean`](Papers/arxiv_2406_03613/Weights.lean) | Positive continuous weights $\omega$, scaling $\mathcal{M}_\omega$, $\mathcal{M}_{\omega\check{\omega}}$, translation $\Gamma_\omega^s$, $f^\theta$, $\check{f}$, weighted convolution $\ast_\omega$ on $C_c(G, \mathbb{C})$ | `Weight`, `mulWeight`, `mulSymmWeight`, `weightedTranslateFun`, `weightedConvCc` |
| [`Semisimple.lean`](Papers/arxiv_2406_03613/Semisimple.lean) | Classical group algebra $\mathcal{L}^1(G)$, averaging projection $f^\sharp$, classical Gelfand pairs, unimodularity, $L^2$-regular $C^*$-representation, semisimplicity of $L^1(K \setminus G / K)$ | `GroupL1`, `biInvariantAverageCc`, `BiInvariantL1`, `IsClassicalGelfandPair`, `leftRegularL1`, `nonUnitalJacobson_biInvariantL1_eq_bot` |
| [`WeightedGroupAlgebra.lean`](Papers/arxiv_2406_03613/WeightedGroupAlgebra.lean) | Weighted group algebra $\mathcal{L}^1_\omega(G)$, isometric algebra isomorphism $\mathcal{M}_\omega$ with $\mathcal{L}^1(G)$, approximate identity, Definition 2.2 & Theorem 2.3 | `WeightedL1`, `WeightedL1.mulWeightAlgHom`, `IsGroupMultiplier`, `GroupMultiplier`, `isGroupMultiplier_iff_forall_mul_eq` |
| [`WeightedGelfandPair.lean`](Papers/arxiv_2406_03613/WeightedGelfandPair.lean) | Averaging laws (Theorems 3.1–3.2), automorphism invariance (Theorem 3.3), $\mathcal{L}^1_\omega(K \setminus G / K)$, density (Theorem 3.5), weighted Gelfand pairs (Definition 3.6), equivalence with classical pairs, Theorems 3.8, 3.9, and 3.10 | `WeightedBiInvariantL1`, `dense_ccToWeightedL1_biInvariant`, `IsWeightedGelfandPair`, `isWeightedGelfandPair_iff_isClassicalGelfandPair`, `isWeightedGelfandPair_of_involutive_aut`, `integral_mulSymmWeight_eq_integral_inv` |
| [`SphericalFourier.lean`](Papers/arxiv_2406_03613/SphericalFourier.lean) | $\chi_{\varphi,\omega}$, $S_\omega(G, K)$, $S^b_\omega(G, K)$ (Definition 3.12), functional equation (Theorem 3.13), eigenfunction theorem (Theorem 3.14) + counterexamples, character representation (Theorem 3.15), $\mathcal{F}^\omega$ (Definition 3.16), Theorems 3.17 and 3.18 | `IsWeightedSpherical`, `BoundedWeightedSpherical`, `isWeightedSpherical_iff_integral_mul`, `isWeightedSpherical_iff_apply_one_and_weightedConvFun`, `exists_boundedWeightedSpherical_of_character`, `weightedSphericalFourier`, `weightedSphericalFourier_mul`, `weightedSphericalFourier_injective_iff_semisimple` |
| [`Multiplier.lean`](Papers/arxiv_2406_03613/Multiplier.lean) | Multipliers $M(\mathcal{L}^1_\omega(K \setminus G / K))$ (Definition 3.19), nondegeneracy & automatic continuity, Fourier-symbol characterization (Theorem 3.20), $Tf \ast_\omega T'g = T'f \ast_\omega Tg$ (Theorem 3.21), Note 2 counterexample, $\omega(x)=\omega(x^{-1})$ remark, non-abelian witness $(\mathbb{R} \rtimes \{\pm 1\}, \{\pm 1\}, 1 + x^2)$ | `IsPairMultiplier`, `PairMultiplier`, `IsPairMultiplier.continuous`, `isPairMultiplier_iff_existsUnique_symbol`, `pairMultiplier_mul_comm_apply`, `exists_counterexample_no_global_nonvanishing_fourier`, `exists_nonabelian_weightedGelfandPair_witness` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_03613
lake exe axioms --module Papers.arxiv_2406_03613
```
