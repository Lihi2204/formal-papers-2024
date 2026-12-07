# Linear Canonical Space-Time Transform and Convolution Theorems (`arXiv:2405.10990v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, operational properties, Plancherel/Parseval theorems,
derivative formulas, and one-sided and two-sided convolution theorems for the linear canonical
space-time transform (LCST) on $C\ell_{3,1}$-valued signals over $\mathbb{R}^{3,1}$.

## Formalization Notes

During formalization of Yi-Qiao Xu and Bing-Zhao Li, *Linear canonical space-time transform and convolution theorems* (`arXiv:2405.10990v1`, `20240509.tex`), nine algebraic, coordinate-scaling, and normalization discrepancies were identified in compiled statements and proofs. Each discrepancy is demonstrated by a compiling counterexample on genuine non-degenerate $C\ell_{3,1}$ signals and $SL(2, \mathbb{R})$ parameters under standard Lean axioms across `Papers/arxiv_2405_10990/ErrataCounterexamples.lean`, `Papers/arxiv_2405_10990/ErrataConvDisproofs.lean`, and `Papers/arxiv_2405_10990/ErrataTwoSidedDisproofs.lean`, and is resolved in the formalized theorem statements.

### 1. Translation Covariance Chirp Phase (Theorem 2(3), `arXiv:2405.10990v1`)

- **Compiled source**: States
  $$\mathcal{L}_A[f(\boldsymbol{x}-\boldsymbol{y})] (\boldsymbol{w}) = \boldsymbol{e}^{-e_t y_t w_t}\mathcal{L}_A[f] (w_t e_t + \underline{w} - a\underline{y}) \boldsymbol{e}^{i_3\frac{1-a}{b}(\frac{a\underline{y}^2}{2} - \underline{y}\cdot\underline{w})}.$$
- **Note**: Substituting $\boldsymbol{x}' = \boldsymbol{x} - \boldsymbol{y}$ into the spatial kernel gives phase exponent $\frac{a}{2b}(\underline{x}'+\underline{y})^2 + \frac{d}{2b}\underline{w}^2 - \frac{1}{b}(\underline{x}'+\underline{y})\cdot\underline{w}$, which differs from $\frac{a}{2b}\underline{x}'^2 + \frac{d}{2b}(\underline{w}-a\underline{y})^2 - \frac{1}{b}\underline{x}'\cdot(\underline{w}-a\underline{y})$ by $\frac{1-ad}{b}(\frac{a\underline{y}^2}{2} - \underline{y}\cdot\underline{w}) = -c(\frac{a\underline{y}^2}{2} - \underline{y}\cdot\underline{w})$ via $ad - bc = 1$, not $\frac{1-a}{b}$.
- **Counterexample and formalization**: `counterexample_thm4_translation_phase` (`ErrataCounterexamples.lean`) exhibits $A = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} \in SL(2,\mathbb{R})$ ($1-a = 0 \neq -1 = 1-ad$), $\boldsymbol{y} = (0, e_1)$, $\boldsymbol{w} = (0,0)$, and $f = \mathbf{1}_{[0,1]\times[0,1/4]^3}$. The corrected formula is proved in `lcst_translation` and `lcst_translation_eq_neg_c` (`LCSTProperties.lean`).

### 2. Spatial Frequency Partial Derivative Coefficient (Theorem 5(4), `arXiv:2405.10990v1`)

- **Compiled source**: States
  $$\frac{\partial}{\partial w_k}\bigl\{\mathcal{L}_A[f] (\boldsymbol{w})\bigr\} = \bigl[a\mathcal{L}_A[w_k f(\boldsymbol{x})] (\boldsymbol{w}) - \mathcal{L}_A[x_k f(\boldsymbol{x})] (\boldsymbol{w})\bigr] \times \frac{i_3}{b}.$$
- **Note**: Differentiating the spatial kernel $\exp(i_3(\frac{a}{2b}\underline{x}^2 + \frac{d}{2b}\underline{w}^2 - \frac{1}{b}\underline{x}\cdot\underline{w}))$ with respect to $w_k$ multiplies on the right by $(d w_k - x_k)\frac{i_3}{b}$, so the coefficient of $w_k \mathcal{L}_A[f] (\boldsymbol{w})$ is $d$ rather than $a$.
- **Counterexample and formalization**: `counterexample_thm8_freq_deriv_coeff` (`ErrataCounterexamples.lean`) exhibits $A = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \in SL(2,\mathbb{R})$ ($a = 2 \neq 1 = d$), $\boldsymbol{w} = (0, e_1)$, $k = 1$, and the smooth unit Gaussian $f(\boldsymbol{x}) = e^{-x_t^2 - \underline{x}^2}$ satisfying all differentiability, integrability, and moment hypotheses of Theorem 5. The corrected formula is proved in `lcst_freq_deriv_x` (`LCSTDerivatives.lean`).

### 3. Scaling Factor Placement in Rescaled Norm Identity (Lemma 1(2), eq. (28), `arXiv:2405.10990v1`)

- **Compiled source**: States
  $$\left\lvert B \mathcal{L}_A[f] (w_t, \underline{w}b) \right\rvert = \left\lvert \mathcal{F}_{\mathrm{SFT}}\bigl[f(\boldsymbol{x})\boldsymbol{e}^{i_3\frac{a}{2b}\underline{x}^2}\bigr] (\boldsymbol{w}) \right\rvert, \quad B = \frac{1}{(2\pi b)^{3/2}}.$$
- **Note**: By eq. (27), $\mathcal{L}_A[f] (w_t, \underline{w}b) = B \mathcal{F}_{\mathrm{SFT}}[f(\boldsymbol{x}) e^{i_3 \frac{a}{2b}\underline{x}^2}] (\boldsymbol{w}) e^{i_3 \frac{db}{2}\underline{w}^2}$, so taking norms puts $\lvert B \rvert = (2\pi \lvert b \rvert)^{-3/2}$ on the right-hand side (equivalently $\lvert B \rvert^{-1} = (2\pi \lvert b \rvert)^{3/2}$ on the left-hand side).
- **Counterexample and formalization**: `counterexample_lem4_1_norm_scaling` (`ErrataCounterexamples.lean`) exhibits $A = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in SL(2,\mathbb{R})$, $\boldsymbol{w} = (0,0)$, and $f = \mathbf{1}_{[0,1]^4}$. The corrected identities are proved in `lcst_norm_rescaled_eq_sft_norm` and `inv_lcstScale_mul_lcst_norm_rescaled` (`ConvolutionTheorems.lean`).

### 4. Chirp Placement and Non-Commutativity in LCST Convolution (Definition 4, Theorem 7, eqs. (29)–(32), `arXiv:2405.10990v1`)

- **Compiled source**: Defines $(f \odot g)(\boldsymbol{x}) = e^{i_3 \frac{a}{2b}\underline{x}^2}(\tilde{f} \star_M g)(\boldsymbol{x})$ with $\tilde{f}(\boldsymbol{x}) = f(\boldsymbol{x}) e^{i_3 \frac{a}{2b}\underline{x}^2}$ on the left of $(\tilde{f} \star_M g)$, and in eqs. (31)–(32) cancels two same-sign chirps while commuting $e^{i_3 \frac{d}{2b}\underline{w}^2}$ past $C\ell_{3,1}$-valued spectra.
- **Note**: Because $i_3$ anticommutes with $e_t$ and the space-time bivectors $e_{t1}, e_{t2}, e_{t3}$ in $C\ell_{3,1}$, the exponential $e^{i_3 \frac{d}{2b}\underline{w}^2}$ does not commute past general $C\ell_{3,1}$-valued spectra $\mathcal{F}_{\mathrm{SFT}}[g]$, and the inverse quadratic chirp belongs on the right as $(\tilde{f} \star_M g)(\boldsymbol{x}) e^{-i_3 \frac{a}{2b}\underline{x}^2}$.
- **Counterexample and formalization**: `ErrataConvDisproofs.lean` proves the algebraic non-commutation witness `counterexample_df4_1_chirp_commutation`, the direct operator contrast `counterexample_paperLcstConv_ne_lcstConv`, and the explicit Gaussian signal-level disproof `counterexample_thm4_2_left_chirp_gaussian` showing both `paperLcstConv A f g x₀ ≠ lcstConv A f g x₀` and literal failure $\mathcal{L}_A[\mathrm{paperLcstConv}_A(f,g)] (0) \neq \mathcal{L}_A[f] (0)\mathcal{F}_{\mathrm{SFT}}[g] (0)$. The corrected convolution `lcstConv` (`TransformDefs.lean`) and factorization `lcst_lcstConv`, `lcst_lcstConv_chirped` (`ConvolutionTheorems.lean`) place the inverse chirp on the right and account for non-commutativity of $e^{i_3 \frac{d}{2b}\underline{w}^2}$.

### 5. Temporal Scaling and Chirp Placement in Product Theorem (Definition 5, Theorem 8, eqs. (34)–(37), `arXiv:2405.10990v1`)

- **Compiled source**: Defines $(f \otimes g)(\boldsymbol{x}) = e^{i_3 \frac{d}{2b}\underline{x}^2}(\hat{f} \star g)(\boldsymbol{x})$ in eq. (34) with the outer chirp on the left, states
  $$\mathcal{L}_A\Bigl[f(\boldsymbol{x}) g\Bigl(\frac{\boldsymbol{x}}{b}\Bigr)\Bigr] = \frac{1}{(2\pi)^4} (\mathcal{L}_A[f] \otimes \mathcal{F}_{\mathrm{SFT}}[g])$$
  in eq. (35), and commutes $\mathcal{F}_{\mathrm{SFT}}[g] (\boldsymbol{u})$ past $\exp(i_3 \frac{\underline{x}\cdot\underline{u}}{b})$ in eq. (37).
- **Note**: In eq. (37), the Fourier kernel splits as $\exp(-e_t w_t x_t + i_3 \frac{\underline{x}\cdot\underline{u}}{b}) = \exp(-e_t (-x_t) (-w_t)) \exp(i_3 \underline{u} \cdot (\underline{x}/b))$, which reconstructs $g(x_t, +\underline{x}/b)$ rather than scaling the temporal coordinate $x_t$ to $x_t/b$ as written in $g(\boldsymbol{x}/b) = g(x_t/b, \underline{x}/b)$. Moreover, $\exp(i_3 \frac{d}{2b}\underline{w}^2)$ belongs on the right of the spectral convolution in Definition 5 (since $i_3$ does not commute with general $e_t$-valued signals), and eq. (37) requires $\mathcal{F}_{\mathrm{SFT}}[g]$ and $g$ to commute with $i_3$ (and $f(\boldsymbol{x})e^{i_3 \frac{a}{2b}\underline{x}^2}$ to commute with $e_t$).
- **Counterexample and formalization**: `ErrataConvDisproofs.lean` provides two signal-level Gaussian disproofs: `counterexample_thm4_3_temporal_scaling` ($A = \begin{pmatrix} 0 & 2 \\ -1/2 & 0 \end{pmatrix}$, $b = 2$) refutes literal eq. (35) with $g(\boldsymbol{x}/b) = g(x_t/b, \underline{x}/b)$ even when $a = d = 0$, and `counterexample_df4_2_left_chirp_noncomm` ($A = \begin{pmatrix} 0 & 1 \\ -1 & 1 \end{pmatrix}$, $d = 1$) shows that even after repairing temporal scaling to $g(x_t, \underline{x}/b)$, the left-chirp formula `paperLcstProdConv` fails on non-commuting $e_t$-valued Gaussians. The corrected operator `lcstProdConv` (`TransformDefs.lean`) and theorems `lcstProdConv_lcst_sft`, `lcst_mul_spatial_scale` (`MustardAndProductDecompositions.lean`) formalize the repaired product theorem.

### 6. Residual Chirps and $|B_2|^2$ Factor in Two-Sided Convolution (Theorem 10, eq. (45), `arXiv:2405.10990v1`)

- **Compiled source**: States in eq. (45) that $(f \star_N g)(\boldsymbol{x})$ decomposes into the unweighted sum of eight standard convolutions $[f_\pm \star g_\pm^{(\phi_1,\phi_2)}(\dots)]_\pm$ for arbitrary $M_1, M_2 \in SL(2,\mathbb{R})$.
- **Note**: Three distinct issues arise in the proof of Theorem 10:
  1. Scaling the 3D spatial integral by $\underline{u} = \underline{w}/B_2$ after $(2\pi)^{-3} B_2^{-1} \int e^{-i_3(\dots)\cdot \underline{w}/B_2} d^3\underline{w}$ produces a missing Jacobian factor $\lvert B_2 \rvert^2$ (since $\lvert B_2 \rvert^3 \cdot B_2^{-1} = \lvert B_2 \rvert^2$ in amplitude) even when $A_1 = D_1 = A_2 = D_2 = 0$.
  2. When $A_1 \neq 0$ or $A_2 \neq 0$, integrating over $\boldsymbol{w}$ enforces the linear constraints $y_t - x_t \pm z_t = 0$ and $\underline{z} \pm \underline{x} \pm \underline{y} = 0$ while leaving non-vanishing residual quadratic chirp factors $\exp(e_t(\frac{A_1}{2B_1}(y_t^2 - x_t^2 \pm z_t^2) + \frac{A_2}{2B_2}(\pm\underline{x}^2 \pm \underline{y}^2 \pm \underline{z}^2)))$ inside the eight convolution integrands.
  3. Because eq. (42) defines $\lambda_{e_t}(\boldsymbol{w})$ using $e_t$ (which anticommutes with $i_3$) while `twoSidedLcst` places $\mathcal{K}_{i_3}^{M_2}$ on the right, non-zero frequency chirps $D_1 \neq 0$ or $D_2 \neq 0$ fail to cancel in the two-sided convolution integral even when $A_1 = A_2 = 0$ and $\lvert B_2 \rvert^2 = 1$.
- **Counterexample and formalization**: `ErrataTwoSidedDisproofs.lean` proves the signal-level Gaussian disproof `counterexample_thm5_2_missing_B2_sq` ($\lvert B_2 \rvert^2 = 4$, $A_1 = D_1 = A_2 = D_2 = 0$), the pointwise chirp check `counterexample_thm5_2_nonzero_diag`, and the literal Gaussian signal-level disproofs `counterexample_thm5_2_nonzero_A` ($A_1 = 1$, $D_1 = A_2 = D_2 = 0$, $\lvert B_2 \rvert^2 = 1$) and `counterexample_thm5_2_nonzero_D` ($D_1 = 1$, $A_1 = A_2 = D_2 = 0$, $\lvert B_2 \rvert^2 = 1$). `twoSidedLcstConv_eq_eight_chirped_stConv` proves the general $D_1 = D_2 = 0$ decomposition with $|B_2|^2$ and quadratic chirps, and `twoSidedLcstConv_eq_eight_stConv_of_zero_diag` recovers $|B_2|^2 (f \star_M g)(\boldsymbol{x})$ when $A_1 = D_1 = A_2 = D_2 = 0$ (`TwoSidedConvolutionDecomposition.lean`).

### 7. 3D Spatial Kernel Normalization in Two-Sided LCST (Definition 6, Theorem 9, eqs. (39)–(40), `arXiv:2405.10990v1`)

- **Compiled source**: Writes $\mathcal{K}_{i_3}^{M_2}(\underline{x}, \underline{w}) = \frac{1}{\sqrt{2\pi B_2}} \exp(\frac{i_3}{2B_2}(A_2 \underline{x}^2 + D_2 \underline{w}^2 - 2\underline{x}\cdot\underline{w}))$ with the 1D prefactor $(2\pi B_2)^{-1/2}$ in eq. (39), alongside the inverse formula (40) integrating with $\mathcal{K}_{-i_3}^{M_2}(\underline{x}, \underline{w})$.
- **Note**: In 3 spatial dimensions ($\underline{x}, \underline{w} \in \mathbb{R}^3$), Plancherel/Fourier inversion requires $(2\pi \lvert B_2 \rvert)^{-3/2}$ (`lcstScale (M₂ 0 1)`), matching the one-sided 3D kernel in Definition 3. Using the literal 1D prefactor $(2\pi \lvert B_2 \rvert)^{-1/2}$ scales the forward-then-inverse composition in Theorem 9 by $(2\pi \lvert B_2 \rvert)^2 \neq 1$.
- **Counterexample and formalization**: `counterexample_df5_1_spatial_kernel_normalization` (`ErrataTwoSidedDisproofs.lean`) evaluates the literal forward and inverse two-sided operators `paperTwoSidedLcst` and `paperInvTwoSidedLcst` on a unit Gaussian for $M_1 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, $M_2 = \begin{pmatrix} 0 & 2 \\ -1/2 & 0 \end{pmatrix}$, proving `paperInvTwoSidedLcst M₁ M₂ (paperTwoSidedLcst M₁ M₂ h) 0 = (2 * Real.pi * |M₂ 0 1|) ^ 2 • h 0 ≠ h 0`. The repaired 3D kernels `rightKernel`, `rightKernelNeg` (`TransformDefs.lean`) satisfy `twoSidedLcst_inversion` (`ConvolutionTheorems.lean`).

### 8. Redundant $(\csc\alpha)^{3/2}$ Factor in FrSFT Inversion (eq. (18), `arXiv:2405.10990v1`)

- **Compiled source**: States in eq. (18)
  $$f(\boldsymbol{x}) = \frac{(\csc\alpha)^{3/2}}{(2\pi)^4} \int_{\mathbb{R}^{3,1}} \boldsymbol{e}^{e_t w_t t} \mathcal{F}_{rSFT}^\alpha[f] (\boldsymbol{w}) \mathcal{K}_{-i_3}^\alpha(\underline{x},\underline{w})\,d^4\boldsymbol{w},$$
  with $\mathcal{K}_{i_3}^\alpha$ in eq. (17) already carrying $(\csc\alpha)^{3/2}$.
- **Note**: Because both $\mathcal{K}_{i_3}^\alpha$ and $\mathcal{K}_{-i_3}^\alpha$ already carry $\lvert\csc\alpha\rvert^{3/2}$, the spatial change of variables $\underline{u} = \csc(\alpha)\underline{w}$ has Jacobian $\lvert\sin\alpha\rvert^3$ cancelling $\lvert\csc\alpha\rvert^{3/2} \cdot \lvert\csc\alpha\rvert^{3/2} = \lvert\sin\alpha\rvert^{-3}$ identically. Retaining an outer $(\csc\alpha)^{3/2}$ multiplies the recovered signal by $\lvert\csc\alpha\rvert^{3/2} \neq 1$.
- **Counterexample and formalization**: `counterexample_eq25_frsft_inversion` (`ErrataCounterexamples.lean`) exhibits $\alpha = \pi/6$ ($\sin\alpha = 1/2 > 0$) and the smooth unit Gaussian $f(\boldsymbol{x}) = e^{-x_t^2 - \underline{x}^2}$, proving `paperInvFrsft α (frsft α f) 0 = (2 : ℝ) ^ (3 / 2 : ℝ) • f 0 ≠ f 0`. The repaired inverse FrSFT `invFrsft` (`TransformDefs.lean`) satisfies `frsft_inversion` (`LCSTProperties.lean`).

### 9. Spatial Scaling $\sqrt{d}$ vs. $|d|^{3/2}$ for $b = 0$ (Definition 3, unnumbered kernel display, `arXiv:2405.10990v1`)

- **Compiled source**: Defines in the unnumbered right-kernel display (inside an `align*` environment) of Definition 3 the $b = 0$ branch as
  $$\mathcal{K}_{i_3}^A(\underline{x},\underline{w}) = \sqrt{d}\,\boldsymbol{e}^{i_3(\frac{cd}{2}\underline{w}^2)}\delta(\underline{x} - d\underline{w}).$$
- **Note**: In 3 spatial dimensions ($\underline{x}, \underline{w} \in \mathbb{R}^3$), changing variables $\underline{x} = d\underline{w}$ produces Jacobian determinant $\lvert d \rvert^3$, so $L^2$-unitarity and Plancherel/Parseval scaling (Theorems 3–4, eqs. (21)–(22)) require the 3D factor $\lvert d \rvert^{3/2}$ rather than the 1D factor $\sqrt{d}$. Using $\sqrt{\lvert d \rvert}$ scales the $L^2$ norm squared by $\lvert d \rvert^{-2} \neq 1$.
- **Counterexample and formalization**: `counterexample_eq27_b_eq_zero_plancherel` (`ErrataCounterexamples.lean`) exhibits $A = \begin{pmatrix} 1/2 & 0 \\ 0 & 2 \end{pmatrix} \in SL(2,\mathbb{R})$ ($b = 0$, $d = 2$) and the smooth unit Gaussian $f(\boldsymbol{x}) = e^{-x_t^2 - \underline{x}^2}$, proving $\int \lVert \mathrm{paperLcstB0}_A[f] (\boldsymbol{w}) \rVert^2\,d^4\boldsymbol{w} = \frac{1}{4}(2\pi \int \lVert f(\boldsymbol{x}) \rVert^2\,d^4\boldsymbol{x}) \neq 2\pi \int \lVert f(\boldsymbol{x}) \rVert^2\,d^4\boldsymbol{x}$. The repaired $b = 0$ branch in `lcst` (`TransformDefs.lean`) uses $\lvert d \rvert^{3/2}$ and satisfies `lcst_plancherel`, `lcst_parseval`, and `lcst_parseval_sqrt` (`LCSTPlancherel.lean`), while `lcst_inversion` (`LCSTProperties.lean`) covers $b \neq 0$ matching Theorem 1's integral formula.

**Typographical note on eq. (2)**: In the prose immediately following eq. (2) (`20240509.tex`, line 179), the source prints $\epsilon_j = -1$ for both spatial indices $j \in \{1, 2, 3\}$ and $j = t$. In the space-time Clifford algebra $C\ell_{3,1}$ used throughout the rest of the paper (for example $i_3^2 = (e_1 e_2 e_3)^2 = -1$ and $i_{st}^2 = (e_t i_3)^2 = -1$), the spatial signature is $\epsilon_j = +1$ for $j \in \{1, 2, 3\}$ and $\epsilon_t = -1$, as formalized in `SpaceTimeAlgebra.lean`.

**Typographical note on eq. (41)**: In Definition 7 (`20240509.tex`, line 608) and the proof of Theorem 11 (eq. (49), lines 719 and 721), the source omits printing the factor $g(\boldsymbol{z})$ between $\mathcal{K}_{e_t}^{M_1}(w_t, t_1'')$ and $\mathcal{K}_{i_3}^{M_2}(\underline{z}, \underline{w})$; it is printed in lines 645 and 647 of Theorem 10's proof and included in `twoSidedLcstConv` (`TransformDefs.lean`). Similarly, the kernel normalizations in Definitions 2, 3, and 6 use absolute values ($\lvert\csc\alpha\rvert^{3/2}$, $(2\pi\lvert b\rvert)^{-3/2}$, $(2\pi\lvert B_1\rvert)^{-1/2}$, $(2\pi\lvert B_2\rvert)^{-3/2}$), matching the positive-parameter branches identically and extending cleanly to all nonzero parameters.

## Source & Attribution

- **Title**: *Linear canonical space-time transform and convolution theorems*
- **Author(s)**: Yi-Qiao Xu, Bing-Zhao Li
- **Copyright**: Copyright © 2024 Yi-Qiao Xu, Bing-Zhao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10990 (`arXiv:2405.10990v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, and theorem in `20240509.tex` (`arXiv:2405.10990v1`) is formalized in Lean 4 inside `namespace Papers.arxiv_2405_10990` on canonical $C\ell_{3,1}$ (`CliffordAlgebra (TauCeti.realCliffordForm 3 1)`) and $SL(2, \mathbb{R})$ carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with discrepant source statements disproved and proved in sharp corrected form.
- Analytic integral theorems are stated with explicit integrability, square-integrability, and regularity hypotheses (`Integrable`, `MemLp · 2`, `HasDerivAt`, dominated differentiation) required for Bochner integration and Fubini/Plancherel arguments on $\mathbb{R} \times \mathbb{R}^3$. Joint satisfiability of all hypothesis bundles is witnessed on explicit non-commuting $C\ell_{3,1}$ Gaussian signals in `NonVacuityWitnesses.lean`, `TwoSidedProdNonVacuity.lean`, and `TwoSidedNonVacuityWitnesses.lean`.
- Nine algebraic, coordinate-scaling, and normalization discrepancies identified in the source preprint statements are documented in `## Formalization Notes`, refuted by compiling signal-level counterexamples in `ErrataCounterexamples.lean`, `ErrataConvDisproofs.lean`, and `ErrataTwoSidedDisproofs.lean`, and proved in corrected form.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2405_10990/SpaceTimeAlgebra.lean` | Clifford algebra $C\ell_{3,1}$ (`STA`), 16 basis elements, grade projections $\langle h \rangle_k$, principal reverse $\widetilde{h}$, scalar trace $\mathrm{Tr}(h)$, and Hilbert space structure (eqs. (1)–(3), (7)–(10)). |
| `Papers/arxiv_2405_10990/SpaceTimeSplitting.lean` | Orthogonal $\pm$-splitting $h = h_+ + h_-$, circular exponentials $\exp(\alpha e_t)$ and $\exp(\alpha' i_3)$, shifting laws, norm invariance, trace orthogonality, and commutants (eqs. (4)–(6), (12)–(13), Theorem 2(1)). |
| `Papers/arxiv_2405_10990/TransformDefs.lean` | Space-time domain $\mathbb{R} \times \mathbb{R}^3$, canonical `SL(2, ℝ)` parameters, SFT, FrSFT, one-sided and two-sided LCSTs and inverses, space-time convolutions, and the $\mathbb{C}$-linear bridge from $e_t^2 = -1$ (Definitions 1–7). |
| `Papers/arxiv_2405_10990/LCSTProperties.lean` | SFT, FrSFT, and LCST inversion (eqs. (15), (18), Theorem 1), and linearity, modulation, translation, and reflection covariances (Theorem 2). |
| `Papers/arxiv_2405_10990/LCSTPlancherel.lean` | Plancherel inner-product identity (Theorem 3, eq. (21)) and squared and unsquared Parseval identities (Theorem 4, eq. (22)) across all $A \in SL(2, \mathbb{R})$ via Mathlib/PaperLib Fourier Plancherel machinery. |
| `Papers/arxiv_2405_10990/LCSTDerivatives.lean` | Domain and frequency partial derivative formulas (Theorem 5). |
| `Papers/arxiv_2405_10990/ConvolutionTheorems.lean` | Chirp-SFT reduction (Lemma 1), one-sided LCST convolution theorem (Theorem 7), two-sided LCST inversion (Theorem 9), kernel shifting (eq. (43)), and two-sided LCST spectral-product theorem (Theorem 11). |
| `Papers/arxiv_2405_10990/MustardAndProductDecompositions.lean` | Mustard convolution 8-term decomposition (Theorem 6, eqs. (25)–(26)) and modified one-sided LCST spectral-product theorem (Theorem 8). |
| `Papers/arxiv_2405_10990/TwoSidedConvolutionDecomposition.lean` | Eight-term decomposition for the two-sided LCST convolution (Theorem 10, eq. (45)). |
| `Papers/arxiv_2405_10990/GaussianCalculus.lean` | Closed-form $C\ell_{3,1}$ Gaussian Fourier/LCST calculus, trace formulas, and space-time translation invariance lemmas. |
| `Papers/arxiv_2405_10990/NonVacuityWitnesses.lean` | Joint non-vacuity witnesses on non-commuting $C\ell_{3,1}$ Gaussians for Theorems 6, 7, and 8. |
| `Papers/arxiv_2405_10990/TwoSidedGaussBridge.lean` | Signed-split continuous linear map wrappers and slice-SFT/Fubini integrability bridges for two-sided Gaussian convolutions. |
| `Papers/arxiv_2405_10990/TwoSidedProdNonVacuity.lean` | Joint non-vacuity witness for Theorem 11 (`twoSidedLcst_twoSidedLcstConv`). |
| `Papers/arxiv_2405_10990/TwoSidedNonVacuityWitnesses.lean` | Joint non-vacuity witnesses for Theorem 10 (`twoSidedLcstConv_eq_eight_chirped_stConv` and `twoSidedLcstConv_eq_eight_stConv_of_zero_diag`). |
| `Papers/arxiv_2405_10990/ErrataCounterexamples.lean` | Counterexamples on $C\ell_{3,1}$ signals for Formalization notes 1–3 and 8–9 (Theorem 2(3), Theorem 5(4), Lemma 1(2), eq. (18), Definition 3). |
| `Papers/arxiv_2405_10990/ErrataConvDisproofs.lean` | Counterexamples on $C\ell_{3,1}$ Gaussians for Formalization notes 4–5 (Definition 4, Theorem 7, Definition 5, Theorem 8). |
| `Papers/arxiv_2405_10990/ErrataTwoSidedDisproofs.lean` | Counterexamples on $C\ell_{3,1}$ Gaussians for Formalization notes 6–7 (Theorem 10, Definition 6, Theorem 9). |
