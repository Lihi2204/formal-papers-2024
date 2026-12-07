# Formalization of *Continuous $K$-biframes in Hilbert spaces* (`arXiv:2402.16573`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes document statement discrepancies observed while formalizing Abdelilah Karara and Mohamed Rossafi, *Continuous $K$-biframes in Hilbert spaces* (`arXiv:2402.16573`, `main.tex`). All four items have compiling counterexamples on genuine Hilbert-space carriers and sharp amended theorems under standard Lean axioms.

---

### 1. Section 3, Remark 3.2 (`main.tex`, lines 127–134)

- **Source statement**: For a mapping $\mathcal{X} : \Omega \to \mathcal{H}$ and $P, Q \in \mathrm{GL}^+(\mathcal{H})$:
  1. if $(\mathcal{X}, \mathcal{X})$ is a continuous $K$-biframe for $\mathcal{H}$, then $\mathcal{X}$ is a continuous frame for $\mathcal{H}$;
  2. if $(\mathcal{X}, P\mathcal{X})$ is a continuous $K$-biframe for $\mathcal{H}$, then $\mathcal{X}$ is a $P$-controlled continuous frame for $\mathcal{H}$;
  3. if $(P\mathcal{X}, Q\mathcal{X})$ is a continuous $K$-biframe for $\mathcal{H}$, then $\mathcal{X}$ is a $(P, Q)$-controlled continuous frame for $\mathcal{H}$.
- **Note**: Because $K \in \mathcal{B}(\mathcal{H})$ is not assumed surjective (or equal to $I_{\mathcal{H}}$), the lower bound $A \|K^* f\|^2$ only controls $f$ modulo $\ker(K^*) = \mathrm{ran}(K)^\perp$ and does not imply a positive lower bound $A' \|f\|^2$ on all of $\mathcal{H}$. The three conclusions hold as continuous **$K$-frames** (respectively $P$-controlled and $(P, Q)$-controlled continuous $K$-frames), or as ordinary/controlled continuous frames when $K$ is surjective (in particular $K = I_{\mathcal{H}}$).
- **Lean counterexample**: `Papers.arxiv_2402_16573.counterexample_remark_3_2` in `Papers/arxiv_2402_16573/Examples.lean` constructs $\mathcal{H} = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), $\Omega = [0, 1]$ with Lebesgue measure, $K = e_0 \otimes e_0^*$, $\mathcal{X}(\omega) \equiv e_0$, and $P = Q = I_{\mathbb{C}^2} \in \mathrm{GL}^+(\mathbb{C}^2)$. Then $(\mathcal{X}, \mathcal{X})$, $(\mathcal{X}, P\mathcal{X})$, and $(P\mathcal{X}, Q\mathcal{X})$ are all Parseval continuous $K$-biframes, whereas $\mathcal{X}$ is neither a continuous frame nor a $P$-controlled or $(P, Q)$-controlled continuous frame (evaluating at $f = e_1$ gives integral $0 < A \|e_1\|^2$ for every $A > 0$).
- **Amended statements**: `InnerProductSpace.isContinuousKBiframeWithBounds_self_iff`, `InnerProductSpace.isControlledContinuousKFrameWithBounds_iff_kbiframe`, `InnerProductSpace.isTwoControlledContinuousKFrameWithBounds_iff_kbiframe`, and `InnerProductSpace.IsContinuousKBiframeWithBounds.isContinuousFrameWithBounds_of_self_of_surjective` in `PaperLib/Analysis/ContinuousFrame/Biframe.lean`.

---

### 2. Section 3, Example 3.3 (`main.tex`, lines 137–171)

- **Source statement**: With orthonormal basis $\{e_i\}_{i=1}^\infty$, $f = (e_1, e_1, e_1, e_2, e_3, \dots)$, $g = (0, e_1, e_1, e_2, e_3, \dots)$, $K e_1 = K e_2 = K e_3 = e_1$, $K e_{k+2} = e_k$ ($k \ge 2$), and partition $\Omega = \bigsqcup_{i=1}^\infty \Omega_i$ ($0 < \mu(\Omega_i) < \infty$):
  1. line 143 writes $\mathcal{X}(\omega) = (\mu(\Omega_i))^{-1} f_i$ and $\mathcal{Y}(\omega) = (\mu(\Omega_i))^{-1} g_i$ on $\Omega_i$, while line 145 integrates $\langle f, f_i \rangle \langle f_i, f \rangle$ without the factor $(\mu(\Omega_i))^{-1}$;
  2. lines 158–159 state that $\mathcal{Y}$ is a continuous $K$-frame with bounds $1$ and $2$, and lines 169–170 state that $(\mathcal{X}, \mathcal{Y})$ is a continuous $K$-biframe with bounds $1$ and $2$.
- **Note**:
  1. For $\int_{\Omega_i} \langle f, \mathcal{X}(\omega) \rangle \langle \mathcal{Y}(\omega), f \rangle \, d\mu$ to cancel $\mu(\Omega_i)$ and equal $\langle f, f_i \rangle \langle g_i, f \rangle$, the normalization factor on $\Omega_i$ must be $(\mu(\Omega_i))^{-1/2}$ rather than $(\mu(\Omega_i))^{-1}$.
  2. With the $(\mu(\Omega_i))^{-1/2}$ normalization, $\|K^* f\|^2 = 2 |\langle f, e_1 \rangle|^2 + \|f\|^2$, whereas $\int_\Omega |\langle f, \mathcal{Y}(\omega) \rangle|^2 \, d\mu = \int_\Omega \langle f, \mathcal{X}(\omega) \rangle \langle \mathcal{Y}(\omega), f \rangle \, d\mu = |\langle f, e_1 \rangle|^2 + \|f\|^2$. Evaluating at $f = e_1$ gives $\|K^* e_1\|^2 = 3$ while the integral equals $2 < 3$, so the lower bound $A = 1$ fails for both $\mathcal{Y}$ and $(\mathcal{X}, \mathcal{Y})$. Replacing $A = 1$ by $A = 2/3$ gives the sharp lower bound since $\frac{2}{3}(2|\langle f, e_1 \rangle|^2 + \|f\|^2) \le |\langle f, e_1 \rangle|^2 + \|f\|^2$ for all $f \in \mathcal{H}$.
- **Lean counterexample & amended statements**: `Papers.arxiv_2402_16573.ex33_not_lower_bound_one` refutes the lower bound $A = 1$ for $(\mathcal{X}, \mathcal{Y})$, while `ex33_isContinuousKFrameWithBounds_left` (bounds $1, 3$), `ex33_isContinuousKFrameWithBounds_right` (bounds $2/3, 2$), and `ex33_isContinuousKBiframeWithBounds` (bounds $2/3, 2$) establish the sharp bounds in `Papers/arxiv_2402_16573/Examples.lean`.

---

### 3. Section 3, Example 3.4 (`main.tex`, lines 172–249)

- **Source statement**: On $\mathcal{S} = \{\mathrm{diag}(a, b) : a, b \in \mathbb{R}\}$ with Frobenius inner product $\langle M, N \rangle = \mathrm{Tr}(M N^T)$ and $\Omega = [0, 1]$ with Lebesgue measure, for $\mathcal{X}(\omega) = \mathrm{diag}(2\omega, 1 - \omega)$, $\mathcal{Y}(\omega) = \mathrm{diag}(3\omega, \omega + 1)$, and $K M = \sqrt{2}\, M$, line 247 states
  \[
    \frac{1}{3} \|K^* M_f\|^2 \le \int_0^1 \langle M_f, \mathcal{X}(\omega) \rangle \langle \mathcal{Y}(\omega), M_f \rangle \, d\omega \le 2 \|M_f\|^2
  \]
  for all $M_f = \mathrm{diag}(a, b) \in \mathcal{S}$, concluding that $(\mathcal{X}, \mathcal{Y})$ is a continuous $K$-biframe with bounds $1/3$ and $2$.
- **Note**: In lines 216–243, the two scalar inner products $\langle M_f, \mathcal{X}(\omega) \rangle = 2\omega a + (1 - \omega) b$ and $\langle \mathcal{Y}(\omega), M_f \rangle = 3\omega a + (\omega + 1) b$ were multiplied entrywise as diagonal matrices rather than as real scalars, omitting the cross-term $(2\omega(\omega + 1) + 3\omega(1 - \omega)) a b = (5\omega - \omega^2) a b$. Integrating the exact scalar product over $[0, 1]$ yields
  \[
    \int_0^1 \langle M_f, \mathcal{X}(\omega) \rangle \langle \mathcal{Y}(\omega), M_f \rangle \, d\omega = 2 a^2 + \frac{13}{6} a b + \frac{2}{3} b^2,
  \]
  whereas $\frac{1}{3} \|K^* M_f\|^2 = \frac{2}{3}(a^2 + b^2)$ and $2 \|M_f\|^2 = 2(a^2 + b^2)$. At $(a, b) = (1, 1)$, the integral is $29/6 > 4 = 2 \|M_f\|^2$ (violating $B = 2$), and at $(a, b) = (2, -3)$, the integral is $1 < 26/3 = \frac{1}{3} \|K^* M_f\|^2$ (violating $A = 1/3$). Since the quadratic form $2 a^2 + \frac{13}{6} a b + \frac{2}{3} b^2$ is positive definite with eigenvalues $\frac{8/3 \pm \sqrt{233/36}}{2} = \frac{16 \pm \sqrt{233}}{12} \in (\frac{1}{18}, 3)$, $(\mathcal{X}, \mathcal{Y})$ is a continuous $K$-biframe with bounds $A = 1/36$ and $B = 3$.
- **Lean counterexample & amended statements**: `Papers.arxiv_2402_16573.ex34_integral_eq` proves the exact quadratic integral formula, `ex34_not_bounds_one_third_two` refutes the bounds $(1/3, 2)$, and `ex34_isContinuousKBiframeWithBounds` establishes the valid bounds $(1/36, 3)$ in `Papers/arxiv_2402_16573/Examples.lean`.

---

### 4. Section 3, Theorem 3.8 (`main.tex`, lines 298–346)

- **Source statement**: Let $\mathcal{T} \in \mathcal{B}(\mathcal{H})$ be invertible on $\mathcal{H}$. Then $(\mathcal{X}, \mathcal{Y})$ is a continuous $K$-biframe for $\mathcal{H}$ with respect to $(\Omega, \mu)$ if and only if $(\mathcal{T}\mathcal{X}, \mathcal{T}\mathcal{Y})$ is a continuous $K$-biframe for $\mathcal{H}$ with respect to $(\Omega, \mu)$.
- **Note**: In lines 319–325 of the proof, the lower bound uses $\|\mathcal{T}^* K^* f\|^2$ in place of $\|K^* \mathcal{T}^* f\|^2$, implicitly commuting $\mathcal{T}^*$ and $K^*$. Without a range-invariance or commutation hypothesis relating $\mathcal{T}$ and $K$, $(\mathcal{T}\mathcal{X}, \mathcal{T}\mathcal{Y})$ is a continuous $(\mathcal{T} K)$-biframe rather than a continuous $K$-biframe; equivalence with the same $K$ holds when $\mathrm{ran}(\mathcal{T} K) = \mathrm{ran}(K)$ (in particular, when $\mathcal{T} K = K \mathcal{T}$ or when $K$ is surjective).
- **Lean counterexample**: `Papers.arxiv_2402_16573.counterexample_theorem_3_8` in `Papers/arxiv_2402_16573/Examples.lean` constructs $\mathcal{H} = \mathbb{C}^2$, $\Omega = [0, 1]$ with Lebesgue measure, $K = e_0 \otimes e_0^*$, $\mathcal{X}(\omega) = \mathcal{Y}(\omega) \equiv e_0$, and the invertible unitary coordinate swap $\mathcal{T}(z_0, z_1) = (z_1, z_0)$. Then $(\mathcal{X}, \mathcal{Y})$ is a Parseval continuous $K$-biframe and $\mathcal{T}$ is invertible, whereas $(\mathcal{T}\mathcal{X}, \mathcal{T}\mathcal{Y})$ evaluates to $0$ against $f = e_0$ while $\|K^* e_0\|^2 = 1$, so $(\mathcal{T}\mathcal{X}, \mathcal{T}\mathcal{Y})$ is not a continuous $K$-biframe.
- **Amended statements**: `Papers.arxiv_2402_16573.isContinuousKBiframeWithBounds_map_clm` (proving that $(\mathcal{T}\mathcal{X}, \mathcal{T}\mathcal{Y})$ is a continuous $(\mathcal{T} K)$-biframe for any bounded linear operator $\mathcal{T}$), `isContinuousKBiframe_map_isUnit_iff_of_range_eq` (proving equivalence for $K$ when $\mathrm{ran}(\mathcal{T} K) = \mathrm{ran}(K)$), and `isContinuousKBiframe_map_isUnit_iff_of_commute` (corollary when $\mathcal{T} K = K \mathcal{T}$) in `Papers/arxiv_2402_16573/Characterization.lean`.

## Source & Attribution

- **Title**: *Continuous K-biframes in Hilbert spaces*
- **Author(s)**: Abdelilah Karara, Mohamed Rossafi
- **Copyright**: Copyright © 2024 Abdelilah Karara, Mohamed Rossafi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16573 (`arXiv:2402.16573v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all definitions, operator constructions, concrete examples, propositions, and theorems of Abdelilah Karara and Mohamed Rossafi, *Continuous $K$-biframes in Hilbert spaces* (`arXiv:2402.16573`, compiled `main.tex`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Shared definitions (`PaperLib.Analysis.ContinuousFrame.Defs`, `PaperLib.Analysis.ContinuousFrame.Biframe`)**: Classical continuous Bessel families, continuous frames, tight and Parseval continuous frames (`Defs`), together with weak measurability (`IsWeaklyMeasurableInner`), continuous $K$-frames, continuous biframes, continuous $K$-biframes (`IsContinuousKBiframeWithBounds`, `IsContinuousKBiframe`), and $P$- and $(P, Q)$-controlled continuous ($K$-)frames (`Biframe`) over an arbitrary scalar field `𝕜` (`[RCLike 𝕜]`, unifying `ℝ` and `ℂ`) and arbitrary measure space `(Ω, μ)`.
- **Preliminaries (`Papers.arxiv_2402_16573.Preliminaries`)**: Positive invertible operators $\mathrm{GL}^+(\mathcal{H})$ (`IsPositiveInvertible`), the bounded Moore–Penrose pseudoinverse $T^+$ for closed-range operators (`pseudoInverse`, uniqueness, range/kernel identities, adjoint compatibility, and agreement with $T^{-1}$ for invertible $T$), and Douglas's range-inclusion theorem (`douglas_range_le_tfae`).
- **Continuous Bessel and weak biframe operators (`Papers.arxiv_2402_16573.BiframeOperator`)**: Off-diagonal integrability from diagonal integrability (`integrable_inner_mul_inner_of_diag`), closed-graph and Banach–Steinhaus uniform $L^1$ boundedness (`exists_l1_norm_bound_of_offDiag_integrable`), Riesz construction of the weak biframe operator $S_{\mathcal{X}, \mathcal{Y}}$ (`biframeOperator`), adjoint and operator-conjugation identities, $L^2(\Omega, \mu)$ analysis and synthesis operators (`analysisOp`, `synthesisOp`, $S_{\mathcal{X}, \mathcal{Y}} = \mathcal{T}_{\mathcal{Y}} \mathcal{T}_{\mathcal{X}}^*$), and self-adjointness, Loewner bounds, and invertibility for continuous biframes.
- **Operator-theoretic characterizations (`Papers.arxiv_2402_16573.Characterization`)**: Symmetry under exchanging $(\mathcal{X}, \mathcal{Y})$ and $(\mathcal{Y}, \mathcal{X})$ (Proposition 3.6), Loewner characterization $S_{\mathcal{X}, \mathcal{Y}} \ge A K K^*$ (Theorem 3.7), transfer under invertible operators and range-invariance equivalence (Theorem 3.8), range-inclusion transfer via Douglas's theorem (Proposition 3.9), closed-range bounded-belowness and orthogonal compression invertibility on $\mathrm{ran}(K)$ (Theorem 3.10), surjectivity from dense-range $K$ and closed-range $T$ (Theorem 3.11), restriction to $\mathrm{ran}(T)$ under $T K = K T$ (Theorem 3.12), invertibility from $(T, T^*)$ $K$-biframes (Theorem 3.13), and co-isometry invariance with identical frame bounds (Theorem 3.14).
- **Concrete examples and counterexamples (`Papers.arxiv_2402_16573.Examples`)**: Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{C})$ partitioned example (Example 3.3), diagonal $2 \times 2$ real matrix example on $[0, 1]$ (Example 3.4), and explicit counterexamples on $\mathbb{C}^2$ backing the sharp hypotheses in `## Formalization Notes`.

### Inner-Product Convention

Mathlib's inner product `⟪u, v⟫_𝕜` is conjugate-linear in the first argument `u` and `𝕜`-linear in the second argument `v`, opposite to the paper's linear-first convention $\langle u, v \rangle$. Consequently, the paper's biframe integrand $\langle f, \mathcal{X}(\omega) \rangle \langle \mathcal{Y}(\omega), f \rangle$ corresponds to `⟪X ω, f⟫_𝕜 * ⟪f, Y ω⟫_𝕜`, and the weak biframe operator $S_{\mathcal{X}, \mathcal{Y}}$ is characterized by `⟪g, biframeOperator 𝕜 μ X Y f⟫_𝕜 = ∫ ω, ⟪X ω, f⟫_𝕜 * ⟪g, Y ω⟫_𝕜 ∂μ`.

## Section-to-Module Map

| Source section / item (`main.tex`) | Lean module | Main declarations (`Papers.arxiv_2402_16573` / `InnerProductSpace`) |
|:--- |:--- |:--- |
| Sec. 2, Def. 2.1 | `PaperLib.Analysis.ContinuousFrame.{Defs,Biframe}` | `IsContinuousBesselWithBound`, `IsContinuousFrameWithBounds`, `IsTightContinuousFrame`, `IsParsevalContinuousFrame`, `IsContinuousKFrameWithBounds` |
| Sec. 2, $\mathrm{GL}^+(\mathcal{H})$, Def. 2.2, Thm. 2.3 | `Papers/arxiv_2402_16573/Preliminaries.lean` | `IsPositiveInvertible`, `pseudoInverse`, `pseudoInverse_unique`, `pseudoInverse_adjoint`, `pseudoInverse_eq_inv_of_isUnit`, `douglas_range_le_tfae` |
| Sec. 2, $\mathcal{T}_{\mathcal{X}}, \mathcal{T}_{\mathcal{X}}^*$; Sec. 3, Def. 3.5 & eq. (3.2) | `Papers/arxiv_2402_16573/BiframeOperator.lean` | `integrable_inner_mul_inner_of_diag`, `biframeOperator`, `biframeOperator_adjoint`, `biframeOperator_comp_left_right`, `analysisOp`, `synthesisOp`, `biframeOperator_eq_synthesisOp_comp_analysisOp`, `IsContinuousBiframeWithBounds.isUnit_biframeOperator` |
| Sec. 3, Def. 3.1 | `PaperLib.Analysis.ContinuousFrame.Biframe` | `IsContinuousKBiframeWithBounds`, `IsContinuousKBiframe`, `IsTightContinuousKBiframe`, `IsParsevalContinuousKBiframe`, `IsContinuousKBiframeBesselWithBound` |
| Sec. 3, Ex. 3.3 & Ex. 3.4 | `Papers/arxiv_2402_16573/Examples.lean` | `ex33_isContinuousKFrameWithBounds_left`, `ex33_isContinuousKFrameWithBounds_right`, `ex33_isContinuousKBiframeWithBounds`, `ex34_integral_eq`, `ex34_isContinuousKBiframeWithBounds` |
| Sec. 3, Prop. 3.6 & Thm. 3.7 | `Papers/arxiv_2402_16573/Characterization.lean` | `isContinuousKBiframeWithBounds_swap_iff_of_operator_eq`, `isContinuousKBiframeWithBounds_swap_iff`, `isContinuousKBiframeWithBounds_iff_loewner` |
| Sec. 3, Thm. 3.8 & Prop. 3.9 | `Papers/arxiv_2402_16573/Characterization.lean` | `isContinuousKBiframeWithBounds_map_clm`, `isContinuousKBiframe_map_isUnit_iff_of_range_eq`, `isContinuousKBiframe_map_isUnit_iff_of_commute`, `isContinuousKBiframeWithBounds_of_range_le` |
| Sec. 3, Thm. 3.10–3.14 | `Papers/arxiv_2402_16573/Characterization.lean` | `biframeOperator_boundedBelow_on_range`, `isUnit_compression_biframeOperator_range`, `surjective_of_isContinuousKBiframe_comp`, `isContinuousKBiframeWithBounds_codRestrict_range`, `isUnit_of_isContinuousKBiframe_comp_and_adjoint`, `isContinuousKBiframeWithBounds_of_coisometry` |
| Sec. 3, Rem. 3.2, Ex. 3.3, Ex. 3.4, Thm. 3.8 notes | `Papers/arxiv_2402_16573/Examples.lean` | `counterexample_remark_3_2`, `ex33_not_lower_bound_one`, `ex34_not_bounds_one_third_two`, `counterexample_theorem_3_8` |
