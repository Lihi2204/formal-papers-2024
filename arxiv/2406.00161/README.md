# Normed Modules and Stieltjes Integrations on Finite-Dimensional Algebras (`arXiv:2406.00161v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **arXiv:2406.00161v1** (*Normed modules and The Stieltjes integrations of functions defined on finite-dimensional algebras* by Hanpeng Gao, Shengda Liu, Yu-Zhe Liu, and Yucheng Wang).

## Formalization Notes

The following discrepancies between statements in the compiled LaTeX source (`main.tex`, `arXiv:2406.00161v1`) and their sharp mathematical formulations were identified and resolved during formalization. Each entry includes a formalized counterexample on canonical mathematical carriers in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean) together with the amended theorem.

---

### 1. Reversed Order Inequality in Theorem 2.5 (1)

- **Source Location**: `arXiv:2406.00161v1`, Section 2, Theorem 2.5 (1) (line 827 of `main.tex`).
- **Note**: The preprint prints the inequality
  $$\widehat{T}_{(\mathbb{k}, \mu(\mathbb{I}_\Lambda), m)}(|f|) \le \bigl|\widehat{T}_{(\mathbb{k}, \mu(\mathbb{I}_\Lambda), m)}(f)\bigr|,$$
  which reverses the triangle inequality $|\int f| \le \int |f|$.
- **Counterexample**: On $\mathbb{k} = \Lambda = \mathbb{R}$, $\tau = \mathrm{id}_{\mathbb{R}}$, and $\mathbb{I} = [0, 1]$ equipped with Lebesgue measure, take $f = \mathbf{1}_{[0, 1/2]} - \mathbf{1}_{(1/2, 1]} \in L^1([0, 1])$. Then $|\widehat{T}(f)| = 0$, whereas $\widehat{T}(|f|) = 1$.
- **Lean Formalization**:
  - Counterexample: `Papers.arxiv_2406_00161.erratum_1_reversed_abs_counterexample` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean).
  - Adjusted formulation: `Papers.arxiv_2406_00161.erratum_1_repaired` ($|\widehat{T}(f)| \le \widehat{T}(|f|)$) in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean) and `Papers.arxiv_2406_00161.categoricalIntegral_abs_le` in [`Preliminaries.lean`](Papers/arxiv_2406_00161/Preliminaries.lean).

---

### 2. Left-Inverse Measure Preservation and Extension Outside $\mathrm{Im}(\omega)$ in Lemma 3.4 and Theorem 3.5

- **Source Location**: `arXiv:2406.00161v1`, Section 3.1.2, Lemma 3.4 (lines 1006–1019) and Section 3.2.1, Theorem 3.5 (lines 1028–1037; also Theorem 1.2, lines 432–449 of `main.tex`).
- **Note**: When $\omega : \mathbb{I}_1 \hookrightarrow \mathbb{I}_2$ is a measure-preserving injection that is not surjective onto a full-measure subset of $\mathbb{I}_2$, and $\varpi : \mathbb{I}_2 \to \mathbb{I}_1$ is an arbitrary left inverse ($\varpi \circ \omega = \mathrm{id}_{\mathbb{I}_1}$):
  1. Lemma 3.4 states that $\varpi$ also preserves measure and that $\eta \circ \mu_1 \circ \varpi|_{\mathrm{Im}(\omega)}$ defines a measure on $\Sigma(\mathbb{I}_2)$ equal to $\mu_2$. In fact, $(\eta \circ \mu_1)(\varpi(S_2 \cap \mathrm{Im}(\omega))) = \mu_2(S_2 \cap \mathrm{Im}(\omega))$, which agrees with the restriction $\mu_2|_{\mathrm{Im}(\omega)}$ rather than $\mu_2$ whenever $\mu_2(\mathbb{I}_2 \setminus \mathrm{Im}(\omega)) > 0$.
  2. Theorem 3.5 sets $g = f \circ \varpi$ on all of $\mathbb{I}_2$ without extending by $0$ on $\mathbb{I}_2 \setminus \mathrm{Im}(\omega)$. Because $\varpi$ maps $\mathbb{I}_2 \setminus \mathrm{Im}(\omega)$ back into $\mathbb{I}_1$, integrating $f \circ \varpi$ over $\mathbb{I}_2$ adds an extra contribution over $\mathbb{I}_2 \setminus \mathrm{Im}(\omega)$ unless $g$ is defined by zero extension ($g(y) = f(\varpi(y))$ for $y \in \mathrm{Im}(\omega)$ and $g(y) = 0$ for $y \notin \mathrm{Im}(\omega)$).
- **Counterexample**: Take $\mathbb{k} = \Lambda_1 = \Lambda_2 = \mathbb{R}$, $\mathbb{I}_1 = [0, 1]$ and $\mathbb{I}_2 = [0, 2]$ equipped with Lebesgue measure, $\omega : [0, 1] \hookrightarrow [0, 2]$ given by $\omega(x) = x$, left inverse $\varpi(y) = \min(y, 1)$, measurable set $S_2 = (1, 2] \subseteq [0, 2]$, and $f \equiv 1$ on $[0, 1]$. Then $\varpi \circ \omega = \mathrm{id}_{[0, 1]}$ and $\omega$ satisfies Definition 3.3 (`MeasurePreservingVia`), yet:
  - $\mu_2(S_2) = 1 \neq 0 = \mu_1(\varpi(S_2 \cap \mathrm{Im}(\omega)))$,
  - $\int_{[0, 1]} 1 \, d\mu_1 = 1 \neq 2 = \int_{[0, 2]} (1 \circ \varpi) \, d\mu_2$, and
  - $\widehat{T}_1(1) = 1 \neq 2 = \widehat{T}_2(1 \circ \varpi)$.
- **Lean Formalization**:
  - Counterexample: `Papers.arxiv_2406_00161.erratum_2_strict_injection_counterexample` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean).
  - Adjusted formulation: `Papers.arxiv_2406_00161.erratum_2_repaired_zero_extend` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean), together with `Papers.arxiv_2406_00161.lemma_3_4_injection_measure` and `Papers.arxiv_2406_00161.theorem_3_5_categorical` in [`AlgebraIntegrals.lean`](Papers/arxiv_2406_00161/AlgebraIntegrals.lean) (defining $g = \mathrm{extendPushforward}\ \omega\ f$ via zero extension outside $\mathrm{Im}(\omega)$ and relating the measures via `Measure.comap ω μ₂ = ν₁`).

---

### 3. Omitted Monotone Non-Decreasing Hypothesis in Example 4.2 and Equation (4.4)

- **Source Location**: `arXiv:2406.00161v1`, Section 4.2, Example 4.2 (lines 1363–1386) and Section 4.3, Equation (4.4) (lines 1403–1409 of `main.tex`).
- **Note**: In Example 4.2, $\varphi : [0, 1] \to \mathbb{R}$ is assumed only to be an injective absolutely continuous function (without assuming $\varphi$ is monotone non-decreasing), and it is stated that $[a, b] \mapsto \varphi(b) - \varphi(a)$ defines a non-negative measure $\mu_1$ satisfying $(\mathrm{R\text{-}S})\int_0^1 f(x) \, d\varphi(x) = (\mathrm{L})\int_{x_0}^{x_1} f(\varpi(y)) \, d\mu_2(y)$ where $x_0 = \min_x \varphi(x)$ and $x_1 = \max_x \varphi(x)$. Without requiring $\varphi$ to be non-decreasing, a strictly decreasing function has $\varphi(b) - \varphi(a) < 0$ for all $a < b$, failing non-negativity of $\mu_1$ and reversing the sign of the substituted integral.
- **Counterexample**: Take the smooth bijection $\varphi : [0, 1] \to [0, 1]$ defined by $\varphi(x) = 1 - x$ with inverse $\varpi(y) = 1 - y$, so $x_0 = 0$, $x_1 = 1$, and $\varphi'(x) = -1$. Then for all $a < b$, $\varphi(b) - \varphi(a) = -(b - a) < 0$, and for $f \equiv 1$:
  $$(\mathrm{R\text{-}S})\int_0^1 1 \, d\varphi(x) = \int_0^1 1 \cdot \varphi'(x) \, dx = -1 \neq +1 = \int_{x_0}^{x_1} 1(\varpi(y)) \, dy.$$
- **Lean Formalization**:
  - Counterexample: `Papers.arxiv_2406_00161.erratum_3_decreasing_substitution_counterexample` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean).
  - Adjusted formulation: `Papers.arxiv_2406_00161.erratum_3_repaired` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean), together with `Papers.arxiv_2406_00161.example_4_2_hasRiemannStieltjesIntegral`, `Papers.arxiv_2406_00161.section_4_3_substitution_riemannStieltjes`, and `Papers.arxiv_2406_00161.section_4_3_substitution_deriv` in [`StieltjesApplications.lean`](Papers/arxiv_2406_00161/StieltjesApplications.lean) (requiring $\varphi$ to be monotone non-decreasing, or $\varphi'(x) > 0$ in the smooth case).

---

### 4. Missing Norm-Contraction Condition and Direct-Sum Weight Factor in Definition 2.1

- **Source Location**: `arXiv:2406.00161v1`, Section 2.2.1, Definition 2.1 (lines 671–685) and Section 2.2.2, Theorem 2.3 (lines 721–726 of `main.tex`).
- **Note**: Definition 2.1 equips the direct sum $N^{\oplus_p 2^n}$ with an undefined and inverted scalar factor $(\mu_{\mathbb{I}}(\mathbb{I}) / \mu(\mathbb{I}_A))^n$ in line 682 (instead of the normalized subcube weights $w_\delta = \prod_{j=1}^n w_{\delta_j}$) and omits the norm-contraction inequality $\|\delta(x)\| \le \bigl(\sum_\delta w_\delta \|x_\delta\|^p\bigr)^{1/p}$ (requiring only sequential inverse-limit preservation $\delta(\lim x_i) = \lim \delta(x_i)$). Without the contraction inequality on $\delta$, Theorem 2.3 fails even for continuous linear maps $\delta$ preserving limits and fixing $1$.
- **Counterexample**: On $\mathbb{k} = \Lambda = \mathbb{R}$, $\tau = \mathrm{id}_{\mathbb{R}}$, $p = 1$, and $[0, 1]$ split at $1/2$, consider the continuous $\mathbb{R}$-linear projection $\delta((x_{\mathrm{false}}, x_{\mathrm{true}})) = x_{\mathrm{false}}$ on $N = \mathbb{R}$ with $v = 1$. Then $\delta$ preserves $(1, 1) \mapsto 1$ and commutes with all sequential limits, yet admits no continuous linear map $T : L^1([0, 1]) \to \mathbb{R}$ satisfying $T(\mathbf{1}) = 1$ and $T \circ \gamma_{1/2} = \delta \circ T^{\oplus 2}$ (since the left-dyadic indicators $f_u$ satisfy $T(f_u) = 1$ while $\|f_u\|_{L^1} = 2^{-u} \to 0$).
- **Lean Formalization**:
  - Counterexample: `Papers.arxiv_2406_00161.erratum_4_def_2_1_missing_contraction_counterexample` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean).
  - Adjusted formulation: `Papers.arxiv_2406_00161.erratum_4_repaired` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean) and `Papers.arxiv_2406_00161.theorem_2_3_unique_hom` in [`Preliminaries.lean`](Papers/arxiv_2406_00161/Preliminaries.lean) (using normalized subcube weights `I.cubeWeight` and requiring `merge_norm_le`).

---

### 5. Non-Injectivity of Pullback $\widehat{\overline{\varpi}}$ in Lemma 3.2 (1)

- **Source Location**: `arXiv:2406.00161v1`, Section 3.1.1, Lemma 3.2 (1) (lines 963–965 of `main.tex`).
- **Note**: Line 963 states that if $\omega$ is an injection, then $\widehat{\overline{\varpi}}$ (defined on line 957 by $g \mapsto g \circ \omega : \mathbf{S}_{\tau_2}(\mathbb{I}_2) \to \mathbf{S}_{\tau_1}(\mathbb{I}_1)$) is also an injection. Whenever $\mu_2(\mathbb{I}_2 \setminus \mathrm{Im}(\omega)) > 0$, $\widehat{\overline{\varpi}}$ is not injective because it vanishes on functions supported outside $\mathrm{Im}(\omega)$; rather, $\widehat{\overline{\omega}}$ (zero-extension pushforward) is the isometric injection, and $\widehat{\overline{\varpi}}$ is its left inverse.
- **Counterexample**: For the measurable embedding $\omega : [0, 1] \hookrightarrow [0, 2]$, $\omega(x) = x$, the nonzero class $[\mathbf{1}_{(1, 2]}] \in L^1([0, 2])$ satisfies $\|[\mathbf{1}_{(1, 2]}]\|_{L^1} = 1 > 0$ while $\widehat{\overline{\varpi}}([\mathbf{1}_{(1, 2]}]) = 0$.
- **Lean Formalization**:
  - Counterexample: `Papers.arxiv_2406_00161.erratum_5_lemma_3_2_pullback_not_injective` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean).
  - Adjusted formulation: `Papers.arxiv_2406_00161.erratum_5_repaired` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean) and `Papers.arxiv_2406_00161.lemma_3_2_compPullbackLp_extendPushforwardLp` in [`AlgebraIntegrals.lean`](Papers/arxiv_2406_00161/AlgebraIntegrals.lean).

---

### 6. Region Mismatch and Factor-of-4 Volume Scaling for $W_{u,v}$ in Remark 3.8

- **Source Location**: `arXiv:2406.00161v1`, Section 3.3, Remark 3.8 (`main.tex` lines 1225–1248).
- **Note**: Line 1230 defines $W_{u,v} = [u,v]e_1 + [u,v]e_2 + [-(v-u), v-u]a + [u,v]b + [-(v-u), v-u]ab$ and asserts $W_{0,1} = \varpi(\mathbb{I}_B)$, and lines 1235–1248 assert that $(\mathrm{B})\int_{W_{u,v}} (k_1 e_1 + k_2 e_2 + k_4 b) \otimes \mathrm{d}A = (v - u)^4 \frac{v^2 - u^2}{2}(e_1 + e_2 + b)$ (giving $\frac{1}{2}(e_1 + e_2 + b)$ and coordinate sum $\frac{3}{2}$ at $(u, v) = (0, 1)$). Because $W_{u,v}$ has width $2(v - u)$ along the $a$ and $ab$ axes, $\varpi(\mathbb{I}_B) \subsetneq W_{0,1}$, $\mu_A(W_{0,1}) = 4 \neq 1$, and the Bochner integral over $W_{u,v}$ acquires an extra factor of $4$.
- **Counterexample**: On `QuiverAlgA` equipped with induced 5-dimensional Lebesgue measure `quiverMeasureA`:
  - $W_{0,1} \neq \varpi(\mathbb{I}_B)$ (witness $e_1 + a \in W_{0,1} \setminus \varpi(\mathbb{I}_B)$),
  - $\mu_A(W_{0,1}) = 4$, and
  - $(\mathrm{B})\int_{W_{u,v}} (k_1 e_1 + k_2 e_2 + k_4 b)\,d\mu_A = 4(v - u)^4 \frac{v^2 - u^2}{2}(e_1 + e_2 + b)$, which equals $2(e_1 + e_2 + b) \neq \frac{1}{2}(e_1 + e_2 + b)$ with coordinate sum $6 \neq \frac{3}{2}$ at $(u, v) = (0, 1)$.
- **Lean Formalization**:
  - Counterexample: `Papers.arxiv_2406_00161.erratum_6_remark_3_8_regionW_counterexample` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean) and `Papers.arxiv_2406_00161.remark_3_8_bochner_quiverRegionW` in [`QuiverExample.lean`](Papers/arxiv_2406_00161/QuiverExample.lean).
  - Adjusted formulation: `Papers.arxiv_2406_00161.erratum_6_repaired` in [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean), together with `Papers.arxiv_2406_00161.remark_3_8_bochner_quiverAlgA_param` and `Papers.arxiv_2406_00161.remark_3_8_bochner_and_coordSum` in [`QuiverExample.lean`](Papers/arxiv_2406_00161/QuiverExample.lean) (integrating over $[u, v]_A$ and the true image $\varpi([u, v]_B)$).

## Source & Attribution

- **Title**: *Normed modules and The Stieltjes integrations of functions defined on finite-dimensional algebras*
- **Author(s)**: Hanpeng Gao, Shengda Liu, Yu-Zhe Liu, Yucheng Wang
- **Copyright**: Copyright © 2024 Hanpeng Gao, Shengda Liu, Yu-Zhe Liu, Yucheng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00161 (`arXiv:2406.00161v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific definitions, theorems, examples, and instances reside inside `namespace Papers.arxiv_2406_00161`.
- **Coverage & Repairs**: Formalizes all main results across Sections 1–4 of `arXiv:2406.00161v1` (`Definitions 2.1–2.4`, `Theorems 2.3 & 2.5`, `Lemma 3.2`, `Definition 3.3`, `Lemma 3.4`, `Theorem 3.5` / `Theorem 1.2`, `Corollary 3.6` / `Corollary 1.3`, `Example 3.7`, `Remark 3.8`, `Examples 4.1–4.2`, and `Subsections 4.3–4.4`). Where statements in `arXiv:2406.00161v1` require side conditions (norm-contraction and normalized weights in Definition 2.1, order of the absolute-value inequality in Theorem 2.5, injectivity of pushforward vs. pullback in Lemma 3.2, zero-extension outside the image of a non-surjective injection in Lemma 3.4 / Theorem 3.5, ambient box $W_{u,v}$ vs. $\varpi(\mathbb{I}_B)$ in Remark 3.8, and monotone non-decreasing hypotheses for Stieltjes measures and smooth substitutions in Section 4), both the sharp amended theorems and explicit counterexamples on canonical carriers are proved and documented in `## Formalization Notes`.

## Module Organization

| Paper Section | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Root Umbrella | [`../arxiv-2406.00161.lean`](Papers/arxiv_2406_00161/) | Exports all formalized modules for `arXiv:2406.00161v1` |
| Section 2 (`sec:preliminaries`) | [`Preliminaries.lean`](Papers/arxiv_2406_00161/Preliminaries.lean) | Categories $\mathscr{N}^p_\Lambda$ and $\mathscr{A}^p_\Lambda$, initiality of $\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)}$ (`Theorem 2.3`), step filtration $E_u$ (`Definition 2.4`), and Bochner/Lebesgue comparison with properties `(L1)`–`(L6)` (`Theorem 2.5`) |
| Section 3.1–3.2 (`subsect:iso`) | [`AlgebraIntegrals.lean`](Papers/arxiv_2406_00161/AlgebraIntegrals.lean) | Extension/pullback maps (`Lemma 3.2`), measure-preserving injections (`Definition 3.3`, `Lemma 3.4`), main change-of-algebra theorem (`Theorem 3.5` / `Theorem 1.2`), isomorphism corollary (`Corollary 3.6` / `Corollary 1.3`), and joint non-vacuity witness |
| Section 3.3 (`Example 3.7`, `Remark 3.8`) | [`QuiverAlgebras.lean`](Papers/arxiv_2406_00161/QuiverAlgebras.lean) | 5D quiver algebras $A = \mathbb{R}\mathcal{Q}/\langle a - a^2\rangle$ and $B = \mathbb{R}\mathcal{P}$, path-algebra and quotient realizations, isomorphism $\omega : A \xrightarrow{\sim} B$, augmentations, and Jacobian $\det(\mathbf{J}) = 1$ |
| Section 3.3 (`Example 3.7`, `Remark 3.8`) | [`QuiverExample.lean`](Papers/arxiv_2406_00161/QuiverExample.lean) | Region transformations $\varpi(\mathbb{I}_B) \subsetneq I$, categorical and zero-extended integrals `(3.4)`–`(3.6)` evaluating to $3/2$, and parametric vector-valued Bochner integrals in $A$ and $B$ |
| Section 4.2 (`app:RSint`) | [`RiemannStieltjes.lean`](Papers/arxiv_2406_00161/RiemannStieltjes.lean) | Tagged and strictly increasing partitions, Riemann–Stieltjes convergence, equivalence with Lebesgue–Stieltjes integrals for `StieltjesFunction ℝ`, and smooth density convergence |
| Section 4.4 (`app:Lint and Rint`) | [`RiemannIntegrability.lean`](Papers/arxiv_2406_00161/RiemannIntegrability.lean) | `RiemannIntegrableOn01`, boundedness, Darboux–Lebesgue integrability and integral identity on `[0, 1]`, linear closure, and dyadic juxtaposition |
| Section 4.4 (`app:Lint and Rint`) | [`RiemannSubobject.lean`](Papers/arxiv_2406_00161/RiemannSubobject.lean) | Genuine Riemann-integrable subspace `riemannSubmodule`, juxtaposition closure, categorical subobject $R([0,1])$ in $\mathscr{N}^1_{\mathbb{R}}$, injective inclusion, and restricted integral morphism |
| Section 4 (`sect:app`) | [`StieltjesApplications.lean`](Papers/arxiv_2406_00161/StieltjesApplications.lean) | Lebesgue–Stieltjes quantile equivalence (`Example 4.1`), Riemann–Stieltjes identities (`Example 4.2`), substitution rules `(4.3)`–`(4.4)` (`Subsection 4.3`), and Lebesgue/Riemann coincidence (`Subsection 4.4`) |
| Formalization notes & Counterexamples | [`Errata.lean`](Papers/arxiv_2406_00161/Errata.lean) | Genuine-carrier counterexamples and sharp amended theorems for the verified discrepancies in `arXiv:2406.00161v1` |
