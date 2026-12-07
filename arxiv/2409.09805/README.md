# On Equilibrium in Control Problems with Applications to Evolution Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Radu Precup and Andrei Stan**, *"On equilibrium in control problems with applications to evolution systems"* (`arXiv:2409.09805v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source `main.tex` of Radu Precup and Andrei Stan, *"On equilibrium in control problems with applications to evolution systems"* (`arXiv:2409.09805v1`), together with machine-checked counterexamples to the literal expressions and the corresponding amended theorems in `namespace Papers.arxiv_2409_09805`.

---

### 1. Lemma 2.3(ii): Existence of a Positive Critical Point of $h(\theta)$

- **Source location**: `arXiv:2409.09805v1`, Section 2.3, Lemma 2.3(ii) (`main.tex`, lines 286–304).
- **Source statement**: Assuming $0 \le a_{11} < 1$ and $0 < a_{22} < 1/T$, part (ii) states that if $h(0) \ge 0$, then there exists $\theta_1 > 0$ such that $h'(\theta_1) = 0$, where
  $$h(\theta) = a_{11} + a_{22}\frac{1 - e^{-\theta T}}{\theta} - 1 - a_{11}a_{22}\frac{1 - e^{-\theta T}}{\theta} + a_{12}a_{21}\frac{e^{\theta T} - 1}{\theta}.$$
- **Note**: Differentiating the integral representation
  $$h(\theta) = a_{11} - 1 + \int_0^T \left((1 - a_{11})a_{22}e^{-\theta s} + a_{12}a_{21}e^{\theta s}\right) ds$$
  gives
  $$h'(\theta) = \int_0^T s\left(a_{12}a_{21}e^{\theta s} - (1 - a_{11})a_{22}e^{-\theta s}\right) ds.$$
  Whenever $a_{12}a_{21} \ge (1 - a_{11})a_{22}$, the integrand is strictly positive on $(0, T]$ for every $\theta > 0$, so $h'(\theta) > 0$ for all $\theta > 0$ and no positive critical point $\theta_1 > 0$ exists (for instance, $T = 1$, $a_{11} = 0$, $a_{12} = 1$, $a_{21} = 1$, $a_{22} = 1/2$ gives $h(0) = 1/2 \ge 0$ and $a_{12}a_{21} = 1 > 1/2 = (1 - a_{11})a_{22}$). Note that conclusion (ii)(b) — that no $\theta \ge 0$ makes $M(\theta)$ convergent to zero — still holds in the regime $a_{12}a_{21} \ge (1 - a_{11})a_{22}$ since $h$ is strictly increasing on $[0, \infty)$ with $h(0) \ge 0$.
- **Lean counterexample**: `Papers.arxiv_2409_09805.counterexample_lemma23_no_pos_critical_point` (`MatricesFixedPoint.lean`).
- **Amended Lean theorems**:
  - `Papers.arxiv_2409_09805.bieleckiParamMatrix_no_critical_point_of_le`: when $a_{12}a_{21} \ge (1 - a_{11})a_{22}$ and $h(0) \ge 0$, $h'(\theta) > 0$ for all $\theta > 0$ and $M(\theta)$ fails to converge to zero for all $\theta \ge 0$.
  - `Papers.arxiv_2409_09805.existsUnique_pos_critical_point_bieleckiCharFun`: when $a_{12}a_{21} < (1 - a_{11})a_{22}$ and $h(0) \ge 0$, there exists a unique $\theta_1 > 0$ with $h'(\theta_1) = 0$.
  - `Papers.arxiv_2409_09805.bieleckiParamMatrix_critical_point_dichotomy`: full characterization of the convergence-to-zero locus $\{\theta \ge 0 : \rho(M(\theta)) < 1\}$ across both regimes, including subcases (a) $h(\theta_1) < 0$ (open interval $(\theta_-, \theta_+)$ between the two positive zeroes of $h$) and (b) $h(\theta_1) \ge 0$ (empty locus).

---

### 2. Section 3.1 / Lemma 3.1: Omitted $S(t)$ Factor on Terminal Integral Terms in $(N_1, N_2)$

- **Source location**: `arXiv:2409.09805v1`, Section 3.1, displayed definition of $(N_1, N_2)$ (`main.tex`, lines 416–423) and Lemma 3.1 (`main.tex`, lines 429–431).
- **Source statement**: Lines 417–422 display
  $$N_1(x, y)(t) = \frac{1}{a}S(t)\left[S(T)x(0) - kS(T)y(0) + kby(0)\right] + \frac{1}{a}\int_0^T S(T - s)(F(x(s), y(s)) - kG(x(s), y(s)))\,ds + \int_0^t S(t - s)F(x(s), y(s))\,ds$$
  and analogously for $N_2(x, y)(t)$, without $S(t)$ multiplying the $\int_0^T$ integral.
- **Note**: Substituting $x(0)$ and $y(0)$ from (3.3) into the mild evolution system $x(t) = S(t)x(0) + \int_0^t S(t - s)F(x(s), y(s))\,ds$ applies $S(t)$ to the entire expression for $x(0)$, yielding $S(t)\int_0^T S(T - s)(\dots)\,ds = \int_0^T S(t + T - s)(\dots)\,ds$ (as written explicitly in Section 3.2 on lines 566 and 572, in Section 4.1 on line 786, and specialized at $t = T$ on lines 468, 474, and 479–483 in the proof of Lemma 3.1). Without the $S(t)$ factor on the $\int_0^T$ term, fixed points of the literal formula need not satisfy either the mild evolution equations or the controllability condition $x(T) - ax(0) = k(y(T) - by(0))$, as seen already on $X = \mathbb{R}$ with $S(t) = e^{-t}\mathrm{id}$, $T = a = b = k = 1$, $F \equiv 1$, and $G \equiv 0$.
- **Lean counterexample**: `Papers.arxiv_2409_09805.counterexample_lemma31_literal_obsOp` (`Observability.lean`).
- **Amended Lean definitions and theorem**: `Papers.arxiv_2409_09805.obsOp₁`, `Papers.arxiv_2409_09805.obsOp₂`, `Papers.arxiv_2409_09805.isFixedPt_obsOp_iff_isMutualControlMildSolution`, and `Papers.arxiv_2409_09805.isFixedPt_obsOp_iff_isMutualControlMildSolution_of_pos`.

---

### 3. Theorem 4.3: Cross-Reference to Condition (ii) of Theorem 3.2 vs. Theorem 4.2

- **Source location**: `arXiv:2409.09805v1`, Section 4.3, Theorem 4.3 (`\label{teorema cu Schauder}`, `main.tex`, lines 934–949).
- **Source statement**: Lines 942–944 assume *"that $\{S(t); t \ge 0\}$ is a compact semigroup and condition (ii) in Theorem `\ref{teorema cu Perov}` [Theorem 3.2] holds."*
- **Note**: Condition (ii) of Theorem 3.2 is the boundedness of $F - kG$ on $X^2$ (without any spectral condition on the semi-observability matrix $M(\theta)$ or restriction on $a$). Under that literal condition, taking $X = \mathbb{R}$, $S(t) = \mathrm{id}$, $T = a = b = k = 1$, $F \equiv 1$, $G \equiv 0$, and $\beta = 0$ satisfies all hypotheses of the literal statement (with $a_{11} = a_{12} = a_{21} = a_{22} = a_{23} = 0$, $a_{13} = 1$), yet every mild solution with $y(0) = 0$ has $y \equiv 0$ and $x(t) = x(0) + t$, violating $x(1) - x(0) = y(1) - y(0)$. As confirmed by line 1065 of the proof (*"From assumption (ii), since the matrix $M(\theta)$ is convergent to zero..."*) and Remark 4.4 (line 1097), the intended hypothesis is condition (ii) of Theorem 4.2 (`\ref{t31}`), namely that there exists $\theta \ge 0$ for which the semi-observability matrix $M(\theta)$ converges to zero.
- **Lean counterexample**: `Papers.arxiv_2409_09805.counterexample_theorem43_literal_perov_cond_ii` (`SemiObservability.lean`).
- **Amended Lean theorems**: `Papers.arxiv_2409_09805.exists_localized_mutualControlMildSolution_semiObservability_schauder` and `Papers.arxiv_2409_09805.exists_mutualControlMildSolution_semiObservability_schauder`.

---

### 4. Proof of Theorem 4.3 and Remark 4.4: Missing Horizon Factor $T$ in Constant $C_1$

- **Source location**: `arXiv:2409.09805v1`, Section 4.3, lines 990–991, equation (4.12) (`\label{r11}`, line 1066), Remark 4.4 (`main.tex`, lines 1090–1101), and Section 4.4 (`main.tex`, lines 1109–1112).
- **Source statement**: Lines 990–991 define
  $$C_1 = \frac{1}{a}C_A(1 + b)k|\beta|_X + C_A\frac{k}{a}Ta_{23} + C_A\left(1 + \frac{1}{a}\right)a_{13},$$
  and Remark 4.4 asserts the localization $|x(t)|_X \le R_1$, $|y(t)|_X \le e^{\theta t}R_2$ whenever $(I - M(\theta))^{-1}[C_1, C_2]^\top \le [R_1, R_2]^\top$.
- **Note**: In lines 976–978, integrating the constant term $a_{13}$ over $[0, T]$ produces $\int_0^T a_{13}\,ds = T a_{13}$, so the third summand of $C_1$ must be $C_A(1 + 1/a)Ta_{13}$ rather than $C_A(1 + 1/a)a_{13}$. With the unscaled constant $C_{1,\mathrm{lit}}$, taking $X = \mathbb{R}$, $S(t) = \mathrm{id}$ ($C_A = 1$), $T = 2$, $a = 2$, $b = 1$, $k = 1$, $\beta = 0$, $\theta = 0$, $F \equiv 1$, $G \equiv 0$ ($a_{13} = 1$, all other $a_{ij} = 0$) gives $C_{1,\mathrm{lit}} = 3/2$ and $(I - M(0))^{-1}[C_{1,\mathrm{lit}}, C_2]^\top = [3, 0]^\top \le [3, 1]^\top$, whereas the unique mild solution with $y(0) = 0$ has $x(t) = 2 + t$ and $|x(2)| = 4 > 3$.
- **Lean counterexample**: `Papers.arxiv_2409_09805.counterexample_remark44_literal_C1` (`SemiObservability.lean`).
- **Amended Lean definition and theorems**: `Papers.arxiv_2409_09805.semiObsConst₁` (`SemiObservabilityCore.lean`), `Papers.arxiv_2409_09805.norm_le_of_isMutualControlMildSolution_semiObservability`, `Papers.arxiv_2409_09805.exists_localized_mutualControlMildSolution_semiObservability_schauder`, and `Papers.arxiv_2409_09805.exists_localized_and_unique_snd_semiObservability_avramescu` (`SemiObservability.lean`).

---

### Minor Proof-Only Display Notes (No Theorem Statement Impact)

- In Section 4.1 (`main.tex`, lines 773 and 786), two intermediate integrand displays contain minor typographical slips (`F(x(s), y(s))ds - kG(x(s), y(s))` with a duplicate `ds` on line 773, and `F(x, y - kG(x, y))` omitting `(s)` and `ds` on line 786), while Lemma 4.1's proof (`main.tex`, lines 801 and 812) uses the intended integrand `(F(x(s), y(s)) - kG(x(s), y(s))) ds`.
- In Theorem 4.2 (`main.tex`, lines 825–855, under the standing assumption $a, b, k > 0$ of Section 1, line 127) and Section 5 case $(\mathrm{c}_1)$ (line 1200), the uniqueness proof under Perov's theorem does not require $b > 0$ because $b$ enters only the constant inhomogeneous shift $(kb/a)S(t)\beta$ in $N_1$; accordingly, `existsUnique_mutualControlMildSolution_semiObservability` and `existsUnique_diffusion_semiObservability_c1` hold for arbitrary $b \in \mathbb{R}$.

## Source & Attribution

- **Title**: *On equilibrium in control problems with applications to evolution systems*
- **Author(s)**: Radu Precup, Andrei Stan
- **Copyright**: Copyright © 2024 Radu Precup, Andrei Stan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09805 (`arXiv:2409.09805v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2409.09805v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

Every section of `arXiv:2409.09805v1` (Sections 1–5) is formalized inside `namespace Papers.arxiv_2409_09805` under standard Lean axioms, without external megatheorem axioms or conditional conjecture hypotheses:

- **Abstract mutual control and vector-metric fixed-point theory** (`MatricesFixedPoint.lean`, Sections 1, 2.3, 2.4):
  - Set-valued mutual fixed-point formulation of coupled control problems (`IsMutualControlSolution`, `IsMutuallyControllable`, `IsSetValuedMutualFixedPt`, `isSetValuedMutualFixedPt_iff_isMutualControlSolution`).
  - Nonnegative matrices convergent to zero (`IsConvergentToZero`), the four-way equivalence between power convergence $M^k \to 0$, spectral radius $\rho(M) < 1$, invertibility of $I - M$ with Neumann series $\sum_{k=0}^\infty M^k$, and entrywise nonnegativity of $(I - M)^{-1}$ (`isConvergentToZero_tfae`), $2 \times 2$ trace-determinant criteria (`isConvergentToZero_fin_two_iff`, `isConvergentToZero_fin_two_entry_iff`), and the Bielecki parameter matrix $M(\theta)$ (`bieleckiParamMatrix`, `bieleckiCharFun`, `bieleckiParamMatrix_critical_point_dichotomy`).
  - Perov's fixed-point theorem on Cartesian products of complete metric spaces (`existsUnique_fixedPt_perov_prod`, `existsUnique_fixedPt_perov_prod_of_isConvergentToZero`) and Avramescu's Krasnoselskii-type product fixed-point theorem (`exists_fixedPt_avramescu`).
- **Mild evolution solutions, compact $C_0$-semigroups, and Bielecki norms** (`EvolutionBielecki.lean`, Sections 2.1, 2.2):
  - Mild solutions on `C(Set.Icc (0 : ℝ) T, X)` over `TauCeti.Semigroups.StronglyContinuousSemigroup X` (`duhamelIcc`, `IsMildEvolutionSolution`, `IsMutualControlMildSolution`).
  - Compact $C_0$-semigroups (`IsCompactSemigroup`), operator-norm continuity on $(0, \infty)$ (`IsCompactSemigroup.continuousOn_realOperator_Ioi`), and Arzelà–Ascoli precompactness of Duhamel integral families (`IsCompactSemigroup.isCompact_closure_image_duhamelIcc`).
  - Bielecki-weighted Banach space `WithBielecki θ T X` with norm $|y|_\theta = \sup_{t \in [0, T]} e^{-\theta t} \|y(t)\|_X$ (`bieleckiNorm`, `withBieleckiCLE`, `isComplete_boundedInitialSlice`).
- **Mutual control and observability** (`Observability.lean`, Section 3):
  - Observability integral operators `(obsOp₁, obsOp₂)` and fixed-point characterization (`isFixedPt_obsOp_iff_isMutualControlMildSolution`, `isFixedPt_obsOp_iff_isMutualControlMildSolution_of_pos`).
  - Parameterized Perov solvability and continuous dependence on $(\alpha, \beta) \in X^2$ (`existsUnique_fixedPt_obsParamOp`, `continuous_fixedPt_obsParamOp`) combined with Schauder's fixed-point theorem on the initial-state subspace $\beta = -\frac{a}{kb}\alpha$ under $\|S(T)\| < \frac{2}{1/a + 1/b}$ (`exists_mutualControlMildSolution_observability`).
- **Mutual control and semi-observability** (`SemiObservabilityCore.lean` and `SemiObservability.lean`, Section 4):
  - Semi-observability integral operators `(semiObsOp₁, semiObsOp₂)` with prescribed initial state $y(0) = \beta$ and fixed-point equivalence (`isFixedPt_semiObsOp_iff_isMutualControlMildSolution_of_pos`).
  - Unique solvability under Lipschitz nonlinearities via Perov's theorem (`existsUnique_mutualControlMildSolution_semiObservability`, valid for arbitrary $b \in \mathbb{R}$).
  - Localized solvability under continuous linear-growth nonlinearities via Schauder's theorem (`norm_le_of_isMutualControlMildSolution_semiObservability`, `exists_localized_mutualControlMildSolution_semiObservability_schauder`, `exists_mutualControlMildSolution_semiObservability_schauder`).
  - Existence, componentwise localization, and second-component uniqueness when $F$ has linear growth and $G$ is Lipschitz via Avramescu's theorem (`existsUnique_snd_fixedPt_semiObsOp₂`, `exists_localized_and_unique_snd_semiObservability_avramescu`, `exists_mutualControlMildSolution_semiObservability_avramescu`).
- **Reaction-diffusion systems on $L^2(\Omega)$** (`DiffusionOperators.lean` and `DiffusionApplication.lean`, Section 5):
  - Formulated on the Dirichlet Laplacian contraction semigroup `TauCeti.PDE.dirichletSemigroupL2 Ω` on `Lp ℝ 2 (volume.restrict (Ω : Set E))` for any bounded open set $\Omega \subset E$ in a finite-dimensional real inner product space $E$ (`TauCeti.PDE.dirichletLaplacianL2 Ω` with domain $\{u \in H_0^1(\Omega) : \Delta u \in L^2(\Omega)\}$).
  - Compactness of `dirichletSemigroupL2 Ω` via Rellich–Kondrachov compactness of $H_0^1(\Omega) \hookrightarrow L^2(\Omega)$ without boundary smoothness assumptions (`isCompactSemigroup_dirichletSemigroupL2`), exact spectral norm decay $\|S(t)\| = e^{-t (\pi/(b-a))^2}$ on bounded intervals (`norm_dirichletSemigroupL2_intervalDomain`), and binary Nemytskii superposition operators `superpositionL2` with Minkowski $L^2$ bounds and Krasnoselskii continuity (`continuous_uncurry_superpositionL2`).
  - Reaction-diffusion mutual control theorems for cases $(\mathrm{c}_1)$, $(\mathrm{c}_2)$, and $(\mathrm{c}_3)$ (`existsUnique_diffusion_semiObservability_c1`, `exists_localized_diffusion_semiObservability_c2`, `exists_localized_and_unique_snd_diffusion_semiObservability_c3`), PDE observability (`exists_diffusion_observability`), and four concrete infinite-dimensional non-vacuity witnesses on $\Omega = (0, 1) \subset \mathbb{R}^1$ (`exists_example_diffusion_c1`, `exists_example_diffusion_c2`, `exists_example_diffusion_c3`, `exists_example_diffusion_observability`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2409_09805'
lake exe axioms --module 'Papers.arxiv_2409_09805'
```
