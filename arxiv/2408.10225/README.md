# On the Stability of Radical Functional Equation in Modular Space (`arXiv:2408.10225v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Abderrahman Baza and Mohamed Rossafi**, *"On the stability of radical
functional equation in modular space"* (`arXiv:2408.10225v1`). Every definition, proposition,
remark, theorem, and corollary in the compiled source is formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external axiom extensions.

## Formalization Notes

The notes below record localized statement discrepancies encountered while formalizing
Abderrahman Baza and Mohamed Rossafi, *On the stability of radical functional equation in modular
space* (`arXiv:2408.10225v1`, `main.tex`), together with the
corresponding Lean 4 counterexamples and amended statements.

---

### 1. Subconvex Scalar Domain in Section 1, Proposition 1.3 (`main.tex`, line 108)

* **Compiled source location (`arXiv:2408.10225v1`)**: Section 1, Proposition 1.3, second item
  (`main.tex`, line 108): states that if $u_n \xrightarrow{\rho} u$ and $v_n \xrightarrow{\rho} v$,
  then $\alpha u_n + \beta v_n \xrightarrow{\rho} \alpha u + \beta v$, where
  $\alpha + \beta \le 1$ and $\alpha, \beta \ge 1$.
* **Mathematical note**: The inequalities $\alpha \ge 1$, $\beta \ge 1$, and $\alpha + \beta \le 1$
  have no real solution since $\alpha + \beta \ge 2 > 1$, which would render the implication
  vacuous; the intended subconvex scalar domain is $\alpha, \beta \ge 0$ with
  $\alpha + \beta \le 1$.
* **Lean verification and amended statement**:
  `FunctionModular.subconvex_ge_one_empty_and_normModular_witness` in
  `Papers/arxiv_2408_10225/Preliminaries.lean` verifies both that
  $\{(\alpha, \beta) \in \mathbb{R}^2 \mid \alpha + \beta \le 1 \wedge 1 \le \alpha \wedge
  1 \le \beta\} = \emptyset$ and that the repaired subconvex domain is non-vacuously inhabited at
  $(\alpha, \beta) = (1/3, 1/2)$ under `FunctionModular.normModular ℝ ℝ`. The repaired convergence
  statement for arbitrary modulars (without requiring convexity) is proved in
  `FunctionModular.tendsto_smul_add_smul_realModular` (`Preliminaries.lean`) and
  `FunctionModular.tendsto_smul_add_smul` (`PaperLib/Analysis/ModularSpace/Basic.lean`).

---

### 2. Balanced Scalar Contraction in Section 1, Remark 1.4 (`main.tex`, line 114)

* **Compiled source location (`arXiv:2408.10225v1`)**: Section 1, Remark 1.4, first paragraph
  (`main.tex`, line 114): states that if $\rho$ is a convex modular on $Y$ and $|\alpha| \le 1$,
  then $\rho(\alpha u) \le \alpha \rho(u)$.
* **Mathematical note**: For negative scalars $\alpha \in [-1, 0)$ and nonzero $u \in Y$,
  $\rho(\alpha u) > 0$ whereas $\alpha \rho(u) < 0$; the intended factor on the right-hand side is
  $|\alpha| \rho(u)$ (matching the proof of Theorem 2.1 at `main.tex`, line 228, where $|q|$ is
  used).
* **Lean counterexample and amended statement**:
  `FunctionModular.isRealConvexModular_abs_not_smul_le_unabs` in
  `Papers/arxiv_2408_10225/Preliminaries.lean` verifies on $Y = \mathbb{R}$ with the convex modular
  $\rho_0(u) = |u|$ at $\alpha = -1$ ($|\alpha| = 1 \le 1$) and $u = 1$ that
  $\rho_0(\alpha u) \le \alpha \rho_0(u)$ fails ($1 \not\le -1$). The sharp bound
  $\rho(\alpha u) \le |\alpha| \rho(u)$ is proved in
  `FunctionModular.IsRealConvexModular.map_smul_le_of_abs_le_one` (`Preliminaries.lean`) and
  `FunctionModular.map_smul_le_of_norm_le_one` (`PaperLib/Analysis/ModularSpace/Basic.lean`).

---

### 3. Power-Control Corollary in Section 2 (`main.tex`, lines 253–263)

* **Compiled source location (`arXiv:2408.10225v1`)**: Section 2, Corollary 2.2 (`main.tex`,
  lines 253–263): states that for $\theta > 0$ and $p > s \log_2(\tau^2 / 2)$, if
  $\phi : \mathbb{R} \to Y_\rho$ satisfies
  $$\rho\!\left(\phi(x) + \phi(y) + \phi(z) - q\,\phi\!\left(\sqrt[s]{\frac{x^s + y^s + z^s}{q}}\right)\right)
    \le \theta(|z|^p + |y|^p + |z|^p),$$
  then there exists a unique radical mapping $A : \mathbb{R} \to Y_\rho$ such that
  $$\rho(\phi(x) - A(x)) \le \frac{(2 + 2^{p/s})\tau^2}{2(2^{p/s + 1} - \tau^2)}\,|x|^p.$$
* **Mathematical note**: Specializing Theorem 2.1 to the homogeneous control
  $\alpha(x, y, z) = \theta(|x|^p + |y|^p + |z|^p)$ on an odd mapping
  $\phi : \mathbb{R} \to Y_\rho$ in a $\rho$-complete convex $\Delta_2$-modular space requires
  $|x|^p + |y|^p + |z|^p$ in place of the typographical $|z|^p + |y|^p + |z|^p$, retains the
  standing oddness assumption on $\phi$ from Theorem 2.1, and multiplies the right-hand error
  estimate by the factor $\theta$. Without the factor $\theta$ on the right-hand side, scaling
  $\phi$ and $\theta$ together violates the claimed bound even for smooth odd mappings.
* **Lean counterexample and amended statement**:
  `RadicalFunctionalEquation.not_exists_radicalMapping_corollary22_without_theta` (and its real
  form `not_exists_radicalMapping_corollary22_without_theta_real`) in
  `Papers/arxiv_2408_10225/Delta2Stability.lean` constructs on $Y = \mathbb{R}$ with
  $\rho(u) = |u|$ ($\tau = 2$, $s = 3$, $q = 1$, $p = 4 > 3 \log_2(2^2 / 2) = 3$, $\theta = 120$)
  the odd mapping $\phi(x) = 20 x |x|^3$, proves all hypotheses of the corollary hold, and proves
  no $(3, 1)$-radical mapping $A$ satisfies the $\theta$-omitted bound. The sharp amended result
  with factor $\theta$ is proved in
  `RadicalFunctionalEquation.existsUnique_radicalMapping_rpow_of_hasDelta2`
  (`Delta2Stability.lean`).

---

### 4. Oddness Hypothesis and Error-Series Arguments in Section 3 (`main.tex`, lines 266–283)

* **Compiled source location (`arXiv:2408.10225v1`)**: Section 3, Theorem 3.1 (,
  `main.tex`, lines 266–283, and proof step at line 287).
* **Mathematical note**: At the opening step of the proof (`main.tex`, line 287), substituting
  $y = x$ and $z = -2^{1/s} x$ into `\eqref{Eq-5}` yields
  $2\phi(x) + \phi(-2^{1/s} x) - q\phi(0)$, which equals $2\phi(x) - \phi(2^{1/s} x) - q\phi(0)$
  when $\phi$ is odd (matching Theorem 2.1), alongside the standing assumptions used at lines 293,
  311, and 316 that $Y_\rho$ is a $\rho$-complete convex modular space with the Fatou property;
  additionally, `\eqref{Eq-7}` (line 279) prints $\alpha(2^{j/s} x, 2^{j/s}, 2^{(j+1)/s})$ in place
  of $\alpha(2^{j/s} x, 2^{j/s} x, -2^{(j+1)/s} x)$ (derived in the proof at line 319 and matching
  `\eqref{Eq-6}`). Without oddness of $\phi$, a positively homogeneous non-odd map can make
  $\alpha(x, x, -2^{1/s} x)$ vanish identically for $x \ge 0$ while remaining far from every
  radical mapping.
* **Lean counterexample and amended statement**:
  `RadicalFunctionalEquation.not_exists_radicalMapping_without_odd` and
  `RadicalFunctionalEquation.not_exists_radicalMapping_without_odd_modular` in
  `Papers/arxiv_2408_10225/WithoutDelta2.lean` define on $(\mathbb{R}, |\cdot|)$ ($s = 3$, $q = 1$)
  the positively $1/2$-homogeneous mapping $\phi(x) = \sqrt{x}$ for $x \ge 0$ and
  $\phi(x) = -2^{5/6}\sqrt{-x}$ for $x < 0$ with exact defect gauge
  $\alpha(x, y, z) = |\phi(x) + \phi(y) + \phi(z) - \phi(\sqrt[3]{x^3 + y^3 + z^3})|$, verify all
  hypotheses of Theorem 3.1 except oddness, and prove that no $(3, 1)$-radical mapping $A$
  satisfies the error bound. The repaired stability theorem without $\Delta_2$ is proved in
  `RadicalFunctionalEquation.existsUnique_radicalMapping_without_delta2` (`WithoutDelta2.lean`).

---

### 5. Fatou Property, Self-Map Invariance, and Finite Orbit Diameter in Section 4, Theorem 4.1 (`main.tex`, lines 401–410)

* **Compiled source location (`arXiv:2408.10225v1`)**: Section 4, Theorem 4.1 (`main.tex`,
  lines 401–410, citing Khamsi 2008, *Fixed Point Theory Appl.*, Art. ID 916187).
* **Mathematical note**: When restating Khamsi's modular quasi-contraction theorem (Theorem 2.4 of
  Khamsi 2008), `main.tex` omits the Fatou property of $\rho$, the self-map invariance
  $T(C) \subseteq C$ needed to form iterates $T^n(x)$ in $C$, nonnegativity $K \ge 0$, and the
  finiteness condition $\delta_\rho(x) < \infty$ at the end of line 407 (subsequently used at
  line 479). Without the Fatou property, the $\rho$-limit $\omega \in C$ of $T^n(x)$ need not be a
  fixed point of $T$ even on a finite-valued $\Delta_2$-modular on $\mathbb{R}$.
* **Lean counterexample and amended statement**:
  `FunctionModular.exists_quasiContraction_not_fixedPt_without_fatou` in
  `PaperLib/Analysis/ModularSpace/Sharpness.lean` equips $Y = \mathbb{R}$ with the finite
  modular $\rho_{\mathrm{jump}}(u) = |u|$ for $|u| < 1$ and $2|u|$ for $|u| \ge 1$ ($Y_\rho =
  \mathbb{R}$, $\rho$-complete, $\Delta_2$ with $\tau = 4$, failing the Fatou property), sets
  $C = \{0\} \cup \{2^{-n} \mid n \in \mathbb{N}\}$ and $T(0) = 1$, $T(x) = x / 2$ for $x \ne 0$,
  and proves that $T$ is a $(1/2)$-quasi-contraction on $C$ with $\delta_\rho(1) = 1 < \infty$,
  $T^n(1) = 2^{-n} \xrightarrow{\rho} 0 \in C$, $\rho(0 - T(0)) = 2 < \infty$, and
  $\rho(1 - T(0)) = 0 < \infty$, while $T(0) = 1 \ne 0$. Khamsi's theorem under the Fatou property
  is proved in `FunctionModular.khamsi_quasiContraction_fixedPoint`
  (`PaperLib/Analysis/ModularSpace/FixedPoint.lean`) and specialized in
  `RadicalFunctionalEquation.modular_quasiContraction_fixedPoint`
  (`Papers/arxiv_2408_10225/FixedPointStability.lean`).

---

### 6. Standing Convexity/Fatou Hypotheses and Oddness of $\phi$ in Section 4, Theorem 4.2 (`main.tex`, lines 412–506)

* **Compiled source location (`arXiv:2408.10225v1`)**: Section 4, Theorem 4.2 (`main.tex`,
  lines 412–422, and proof lines 429, 442, 454, 458, 471, and 486).
* **Mathematical note**: The proof relies on convexity and the Fatou property of $\rho$ to lift
  Sadeghi's weighted modular $\hat{\rho}$ to a complete convex modular with the Fatou property
  (lines 429, 442, 458, 471, 486), and uses oddness of $\phi$ at line 454 when rewriting
  $\phi(x) + \phi(x) + \phi(-2^{1/s} x)$ as $2\phi(x) - \phi(2^{1/s} x)$. Without oddness of
  $\phi$, the conclusion fails even on $(\mathbb{R}, |\cdot|)$.
* **Lean counterexample and amended statement**:
  `RadicalFunctionalEquation.theorem42_counterexample_without_odd` in
  `Papers/arxiv_2408_10225/FixedPointStability.lean` proves that the positively $1/2$-homogeneous
  non-odd mapping on $(\mathbb{R}, |\cdot|)$ with $\tau = 2$, $s = 3$, $q = 1$, and
  $L = 2^{-5/6} \in (0, 1)$ satisfies every stated hypothesis of Theorem 4.2 while no $(3, 1)$-radical
  mapping $\hat{\phi}$ satisfies $\rho(\phi(x) - \hat{\phi}(x)) \le \frac{1}{2(1 - L)}
  \alpha(x, x, -2^{1/3} x)$. The repaired fixed-point stability theorem is proved via
  `FunctionModular.weightedFunModular` and Khamsi's theorem in
  `RadicalFunctionalEquation.existsUnique_radicalMapping_fixedPoint`
  (`FixedPointStability.lean`).

## Source & Attribution

* **Title**: *On the stability of radical functional equation in modular space*
* **Authors**: Abderrahman Baza and Mohamed Rossafi
* **Copyright**: Copyright © 2024 Abderrahman Baza, Mohamed Rossafi (retained under the Creative
  Commons Attribution 4.0 International license)
* **Source**: [https://arxiv.org/abs/2408.10225](https://arxiv.org/abs/2408.10225) — formalized
  from `arXiv:2408.10225v1` (`math.FA`, 2024-08-01)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Section 5 of the CC BY 4.0 legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2408_10225/`,
  `Papers/arxiv_2408_10225.lean`, and `README.md` constitute an AI-generated Lean 4
  formalization adapted from the preprint `arXiv:2408.10225v1`, translating its definitions,
  statements, and proofs into machine-checked Lean 4 code and recording localized statement repairs
  in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Mathematical Scope

The paper studies the generalized Hyers–Ulam stability of the radical functional equation
$$\phi(x) + \phi(y) + \phi(z) = q\,\phi\!\left(\sqrt[s]{\frac{x^s + y^s + z^s}{q}}\right)$$
for odd integers $s \ge 3$ (generalized in Lean to arbitrary odd $s \in \mathbb{N}$) and nonzero
real scalars $q$ satisfying $|q| \le 1$, for mappings $\phi : \mathbb{R} \to Y_\rho$ valued in a
Nakano–Musielak modular space $Y_\rho$:

1. **Nakano–Musielak modular spaces and fixed-point theory** (`PaperLib.Analysis.ModularSpace`):
   Extended-real and finite real-valued modulars and convex modulars on vector spaces over
   $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, linear-subspace structure of the modular space
   $Y_\rho$, $\rho$-convergence, $\rho$-Cauchy sequences, $\rho$-completeness, the Fatou property,
   and $\Delta_k$/$\Delta_2$-conditions; concrete realizations including power-of-norm modulars
   $\|u\|^p$ ($p \ge 1$), the exponential Orlicz sequence modular $\sum_{n=0}^\infty (e^{|u_n|} - 1)$,
   Nakano's variable-exponent sequence modular $\sum_{n=0}^\infty |u_n|^{n+1}$ (failing $\Delta_2$),
   and a piecewise modular on $\mathbb{R}$ failing the Fatou property; Khamsi's 2008 modular
   quasi-contraction fixed-point theorem (with a sharpness counterexample showing the Fatou
   property is indispensable); and Sadeghi's Luxemburg-type weighted function-space modular
   $\hat{\rho}$.
2. **Real odd roots, modular preliminaries, and radical functional equation** (Section 1):
   Sign-preserving real odd $s$-th root `Real.oddRoot` (bundled as an order isomorphism and
   homeomorphism of $\mathbb{R}$), finite real-valued modular bridges, modular convergence under
   translations and subconvex combinations, Remark 1.4's monotonicity, convex Jensen, scalar
   contraction, non-$\Delta_2$ scaling failure, and $\tau_k \ge k$ lower bound, and Proposition 1.5
   establishing $\phi(\sqrt[s]{x^s + y^s}) = \phi(x) + \phi(y)$ for solutions of the radical
   equation.
3. **Direct-method stability under the $\Delta_2$-condition** (Section 2):
   Existence and uniqueness of a radical approximant $A : \mathbb{R} \to Y_\rho$ via the
   contractive dyadic sequence $2^n \phi(x / 2^{n/s})$ in any $\rho$-complete convex
   $\Delta_2$-modular space (without requiring the Fatou property), together with the homogeneous
   power-control specialization for $p > s \log_2(\tau^2 / 2)$.
4. **Direct-method stability without the $\Delta_2$-condition** (Section 3):
   Existence and uniqueness of a radical approximant $A : \mathbb{R} \to Y_\rho$ via the
   expansive dyadic sequence $2^{-n} \phi(2^{n/s} x)$ in any $\rho$-complete convex modular space
   with the Fatou property, without assuming any $\Delta_2$-condition.
5. **Fixed-point stability via quasi-contractions** (Section 4):
   Existence and uniqueness of the radical approximant $\hat{\phi} : \mathbb{R} \to Y_\rho$ proved
   via Sadeghi's weighted function-space modular $\hat{\rho}$ and Khamsi's modular
   quasi-contraction fixed-point theorem applied to $(\Lambda g)(x) = \frac{1}{2} g(2^{1/s} x)$.
6. **Infinite-dimensional non-norm and non-$\Delta_2$ domain witnesses**:
   Explicit non-degenerate instantiations on $(\ell^2(\mathbb{N}, \mathbb{R}), \|u\|_2^2)$
   ($\tau = 4 > 2$, failing $1$-homogeneity) and on Nakano's variable-exponent sequence space
   $\sum_{n=0}^\infty |u_n|^{n+1}$ (failing $\Delta_2$ for all $\tau$).

Localized statement discrepancies in `arXiv:2408.10225v1` are documented in
`## Formalization Notes` alongside compiling counterexamples and amended statements.

## Section-to-Module Mapping

| Paper section (`arXiv:2408.10225v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Reusable modular space & fixed-point foundations | `PaperLib.Analysis.ModularSpace` (`Basic`, `Instances`, `FixedPoint`, `Sharpness`) | `FunctionModular`, `FunctionModular.IsConvex`, `FunctionModular.space`, `FunctionModular.nakanoVarSeqModular`, `FunctionModular.khamsi_quasiContraction_fixedPoint`, `FunctionModular.weightedFunModular` |
| Abstract & Section 1 (Eq. 1.1, Proposition 1.5) | `Papers.arxiv_2408_10225.RadicalEquation` | `Real.oddRoot`, `Real.oddPowHomeomorph`, `RadicalFunctionalEquation.IsRadicalMapping`, `RadicalFunctionalEquation.IsRadicalMapping.map_oddRoot_pow_add_pow` |
| Section 1 (Definitions 1.1–1.2, Proposition 1.3, Remark 1.4) | `Papers.arxiv_2408_10225.Preliminaries` | `FunctionModular.IsRealModular`, `FunctionModular.IsRealConvexModular`, `FunctionModular.tendsto_add_const_realModular`, `FunctionModular.tendsto_smul_add_smul_realModular`, `FunctionModular.nakanoVarSeqModular_tendsto_not_smul_gt_one` |
| Section 2 (Theorem 2.1, Corollary 2.2) | `Papers.arxiv_2408_10225.Delta2Stability` | `RadicalFunctionalEquation.existsUnique_radicalMapping_of_hasDelta2`, `RadicalFunctionalEquation.existsUnique_radicalMapping_rpow_of_hasDelta2`, `RadicalFunctionalEquation.not_exists_radicalMapping_corollary22_without_theta` |
| Section 3 (Theorem 3.1) | `Papers.arxiv_2408_10225.WithoutDelta2` | `RadicalFunctionalEquation.existsUnique_radicalMapping_without_delta2`, `RadicalFunctionalEquation.not_exists_radicalMapping_without_odd` |
| Section 4 (Theorem 4.1 [Khamsi 2008], Theorem 4.2) | `Papers.arxiv_2408_10225.FixedPointStability` | `RadicalFunctionalEquation.modular_quasiContraction_fixedPoint`, `RadicalFunctionalEquation.existsUnique_radicalMapping_fixedPoint`, `RadicalFunctionalEquation.theorem42_counterexample_without_odd` |
| Non-norm & non-$\Delta_2$ domain witnesses | `Papers.arxiv_2408_10225.DomainWitnesses` | `RadicalFunctionalEquation.exists_nonNorm_delta2_rpow_witness`, `RadicalFunctionalEquation.existsUnique_lpSubcubic_fixedPoint`, `RadicalFunctionalEquation.exists_nonDelta2_nakano_witness` |
| Umbrella export | `Papers.arxiv_2408_10225` | Re-exports all paper and modular-space modules |
