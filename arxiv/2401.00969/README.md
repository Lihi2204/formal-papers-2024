# Weaving Continuous Generalized Frames for Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hafida Massit, Mohamed Rossafi, and Choonkil Park**, *"Weaving continuous generalized frames for operators"* (`arXiv:2401.00969v1`).

## Formalization Notes

The notes below record four statement discrepancies encountered while formalizing **Hafida Massit, Mohamed Rossafi, and Choonkil Park**, *"Weaving continuous generalized frames for operators"* (`arXiv:2401.00969v1`). Each entry cites the compiled TeX source (`main.tex`, `arXiv:2401.00969v1`), explains the mathematical discrepancy, links to a machine-checked counterexample on genuine separable Hilbert spaces with closed-range $L$, and links to the amended Lean theorem.

Routine formalization conventions — measurability of subsets $\mathcal{J} \subseteq \mathfrak{A}$ and operator families, explicit closed-range hypothesis on $L$ in Proposition 2.10, and non-negativity $G \ge 0$ in Theorem 2.11 — are made explicit quietly in theorem signatures and are not listed below as formalization notes.

---

### 1. Lemma 2.6 (`main.tex`, lines 207–228, `arXiv:2401.00969v1`)

- **Compiled statement**: Let $\chi = \{\chi_{\varsigma}\}_{\varsigma \in \mathfrak{A}}$ and $\xi = \{\xi_{\varsigma}\}_{\varsigma \in \mathfrak{A}}$ be continuous $g$-Bessel sequences. If there exists $\gamma > 0$ such that $S_{\xi,\chi}(f) \ge \gamma \Vert L^{\ast} f \Vert$, then $\chi$ and $\xi$ are $L$-$g$-frames.
- **Note**: First, $S_{\xi,\chi}(f) \in \mathcal{H}$ is a vector (not a real number, and $S_{\xi,\chi}$ need not be self-adjoint when $\xi \ne \chi$); line 216 of the proof immediately uses the norm inequality $\Vert S_{\xi,\chi}(f) \Vert \ge \gamma \Vert L^{\ast} f \Vert$. Second, even under $\Vert S_{\xi,\chi}(f) \Vert \ge \gamma \Vert L^{\ast} f \Vert$, only $\chi$ is guaranteed to be a continuous $L$-$g$-frame: line 227 notes $S_{\xi,\chi}^{\ast} = S_{\chi,\xi}$, which preserves the operator norm $\Vert S_{\chi,\xi} \Vert = \Vert S_{\xi,\chi} \Vert$ globally, but pointwise lower-bounding $\Vert S_{\xi,\chi} f \Vert$ by $\gamma \Vert L^{\ast} f \Vert$ does not lower-bound $\Vert S_{\chi,\xi} f \Vert$ by $\gamma' \Vert L^{\ast} f \Vert$.
- **Counterexample (`Papers.arxiv_2401_00969.exists_counterexample_lemma2_6_asymmetric` in `Errata.lean`)**: Take $\mathcal{H} = \mathcal{H}_{\varsigma} = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), $(\mathfrak{A}, \mu) = (\mathrm{Unit}, \text{counting measure})$, $L(x_0, x_1) = (x_0, 0)$ (orthogonal projection with closed range), $\chi_0(x_0, x_1) = (0, x_0)$, and $\xi_0(x_0, x_1) = (0, x_1)$. Both $\chi$ and $\xi$ are $1$-$g$-Bessel families, and $S_{\xi,\chi}(x_0, x_1) = \xi_0^{\ast} \chi_0(x_0, x_1) = (0, x_0)$, so $\Vert S_{\xi,\chi} f \Vert = \vert x_0 \vert = \Vert L^{\ast} f \Vert$ ($\gamma = 1$) for all $f \in \mathbb{R}^2$. However, for $e_0 = (1, 0)$, $\int \Vert \xi_{\varsigma} e_0 \Vert^2\,d\mu = 0$ while $\Vert L^{\ast} e_0 \Vert^2 = 1$, so $\xi$ is not a continuous $L$-$g$-frame.
- **Amended statements (`AtomicAndWeaving.lean`)**:
  - `Papers.arxiv_2401_00969.isContinuousLGFrame_of_opNorm_contGMixedFrameCLM_ge`: under $\Vert S_{\xi,\chi} f \Vert \ge \gamma \Vert L^{\ast} f \Vert$, $\chi$ is a continuous $L$-$g$-frame.
  - `Papers.arxiv_2401_00969.isContinuousLGFrame_pair_of_opNorm_contGMixedFrameCLM_ge`: adding the symmetric bound $\Vert S_{\chi,\xi} f \Vert \ge \gamma' \Vert L^{\ast} f \Vert$ yields that both $\chi$ and $\xi$ are continuous $L$-$g$-frames.

---

### 2. Proposition 2.7 (`main.tex`, lines 231–254, `arXiv:2401.00969v1`)

- **Compiled statement**: Let $\chi, \xi, \chi', \xi'$ be $g$-Bessel sequences with bounds $B_1, B_2, B_3, B_4$. If $\Vert (S_{\chi,\chi'}^{\mathcal{J}} + S_{\xi,\xi'}^{\mathcal{J}^c}) f \Vert \ge \gamma \Vert L^{\ast} f \Vert$ ($\gamma > 0$) for all $\mathcal{J} \subseteq \mathfrak{A}$ and $f \in \mathcal{H}$, then both $(\chi', \xi')$ and $(\chi, \xi)$ (printed as repeated $\{\chi'_{\varsigma}\}, \{\xi'_{\varsigma}\}$ on line 234, with line 253 invoking $(S_{\chi,\chi'}^{\mathcal{J}} + S_{\xi,\xi'}^{\mathcal{J}^c})^{\ast} = S_{\chi',\chi}^{\mathcal{J}} + S_{\xi',\xi}^{\mathcal{J}^c}$ for the second pair) are woven continuous $L$-$g$-frames.
- **Note**: As in Lemma 2.6, the hypothesis $\Vert (S_{\chi,\chi'}^{\mathcal{J}} + S_{\xi,\xi'}^{\mathcal{J}^c}) f \Vert \ge \gamma \Vert L^{\ast} f \Vert$ implies that $(\chi', \xi')$ are woven continuous $L$-$g$-frames (lines 243–251), whereas taking adjoints on line 253 does not transfer the pointwise lower bound relative to $\Vert L^{\ast} f \Vert$ to $S_{\chi',\chi}^{\mathcal{J}} + S_{\xi',\xi}^{\mathcal{J}^c}$, so $(\chi, \xi)$ need not be woven continuous $L$-$g$-frames.
- **Counterexample (`Papers.arxiv_2401_00969.exists_counterexample_prop2_7_asymmetric` in `Errata.lean`)**: On $\mathcal{H} = \mathcal{H}_{\varsigma} = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) over $(\mathrm{Unit}, \text{counting measure})$ with $L(x_0, x_1) = (x_0, 0)$, set $\chi_0 = \xi_0 = ((x_0, x_1) \mapsto (0, x_1))$ and $\chi'_0 = \xi'_0 = ((x_0, x_1) \mapsto (0, x_0))$. For every $\mathcal{J} \subseteq \mathrm{Unit}$ and $f \in \mathbb{R}^2$, $(S_{\chi,\chi'}^{\mathcal{J}} + S_{\xi,\xi'}^{\mathcal{J}^c}) f = S_{\chi,\chi'} f = (0, x_0)$, so $\Vert (S_{\chi,\chi'}^{\mathcal{J}} + S_{\xi,\xi'}^{\mathcal{J}^c}) f \Vert = \Vert L^{\ast} f \Vert$ ($\gamma = 1$). Nevertheless, $(\chi, \xi)$ fails the $L$-$g$-frame lower bound at $e_0 = (1, 0)$ and is therefore not woven.
- **Amended statements (`AtomicAndWeaving.lean`)**:
  - `Papers.arxiv_2401_00969.isWovenContinuousLGFrame_of_opNorm_mixed_sum_ge`: proves $(\chi', \xi')$ are woven continuous $L$-$g$-frames.
  - `Papers.arxiv_2401_00969.isWovenContinuousLGFrame_both_of_opNorm_mixed_sum_ge`: proves both $(\chi', \xi')$ and $(\chi, \xi)$ are woven when the symmetric bound on $S_{\chi',\chi}^{\mathcal{J}} + S_{\xi',\xi}^{\mathcal{J}^c}$ also holds.

---

### 3. Theorem 2.11 (`main.tex`, lines 335–358, `arXiv:2401.00969v1`)

- **Compiled statement**: Let $\chi$ be a continuous $g$-Bessel sequence and $\Phi$ be an approximate $L$-dual (resp. $L$-dual) of $\chi$ with $0 < t < 1$ and upper $g$-Bessel bound $D$. If $\xi$ satisfies $(\int_{\mathfrak{A}} \Vert (\chi_{\varsigma} - \xi_{\varsigma}) f \Vert^2\,d\mu(\varsigma))^{1/2} \le G \Vert L f \Vert$ for all $f \in \mathcal{H}$ and $\sqrt{DG} < 1 - t$ (resp. $DG < 1$), then $\Phi$ is an approximate $L$-dual of $\xi$.
- **Note**: In the hypothesis $(\int \Vert (\chi_{\varsigma} - \xi_{\varsigma}) f \Vert^2\,d\mu)^{1/2} \le G \Vert L f \Vert$, the square root is already taken on the left-hand side, so $G$ bounds the unsquared $L^2$-norm while $D$ bounds the squared $L^2$-norm $\int \Vert \Phi_{\varsigma} g \Vert^2\,d\mu \le D \Vert g \Vert^2$. Cauchy–Schwarz on line 351 therefore gives $\Vert S_{\Phi,\chi} f - S_{\Phi,\xi} f \Vert \le \sqrt{D}\,G \Vert L f \Vert$ rather than $\sqrt{DG}\,\Vert L f \Vert$. Under the printed condition $\sqrt{DG} < 1 - t$ (or $DG < 1$ for an exact $L$-dual), $\sqrt{D}\,G$ can exceed $1 + t$, violating approximate $L$-duality for every $t' \in (0, 1)$.
- **Counterexamples (`Errata.lean`)**:
  - Exact $L$-dual branch (`Papers.arxiv_2401_00969.exists_counterexample_thm2_11_exact_dual`): On $\mathcal{H} = \mathbb{R}$ over $(\mathrm{Unit}, \text{counting measure})$ with $L = I$, take $\Phi_0 = \frac{1}{2} I$ ($D = \frac{1}{4}$), $\chi_0 = 2 I$ ($S_{\Phi,\chi} = I$), and $\xi_0 = -I$ ($G = 3$). Then $DG = \frac{3}{4} < 1$, yet $S_{\Phi,\xi} = -\frac{1}{2} I$ and $\Vert L(1) - S_{\Phi,\xi}(1) \Vert = \frac{3}{2} > 1 = \Vert L(1) \Vert$, so $\Phi$ is not an approximate $L$-dual of $\xi$.
  - Approximate $L$-dual branch (`Papers.arxiv_2401_00969.exists_counterexample_thm2_11_approx_dual`): On the same carrier with $L = I$, take $\Phi_0 = \frac{1}{4} I$ ($D = \frac{1}{16}$), $\chi_0 = 3 I$ ($S_{\Phi,\chi} = \frac{3}{4} I$, rate $t = \frac{1}{4}$), and $\xi_0 = -5 I$ ($G = 8$). Then $\sqrt{DG} = \frac{\sqrt{2}}{2} < \frac{3}{4} = 1 - t$, yet $\Vert L(1) - S_{\Phi,\xi}(1) \Vert = \frac{9}{4} > 1 = \Vert L(1) \Vert$, so $\Phi$ is not an approximate $L$-dual of $\xi$.
- **Amended statements (`DualityAndPerturbation.lean`)**:
  - `Papers.arxiv_2401_00969.isApproxContinuousLDual_of_perturbation`: under $\sqrt{D}\,G < 1 - t$, $\Phi$ is an approximate $L$-dual of $\xi$ with rate $t + \sqrt{D}\,G$.
  - `Papers.arxiv_2401_00969.isApproxContinuousLDual_of_isContinuousLDual_perturbation`: under $\sqrt{D}\,G < 1$, an exact $L$-dual $\Phi$ of $\chi$ is an approximate $L$-dual of $\xi$.

---

### 4. Theorem 2.12 (`main.tex`, lines 361–379, `arXiv:2401.00969v1`)

- **Compiled statement**: Let $\chi, \xi$ be $(A, B)$ woven continuous $L$-$g$-frames, $K \in B(\mathcal{H})$, and $K_{\varsigma}, K'_{\varsigma} \in B(\mathcal{H}_{\varsigma})$. If there exist $0 < \alpha < \beta < \infty$ such that $\alpha \Vert F_{\varsigma} \Vert \le \Vert K_{\varsigma} F_{\varsigma} \Vert$ and $\Vert K'_{\varsigma} F_{\varsigma} \Vert \le \beta \Vert F_{\varsigma} \Vert$ for all $\varsigma \in \mathfrak{A}$ and $F_{\varsigma} \in \mathcal{H}_{\varsigma}$, then $\{\chi'_{\varsigma} = K_{\varsigma} \chi_{\varsigma} K\}_{\varsigma}$ and $\{\xi'_{\varsigma} = K'_{\varsigma} \xi_{\varsigma} K\}_{\varsigma}$ are woven continuous $K^{\ast} L$-$g$-frames with universal bounds $\alpha^2 A$ and $\beta^2 B \Vert K \Vert^2$ (and woven continuous $L$-$g$-frames with bounds $\alpha^4 A$ and $\beta^2 B \Vert K \Vert^2$ when $K L^{\ast} = L^{\ast} K$ and $\alpha \Vert F \Vert \le \Vert K F \Vert$).
- **Note**: Aside from minor notation typos in line 361 ($f$ for $F_{\varsigma}$, $\xi_{\varsigma} = K'_{\varsigma} \xi'_{\varsigma} K$, and $T^{\ast} L$ for $K^{\ast} L$, clarified by lines 369 and 376 of the proof), the statement assumes only the lower bound on $K_{\varsigma}$ and only the upper bound on $K'_{\varsigma}$, whereas lines 370–371 of the proof use $\Vert K_{\varsigma} \Vert \le \beta$ and line 376 uses $\alpha \Vert v \Vert \le \Vert K'_{\varsigma} v \Vert$. Without $\alpha \Vert v \Vert \le \Vert K'_{\varsigma} v \Vert$, $K'_{\varsigma} = 0$ satisfies all stated hypotheses while destroying the lower weaving bound at $J = \emptyset$; without $\Vert K_{\varsigma} v \Vert \le \beta \Vert v \Vert$, scaling $K_{\varsigma}$ arbitrarily violates the stated upper bound $\beta^2 B \Vert K \Vert^2$ at $J = \mathfrak{A}$. (Note also that when $\Vert K \Vert$ is sufficiently small, e.g.\ $K = 0$ or $K = \frac{1}{10} I$ with $\alpha = 1$, $\beta = 2$, $\beta^2 B \Vert K \Vert^2 < \alpha^2 A$, so the universal upper bound satisfying $A' \le B'$ is $\max(\beta^2 B \Vert K \Vert^2, \alpha^2 A)$, which equals $\beta^2 B \Vert K \Vert^2$ in Part 2 whenever $L \ne 0$ since $\alpha \Vert F \Vert \le \Vert K F \Vert$ and $L \ne 0$ imply $\alpha \le \Vert K \Vert$ and $\alpha \le \beta$.)
- **Counterexamples (`Errata.lean`)**:
  - Omitted lower bound on $K'_{\varsigma}$ (`Papers.arxiv_2401_00969.exists_counterexample_thm2_12_missing_lower`): On $\mathcal{H} = \mathcal{H}_{\varsigma} = \mathbb{R}$ over $(\mathrm{Unit}, \text{counting measure})$ with $L = K = I$, $\chi = \xi = I$ ($(1, 1)$-woven), $\alpha = 1$, $\beta = 2$, $K_0 = I$, and $K'_0 = 0$, the printed hypotheses hold, yet $\xi' = 0$ is not a continuous $K^{\ast} L$-$g$-frame and $(\chi', \xi')$ is not woven.
  - Omitted upper bound on $K_{\varsigma}$ (`Papers.arxiv_2401_00969.exists_counterexample_thm2_12_missing_upper`): With the same data except $K_0 = 3 I$ and $K'_0 = I$, the printed hypotheses hold, yet $\int_{\mathrm{Unit}} \Vert \chi'_{\varsigma}(1) \Vert^2\,d\mu = 9 > 4 = \beta^2 B \Vert K \Vert^2 \Vert 1 \Vert^2$, giving a counterexample to the stated universal bounds $(\alpha^2 A, \beta^2 B \Vert K \Vert^2)$.
- **Amended statements (`DualityAndPerturbation.lean`)**:
  - `Papers.arxiv_2401_00969.isWovenContinuousLGFrameWithBounds_comp_op` and `Papers.arxiv_2401_00969.isWovenContinuousLGFrameWithBounds_comp_commute`: impose the two-sided uniform bounds $\alpha \Vert v \Vert \le \Vert T_i(\varsigma)(v) \Vert \le \beta \Vert v \Vert$ ($i = 1, 2$) and establish universal weaving bounds $(\alpha^2 a, \max(\beta^2 b \Vert T \Vert^2, \alpha^2 a))$ and $(\alpha^4 a, \max(\beta^2 b \Vert T \Vert^2, \alpha^4 a))$.

## Source & Attribution

- **Title**: *Weaving continuous generalized frames for operators*
- **Author(s)**: Hafida Massit, Mohamed Rossafi, and Choonkil Park
- **Copyright**: Copyright © 2024 Hafida Massit, Mohamed Rossafi, and Choonkil Park (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2401.00969v1 (`arXiv:2401.00969v1`, `math.FA`, submitted January 1, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2401.00969.lean` and `Papers/arxiv-2401.00969/` together with `README.md` constitute an AI-generated formalization adapted from `arXiv:2401.00969v1`, translating the paper's definitions, statements, and proofs into machine-checked Lean 4 and recording formalization notes in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Foundations

All formalizable definitions, lemmas, propositions, theorems, and corollaries in Sections 1–2 of `arXiv:2401.00969v1` (compiled up to `\end{document}`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero open-conjecture hypotheses.

### Carriers and Standing Conventions

- **Hilbert spaces and scalar field**: Results are proved over an arbitrary `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) on complete inner product spaces `H` and measurable fiber families `K : A → Type*` (`∀ ς, H →L[𝕜] K ς`) over an arbitrary measure space `(A, μ)`.
- **Direct integral and weak measurability**: The Hilbert direct integral $(\int_{\mathfrak{A}}^{\oplus} \mathcal{H}_{\varsigma}\,d\mu(\varsigma))_{L^2}$ is modeled as the quotient `InnerProductSpace.FiberDirectIntegralL2` of square-integrable Dixmier weakly measurable sections (`IsSquareIntegrableFiberSection` relative to a countable dense measurable fiber sequence `IsMeasurableFiberSeq 𝕜 e`, corresponding to the paper's standing separability of $\mathcal{H}_{\varsigma}$).
- **Closed-range operator $L$**: Where the proof uses range closedness of $L \in B(\mathcal{H})$ (specifically Proposition 2.10, reconstructing an exact $L$-dual from an approximate $L$-dual via the pseudoinverse on $\mathrm{ran}(L)$), `IsClosed (LinearMap.range (L : H →ₗ[𝕜] H) : Set H)` is included explicitly; results whose proofs hold for arbitrary $L \in B(\mathcal{H})$ omit that restriction.
- **Joint infinite-dimensional witness**: `Papers.arxiv_2401_00969.exists_joint_nonvacuous_continuous_weaving_lp_Icc` jointly inhabits the main hypotheses on the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) over $([0, 1], \mathrm{Lebesgue})$ with a non-invertible closed-range operator `lpTailProj ℝ` and distinct position-varying families $\chi_{\varsigma} = (1 + \varsigma) L^*$, $\xi_{\varsigma} = (2 - \varsigma) L^*$.

## Section-to-Module Mapping

| Source section (`arXiv:2401.00969v1`) | Items covered | Lean module |
|:--- |:--- |:--- |
| Section 1: Introduction and preliminaries (`main.tex` lines 82–135) | Continuous frames, Bessel/tight/Parseval frames, continuous $L$-frames, continuous $g$-frames and $g$-Bessel families, $L^2$ direct integral, $g$-synthesis/$g$-analysis/$g$-frame/mixed $g$-frame operators, Loewner order bounds, frame-operator invertibility, continuous $L$-$g$-frames | `PaperLib.Analysis.ContinuousFrame` (`DirectIntegral`, `Defs`, `Operators`) |
| Section 2: Atomic $g$-families & weaving (`main.tex` lines 142–290) | Definitions 2.1–2.4, Theorem 2.5, Lemma 2.6, Proposition 2.7, Theorem 2.8(1)–(2) | `Papers.arxiv_2401_00969.AtomicAndWeaving` |
| Section 2: Approximate $L$-duals, operator stability, erasure & perturbations (`main.tex` lines 292–482) | Definition 2.9, Proposition 2.10, Theorem 2.11, Theorem 2.12, Corollary 2.13(1)–(2), Proposition 2.14, Corollary 2.15, Definition 2.16, Theorem 2.17, Corollary 2.18, infinite-dimensional joint witness | `Papers.arxiv_2401_00969.DualityAndPerturbation` |
| Statement discrepancy counterexamples | Standing-assumption-compliant counterexamples for Lemma 2.6, Proposition 2.7, Theorem 2.11, and Theorem 2.12 | `Papers.arxiv_2401_00969.Errata` |
| Paper umbrella export | Re-exports all paper modules | `Papers.arxiv_2401_00969` |
