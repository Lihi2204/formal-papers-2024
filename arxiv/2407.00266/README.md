# Vector-Valued Robust Stochastic Control (`arXiv:2407.00266v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Cialenco and Gabriela Kováčová, *Vector-valued robust stochastic
control* (`arXiv:2407.00266v1`), proved exclusively under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Vector-valued robust stochastic control*
- **Author(s)**: Igor Cialenco, Gabriela Kováčová
- **Copyright**: Copyright © 2024 Igor Cialenco, Gabriela Kováčová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00266 (`arXiv:2407.00266v1`); DOI: https://doi.org/10.1137/24m1673930; SIAM Journal on Financial Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers Sections 2–5 of `arXiv:2407.00266v1`, including the controlled
  stochastic dynamics, cone-induced vector preorders and set relations on conditional $L^1$ spaces,
  existence/uniqueness/non-existence of static and dynamic ideal-point suprema, weak and strong
  set-valued Bellman principles under general preorders and under the component-wise partial order,
  dynamic upper-image Bellman equations, the two-period binomial tree rectangular vs.
  non-rectangular counterexample (including Tables 1–4), and the decoupled multi-portfolio loss
  representation.
- **Statement discrepancies**: As detailed in [Formalization Notes](#formalization-notes) and verified by compiling
  counterexamples in `ErrataDensityAndUpperImage.lean` and `ErrataNonBorelCone.lean`, conditional
  expectation compatibility (Lemma 2.1) and $L^1$ upper-image dynamic programming
  (Proposition 4.7) require two-sided bounded Radon–Nikodym ratios
  (`BoundedDensityRatio`) and Borel measurability of non-closed ordering cones, and the polyhedral
  ideal-point supremum witness in Lemma 2.6 takes values in
  $\mathscr{L}_t(\mathbb{R}^d)$ rather than $\mathscr{L}_t(C)$.

## Module Map

### Paper Modules (`Papers/arxiv_2407_00266/`, `namespace Papers.arxiv_2407_00266`)

- `Papers/arxiv_2407_00266.lean`: Root entry module re-exporting all six paper modules.
- `Papers/arxiv_2407_00266/Setup.lean`: Section 2 controlled Markov decision dynamics (`nextState`,
  `rollout`, `consControl`, `IsAdmissibleFrom`, `measurable_rollout`), bounded-density conditional
  expectation (`BoundedDensityRatio`, `condExpQ`, `condExpQ_mono_properCone`,
  `condExpQ_mono_pointedCone` for Lemma 2.1), and conditional-$L^1$ supremum
  calculus (`invariantSup_a`–`invariantSup_d_lpMeas` for Lemma 2.3,
  `ex_supremum_no_vsup_lp`, `ex_supremum_halfspace_nonunique_lp`, and
  `ex_supremum_halfspace_hyperplane` for Example 2.4,
  `cone1_inter_nonempty` for Lemma 2.5, `cone2_sufficient_iInter` and
  `cone2_sufficient_vsup` for Lemma 2.6, `fin2_solid_cone_classification` and
  `fin2_exists_vsup` for Remark 2.7, `vsup_mono` for Lemma 2.8, and
  `supt_succ_invariant_add`/`supt_succ_invariant_sub` for Lemma 2.9).
- `Papers/arxiv_2407_00266/BellmanPreorder.lean`: Section 3 dynamic programming under a vector
  preorder (`AssumVSup` for Assumption 1, `IsPreorderRectangular` and
  `isPreorderRectangular_eq_of_salient` for Definition 3.4 and Remark 3.5,
  `valueSet`, `oneStepRecSet`, `backwardValueSet`, weak Bellman principles `bellman1_preLe`,
  `bellman1_curlyLe`, `bellman0_1_preLe`, `bellman0_1_curlyLe` for Theorems 3.2 and
  3.3, and strong Bellman principles `bellman2_preLe`, `bellman2_curlyLe`,
  `bellman3_preLe`, `bellman3_curlyLe`, `bellman4` for Theorems 3.6–3.8).
- `Papers/arxiv_2407_00266/ComponentwiseDP.lean`: Section 4 component-wise dynamic programming
  (`orthant_lpVsupSet_eq_singleton`, `orthant_vsup_coord_ae`, and `orthantSel` for
  Lemma 4.1, `lpRealSup`, `IsMRectangular`, and
  `isMRectangular_iff_isPreorderRectangular` for the Section 4 definition of $m$-rectangularity and
  Lemma 4.4, `bellman_comp_weak` and `bellman_comp_strong` for Corollary 4.6, and
  `upperImageValueSet`, `bellman_comp2_subset`, `bellman_comp2_eq_of_isMRectangular`,
  `upperImage_bellman_subset`, and `upperImage_bellman_eq` for Proposition 4.7).
- `Papers/arxiv_2407_00266/BinomialExample.lean`: Section 5 two-period binomial model
  (`BinomialOmega`, `binomialFiltration`, `binomialQ`, `binomialQ0`, `binomialQ_isMRectangular`,
  `not_binomialQ0_isMRectangular`, `condExpQ_binomialStratPhi_table3`,
  `condExpQ_binomialStratPsi_table4`, `binomial_valueSet_full`, `binomial_valueSet_indep`,
  `binomial_indep_strict_bellman_inclusions`, `binomial_pareto_minimizers_and_nonvacuity`, and
  `condExpQ_decoupledPortfolioLoss_coord_ae` / `condExpQ_decoupledPortfolioLoss_zero_ae`).
- `Papers/arxiv_2407_00266/ErrataDensityAndUpperImage.lean` and
  `Papers/arxiv_2407_00266/ErrataNonBorelCone.lean`: Compiling counterexamples and proof-method
  witnesses documented in [Formalization Notes](#formalization-notes).

### Shared Library Prerequisite Modules (`PaperLib/`)

- `PaperLib/MeasureTheory/Function/ConvexCondExp.lean`: Finite-dimensional Jensen and conditional
  expectation preservation for general Borel convex sets (`Convex.integral_mem_of_isProbabilityMeasure`,
  `Convex.condExp_mem_of_finiteDimensional`) and continuous linear conditional expectation operators
  under bounded-ratio measure equivalence (`MeasureTheory.condExpLpEquivCLM`).
- `PaperLib/Optimization/Conic/VectorPreorder.lean`: Bijection between vector preorders/partial
  orders and pointed/salient convex cones, Hamel set relations (`SetPreLe`, `SetCurlyLe`), VOP
  upper images and Pareto minimizers, and cone-valued conditional $L^1$ cones (`MeasureTheory.lpMeasCone`,
  `MeasureTheory.lpConeLe`).
- `PaperLib/Optimization/Conic/IdealSupremum.lean`: Static and conditional-$L^1$ ideal-point
  vector suprema (`PointedCone.IsVectorSup`, `PointedCone.vsupSet`, `MeasureTheory.lpIsVectorSup`,
  `MeasureTheory.lpVsupSet`), choice-invariance calculus, and solid-cone upper-bound existence.
- `PaperLib/Optimization/Conic/PolyhedralSupremum.lean`: Polyhedral dual-independent ideal-point
  suprema, complete 2D solid proper cone classification (`ProperCone.fin2_isSolid_classification`),
  orthant suprema and $1$-Lipschitz $L^1$ bounds (`MeasureTheory.lpOrthantVsup`), and the 3D
  eight-ray cone non-existence witness (`ProperCone.eightRayCone`).

## Formalization Notes

This section records statement discrepancies and proof-method notes encountered while formalizing
Igor Cialenco and Gabriela Kováčová, *Vector-valued robust stochastic control* (`arXiv:2407.00266v1`,
`GK_IC-2024-06-28_arxiv_v1.tex`). Every item below is accompanied by
compiling counterexamples under standard Lean axioms in `Papers/arxiv_2407_00266/` and repaired
statements used in the main dynamic programming development.

---

### 1. Conditional-Expectation Compatibility (Lemma 2.1)

### 1a. Density-Ratio Bounds Between $\mathbb{Q}_\theta$ and $\mathbb{P}$ (`GK_IC-2024-06-28_arxiv_v1.tex`, lines 450, 487, 501–506)

- **Source statement**: Section 2 (line 450) assumes that each candidate measure $\mathbb{Q}_\theta$
  is absolutely continuous with respect to the reference probability measure $\mathbb{P}$
  ($\mathbb{Q}_\theta \ll \mathbb{P}$) and defines
  $\mathscr{L}_t(\mathbb{R}^d) := L^1(\Omega, \mathscr{F}_t, \mathbb{P}; \mathbb{R}^d)$ (line 487).
  Lemma 2.1 (lines 501–503) states that if
  $X, Y \in \mathscr{L}_{t+1}(\mathbb{R}^d)$ satisfy $X \preceq^{t+1} Y$, then
  $\mathbb{E}^\theta_t[X] \preceq^t \mathbb{E}^\theta_t[Y]$ in $\mathscr{L}_t(\mathbb{R}^d)$.
- **Discrepancy**: Two regularity conditions beyond $\mathbb{Q}_\theta \ll \mathbb{P}$ are needed
  for $\mathbb{E}^\theta_t$ to induce an order-preserving operator from
  $\mathscr{L}_{t+1}(\mathbb{R}^d)$ into $\mathscr{L}_t(\mathbb{R}^d)$:
  1. *Upper density bound ($\mathbb{Q}_\theta \le c_2 \mathbb{P}$)*: Without an $L^\infty$ upper
     bound on $d\mathbb{Q}_\theta / d\mathbb{P}$, random vectors in $L^1(\mathbb{P})$ need not be
     $\mathbb{Q}_\theta$-integrable even when $\mathbb{Q}_\theta$ and $\mathbb{P}$ are mutually
     equivalent. On $((0, 1], \mathscr{B}((0, 1]), \mathbb{P})$ with Lebesgue probability measure
     `unitIntervalProb` and mutually equivalent probability measure `sqrtInvProb` with density
     $d\mathbb{Q}/d\mathbb{P}(\omega) = \frac{1}{2\sqrt{\omega}}$, the random variables
     $X(\omega) = -(1 + 1/\sqrt{\omega})$ (`erratum1aX`) and $Y(\omega) = -1$ (`erratum1aY`) belong
     to $L^1(\mathbb{P})$ and satisfy $X(\omega) \le Y(\omega)$ for all $\omega$, yet
     $X \notin L^1(\mathbb{Q})$ (`¬ Integrable erratum1aX sqrtInvProb`). Even when restricted to
     random variables in $L^1(\mathbb{P}) \cap L^1(\mathbb{Q})$ so that
     $\mathbb{E}^{\mathbb{Q}}[Y \mid \mathscr{F}_0]$ is well-defined without convention, on
     $\mathbb{R} \times \mathrm{Bool}$ under mutually equivalent probability measures
     `erratum1aJointQ` and `erratum1aJointP` the nonnegative random variable
     `erratum1aJointY` belongs to $L^1(\mathbb{P}) \cap L^1(\mathbb{Q})$ while
     $\mathbb{E}^{\mathbb{Q}}[Y \mid \mathscr{F}_0] \notin L^1(\mathbb{P})$.
  2. *Lower density bound ($\mathbb{P} \ll \mathbb{Q}_\theta$, $c_1 \mathbb{P} \le \mathbb{Q}_\theta$)*:
     Even when $\mathbb{Q}_\theta \le 2\mathbb{P}$ so $L^1(\mathbb{P}) \subseteq L^1(\mathbb{Q}_\theta)$,
     if $\mathbb{P} \not\ll \mathbb{Q}_\theta$ then $\mathbb{E}^\theta_t[\cdot]$ is determined only
     $\mathbb{Q}_\theta$-almost everywhere rather than as a well-defined equivalence class in
     $\mathscr{L}_t(\mathbb{R}^d) = L^1(\Omega, \mathscr{F}_t, \mathbb{P}; \mathbb{R}^d)$. On the
     two-point space `Bool` with uniform reference measure `boolUniformProb` and Dirac measure
     `boolDiracTrue`, bounded integrable `erratum1aDiscX ≤ erratum1aDiscY` admit a valid
     $\mathbb{Q}$-conditional expectation representative `erratum1aDiscY'` of
     $\mathbb{E}^{\mathbb{Q}}[Y \mid \mathscr{F}_t]$ that violates
     $\mathbb{E}^{\mathbb{Q}}[X \mid \mathscr{F}_t] \le Y'$ on an event of $\mathbb{P}$-measure $1/2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2407_00266.erratum1a_continuous_counterexample`
    (`Papers/arxiv_2407_00266/ErrataDensityAndUpperImage.lean`)
  - `Papers.arxiv_2407_00266.erratum1a_continuous_eucl_counterexample`
    (`Papers/arxiv_2407_00266/ErrataDensityAndUpperImage.lean`)
  - `Papers.arxiv_2407_00266.erratum1a_condExp_not_mem_L1`
    (`Papers/arxiv_2407_00266/ErrataDensityAndUpperImage.lean`)
  - `Papers.arxiv_2407_00266.erratum1a_discrete_counterexample`
    (`Papers/arxiv_2407_00266/ErrataDensityAndUpperImage.lean`)
- **Formalized repair**: `Papers.arxiv_2407_00266.BoundedDensityRatio` requires two-sided bounds
  $c_1 \mathbb{P} \le \mathbb{Q}_\theta \le c_2 \mathbb{P}$ with $0 < c_1 \le c_2 < \infty$, under
  which `condExpQ` (`MeasureTheory.condExpLpEquivCLM`) maps $L^1(\mathbb{P})$ continuously into
  $\mathscr{L}_t(\mathbb{R}^d)$ and satisfies `condExpQ_mono_properCone` and
  `condExpQ_mono_pointedCone` (`Papers/arxiv_2407_00266/Setup.lean`). Note that every concrete model
  in Section 5 (`binomialQ` and `binomialQ0`) satisfies `BoundedDensityRatio` with
  $c_1 = 1/4$ and $c_2 = 9/4$ (`binomialQ_boundedDensityRatio`, `binomialQ0_boundedDensityRatio`).

### 1b. Borel Measurability of Non-Closed Ordering Cones (`GK_IC-2024-06-28_arxiv_v1.tex`, lines 481, 501–506)

- **Source statement**: Section 2.1 (line 481) permits arbitrary convex cones $C \subseteq \mathbb{R}^d$
  with $0 \in C$ (not necessarily closed or Borel measurable). The proof of Lemma 2.1 (lines 505–506)
  reasons that convexity of $C$ implies convexity of each coordinate projection in $\mathbb{R}$ and
  concludes $\mathbb{E}^\theta_t[Z] \in \mathscr{L}_t(C)$ from coordinatewise convex preservation.
- **Discrepancy**: Membership in the coordinate projections of $C$ characterizes the Cartesian
  product of those projections rather than $C$ whenever $C$ is not a product set; moreover, if $C$
  is a non-Borel pointed salient convex cone in $\mathbb{R}^3$, conditional expectation can exit $C$
  even when $\mathbb{Q}_\theta = \mathbb{P}$. Extending Lebesgue measure on $[0, 1]$ via a
  $\mathbb{Z}$-periodic Steinhaus non-Borel set `steinhausSet` (constructed from a
  $\mathbb{Q}$-linear functional mapping $1 \mapsto 1$ and $\sqrt{2} \mapsto 1/2$) produces a
  probability space `steinhausProbMeasure` and a salient pointed convex cone `nonBorelCone` in
  $\mathbb{R}^3$ such that a bounded integrable random vector `erratum1bZ` takes values in
  `nonBorelCone` everywhere while its conditional expectation given $\mathscr{B}(\mathbb{R})$ exits
  `nonBorelCone` on a set of measure $1/2$.
- **Lean counterexample**:
  - `Papers.arxiv_2407_00266.erratum1b_nonBorel_cone_counterexample`
    (`Papers/arxiv_2407_00266/ErrataNonBorelCone.lean`)
- **Formalized repair**: `PointedCone.condExp_mem_of_finiteDimensional`
  (`PaperLib/MeasureTheory/Function/ConvexCondExp.lean`) and `condExpQ_mono_pointedCone`
  (`Papers/arxiv_2407_00266/Setup.lean`) assume Borel measurability `MeasurableSet (C : Set E)` on
  finite-dimensional spaces (covering both closed proper cones and non-closed Borel convex cones
  such as lexicographic halfspace cones, proved via conditional distributions and Hahn–Banach
  induction on dimension rather than coordinate projections).

---

### 2. Codomain of the Polyhedral Supremum Witness (Lemma 2.6)

- **Source statement**: Lemma 2.6 (`GK_IC-2024-06-28_arxiv_v1.tex`,
  lines 634–637) states that for a solid, convex, non-trivial polyhedral cone $C \subseteq \mathbb{R}^d$
  whose dual cone $C^+$ is generated by linearly independent vectors $b_1, \dots, b_k$, for any
  $X, Y \in \mathscr{L}_t(\mathbb{R}^d)$ "there exists $V \in \mathscr{L}_t(C)$ such that
  $(X + \mathscr{L}_t(C)) \cap (Y + \mathscr{L}_t(C)) = V + \mathscr{L}_t(C)$."
- **Discrepancy**: In the proof (lines 661–667) and the immediately following finite-induction
  summary (lines 671–673), $V$ belongs to $\mathscr{L}_t(\mathbb{R}^d)$ rather than the nonnegative
  cone $\mathscr{L}_t(C)$. For $d = 1$ and $C = \mathbb{R}_+$ (`ProperCone.nonnegOrthant (Fin 1)`),
  which satisfies all hypotheses of Lemma 2.6 (`nonnegOrthant_finOne_nontrivial`,
  `nonnegOrthant_finOne_polyhedral_and_dual`), taking $X = Y = -1$ gives
  $(X + \mathscr{L}_t(\mathbb{R}_+)) \cap (Y + \mathscr{L}_t(\mathbb{R}_+)) = -1 + \mathscr{L}_t(\mathbb{R}_+)$,
  whereas $V + \mathscr{L}_t(\mathbb{R}_+) \subseteq \mathscr{L}_t(\mathbb{R}_+)$ cannot contain
  $-1$ for any $V \in \mathscr{L}_t(\mathbb{R}_+)$.
- **Lean counterexample**:
  - `Papers.arxiv_2407_00266.erratum2_cone2Sufficient_counterexample`
    (`Papers/arxiv_2407_00266/ErrataDensityAndUpperImage.lean`)
- **Formalized repair**: `cone2_sufficient_iInter` and `cone2_sufficient_vsup`
  (`Papers/arxiv_2407_00266/Setup.lean`) construct $V \in \mathscr{L}_t(\mathbb{R}^d)$
  (`lpMeas E ℝ m 1 P`), matching lines 661–673 of the source text.

---

### 3. Upper-Image Bellman Principle in $L^1$ (Proposition 4.7)

- **Source statement**: Proposition 4.7 (`GK_IC-2024-06-28_arxiv_v1.tex`, lines 1166–1177) states
  the weak upper-image Bellman inclusion and, under $m$-rectangularity, the strong upper-image
  Bellman closure identity for the dynamic upper image
  $\mathscr{P}_t(S_t) = \operatorname{cl}(\mathscr{V}_t(S_t) + \mathscr{L}_t(\mathbb{R}^d_+))$ inside
  $\mathscr{L}_t(\mathbb{R}^d) = L^1(\Omega, \mathscr{F}_t, \mathbb{P}; \mathbb{R}^d)$.
- **Discrepancy and proof-method note**:
  1. *Unbounded density ratios break the weak upper-image Bellman inclusion*: Even for a single model
     $|\Theta| = 1$ with mutually equivalent $\mathbb{Q} \sim \mathbb{P}$ (`sqrtInvProb` and
     `unitIntervalProb`), the sequence $V_n(\omega) = (n + 1)\mathbf{1}_{(0, (n+1)^{-2}]}(\omega)$
     satisfies $\mathbb{E}^{\mathbb{Q}}[V_n \mid \mathscr{F}_0] = 1$ for every $n$ (so
     $\mathscr{P}_0 = \operatorname{cl}(\{1\} + \mathscr{L}_0(\mathbb{R}_+))$) while
     $\|V_n\|_{L^1(\mathbb{P})} = \frac{1}{n+1} \to 0$, giving $0 \in \mathscr{P}_1$ yet
     $\mathbb{E}^{\mathbb{Q}}[0 \mid \mathscr{F}_0] = 0 \notin \mathscr{P}_0$.
  2. *Empty interior of $\mathscr{L}_{t+1}(\mathbb{R}^d_+)$ in $L^1$*: Lines 1191 and 1202 of the
     proof write $X + \frac{1}{n}\mathbf{1} \in \mathscr{P}_{t+1}(S_{t+1}^{\varphi_t}) +
     \operatorname{int}\mathscr{L}_{t+1}(\mathbb{R}^d_+) \subseteq \mathscr{V}_{t+1}(S_{t+1}^{\varphi_t}) +
     \mathscr{L}_{t+1}(\mathbb{R}^d_+)$. On atomless probability spaces such as `unitIntervalProb`,
     $\operatorname{int}\mathscr{L}_{t+1}(\mathbb{R}^d_+) = \emptyset$ in the $L^1$ norm topology,
     and $\frac{1}{n+2}\mathbf{1} \notin \{V_k : k \in \mathbb{N}\} + \mathscr{L}_1(\mathbb{R}_+)$
     even though $0 \in \mathscr{P}_1$.
- **Lean counterexample and proof-gap witnesses**:
  - `Papers.arxiv_2407_00266.erratum3_bellman_comp2_counterexample`
    (`Papers/arxiv_2407_00266/ErrataDensityAndUpperImage.lean`)
  - `Papers.arxiv_2407_00266.interior_lpMeasCone_unitIntervalProb_empty`
    (`Papers/arxiv_2407_00266/ErrataDensityAndUpperImage.lean`)
  - `Papers.arxiv_2407_00266.erratum3_shifted_const_not_mem`
    (`Papers/arxiv_2407_00266/ErrataDensityAndUpperImage.lean`)
- **Formalized repair**: Under `BoundedDensityRatio P Q`, the composite map
  $X \mapsto \operatorname{v-sup}_{\theta \in \Theta} \mathbb{E}^\theta_t[X]$ is explicitly
  Lipschitz continuous in $L^1(\mathbb{P})$ (`norm_orthantSel_condExpQ_sub_le`,
  `continuous_orthantSel_condExpQ`), yielding both the weak upper-image Bellman inclusion
  (`bellman_comp2_subset`) and the strong closure identity (`bellman_comp2_eq_of_isMRectangular`)
  without interior-point hypotheses, as well as their general preorder counterparts for any
  $L^1$-continuous selector (`upperImage_bellman_subset`, `upperImage_bellman_eq` in
  `Papers/arxiv_2407_00266/ComponentwiseDP.lean`).
