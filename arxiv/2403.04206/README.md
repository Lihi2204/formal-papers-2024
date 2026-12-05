# GRAWA: Gradient-based Weighted Averaging for Distributed Training of Deep Learning Models (`arXiv:2403.04206v1`)

Lean 4 formalization of the algorithms, weighted-averaging properties, convex and non-convex
convergence analyses, and mathematical formalization notes in Tolga Dimlioglu and Anna Choromanska,
*GRAWA: Gradient-based Weighted Averaging for Distributed Training of Deep Learning Models*
(`arXiv:2403.04206v1`). Several statement discrepancies in Sections 3.3.2–3.3.3 and Appendices
E.2–E.4 are formally refuted via counterexamples in `Papers/arxiv-2403.04206/Errata.lean` and
paired with non-vacuous amended theorems in `ConvexConvergence.lean` and
`NonconvexConvergence.lean` (see `## Formalization Notes`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Tolga
Dimlioglu and Anna Choromanska, *GRAWA: Gradient-based Weighted Averaging for Distributed Training
of Deep Learning Models* (`arXiv:2403.04206v1`), together with compiling counterexamples in
`Papers/arxiv-2403.04206/Errata.lean` and amended statements in `ConvexConvergence.lean` and
`NonconvexConvergence.lean`.

### 1. Center Gradient-Norm Bound (`appendix.tex:499-552`, Appendix E.2, Theorem 5)

- **Compiled statement**: For a convex, $\mu$-sPL, real-valued, continuous, $L$-Lipschitz
  differentiable function $f$ and $x_C = \sum_{i=1}^M \beta_i x_i$ with $\beta_i$ defined in
  Appendix E.1 (Eq. (8)), Theorem 5 asserts $\|\nabla f(x_C)\| \leq \sqrt{M}\|\nabla f(x_i)\|$
  for every $i \in \{1, \dots, M\}$.
- **Analysis**: The proof (`appendix.tex:511-515`) replaces $\|\sum_{i=1}^M \beta_i \nabla f(x_i)\|^2$
  with $\sum_{i=1}^M \|\beta_i \nabla f(x_i)\|^2$, omitting the Cauchy-Schwarz factor $M$ when
  squaring a sum of $M$ vectors. On $[-1, 1]$, $f(x) = \frac{1}{2}x^2$ is convex, $1$-strongly
  convex, $1$-smooth, minimized at $0$, and $2$-sPL; for $M = 2$ and $x = (1/10, 1)$, we have
  $x_C = 2/11$ and $\|\nabla f(x_C)\| = 2/11 > \sqrt{2}/10 = \sqrt{2}\|\nabla f(x_1)\|$.
- **Formalization & repair**:
  - Counterexample: `Papers.arxiv_2403_04206.counterexample_theorem_grad_center_leq` in
    `Papers/arxiv-2403.04206/Errata.lean`.
  - Amended bounds: `Papers.arxiv_2403_04206.sum_grawaWeight_mul_norm_grad_le`
    ($\sum_{m=1}^M \beta_m \|\nabla f(x_m)\| \leq M \|\nabla f(x_i)\|$) and
    `Papers.arxiv_2403_04206.norm_grad_grawaCenter_le_of_linear_grad`
    ($\|\nabla f(x_C)\| \leq M \|\nabla f(x_i)\|$ for linear gradients) in
    `Papers/arxiv-2403.04206/ConvexConvergence.lean`.

### 2. Cone/sPL Parameter Regime and Center Loss Comparison (Section 3.3.2, Theorem 1, `main.tex:199-202` & Appendix E.2, Theorems 4 & 6, `appendix.tex:413-445, 555-582`)

- **Compiled statements**:
  - Appendix E.2, Theorem 4 (`appendix.tex:413-445`) assumes $k\mu \geq L$ on
    $\operatorname{dom} f$ to deduce $\|\nabla f(a)\| \leq \|\nabla f(b)\|$ from $f(a) \leq f(b)$.
  - Section 3.3.2, Theorem 1 (`main.tex:199-202`) and Appendix E.2, Theorem 6
    (`appendix.tex:555-582`) assume $k\mu \geq L\sqrt{M}$ and assert
    $f(x_C) \leq f(x_i)$ for all $i \in \{1, \dots, M\}$.
- **Analysis**:
  1. Globally on any nontrivial real inner product space with $L > 0$ and $k > 0$, unconstrained
     $L$-smoothness ($f(x) - f(x^*) \leq \frac{L}{2}\|x - x^*\|^2$) and $k$-cone lower growth
     ($k\|x - x^*\| \leq |f(x) - f(x^*)|$) cannot hold simultaneously near $x^*$.
  2. Even pointwise on an arbitrary subset $D \subseteq E$ at any point $z \neq x^*$ with
     $\nabla f(x^*) = 0$, chaining $k\|z - x^*\| \leq f(z) - f(x^*) \leq \mu^{-1}\|\nabla f(z)\|
     \leq (L/\mu)\|z - x^*\|$ forces $k\mu \leq L$. Moreover, when $k\mu = L$ ($k\mu \geq L$),
     combining $f(z) - f(x^*) \leq \frac{L}{2}\|z - x^*\|^2$ with co-coercivity
     $\frac{1}{2L}\|\nabla f(z)\|^2 \leq f(z) - f(x^*)$ forces $\|z - x^*\| = 2/\mu$ and
     $f(z) - f(x^*) = 2L/\mu^2$ at every non-minimizer point, preventing strict sublevel separation
     $f(a) < f(b)$. For all $M \geq 2$ and $L > 0$, any worker $x_i \in D$ with
     $\nabla f(x_i) \neq 0$ forces $k\mu \leq L < L\sqrt{M} \leq LM$, so the condition
     $k\mu \geq L\sqrt{M}$ is empty for $M \geq 2$.
  3. On the compact convex domain $[1/10, 1] \subset \mathbb{R}$, $f(x) = \frac{1}{2}x^2$ satisfies
     $1$-smoothness, $1$-strong convexity, convexity, $2$-sPL, and $(1/20)$-cone lower growth around
     $x^* = 0$, yet for $x = (1/10, 1)$ on the same side of $0$, $x_C = 2/11$ gives
     $f(x_C) = 2/121 > 1/200 = f(x_1)$.
- **Formalization & repair**:
  - Refutations and rigidity results in `Papers/arxiv-2403.04206/Errata.lean`:
    `Papers.arxiv_2403_04206.not_exists_hasLipschitzGrad_and_cone_of_nontrivial`,
    `Papers.arxiv_2403_04206.cone_mul_sPL_le_lipschitz_at_point`,
    `Papers.arxiv_2403_04206.not_lipschitz_mul_sqrt_card_le_cone_mul_sPL`,
    `Papers.arxiv_2403_04206.apply_eq_of_lipschitz_le_cone_mul_sPL`, and
    `Papers.arxiv_2403_04206.counterexample_center_smaller_loss`.
  - Non-vacuous `[Nontrivial E]` repairs in `Papers/arxiv-2403.04206/ConvexConvergence.lean`:
    - Domain-restricted sublevel gradient ratio $(k\mu / L)\|\nabla f(a)\| \leq \|\nabla f(b)\|$
      (`appendix.tex:439`): `Papers.arxiv_2403_04206.mul_norm_grad_le_of_apply_le_on`,
      `Papers.arxiv_2403_04206.div_mul_norm_grad_le_of_apply_le_on`, and witness
      `Papers.arxiv_2403_04206.exists_nontrivial_domain_grad_ratio_witness`.
    - Global strongly convex sublevel gradient bound $\|\nabla f(a)\| \leq \sqrt{L/m}\|\nabla f(b)\|$:
      `Papers.arxiv_2403_04206.norm_grad_le_sqrt_div_mul_of_apply_le` and
      `Papers.arxiv_2403_04206.norm_grad_le_of_apply_le_of_lipschitz_le_strongConvex`.
    - Convex Jensen center bound $f(x_C) \leq \sum_{m=1}^M \beta_m f(x_m) \leq \max_i f(x_i)$
      (`appendix.tex:508`): `Papers.arxiv_2403_04206.apply_grawaCenter_le_sum_grawaWeight` and
      `Papers.arxiv_2403_04206.exists_apply_grawaCenter_le`.
    - Norm-contraction and straddling-worker center optimality ($f(x_C) \leq f(x_i)$ whenever
      $L\|x_C - x^*\|^2 \leq m\|x_i - x^*\|^2$, with exact minimizer recovery $x_C = x^*$ for
      straddling workers along a ray): `Papers.arxiv_2403_04206.apply_grawaCenter_le_of_norm_sub_le`,
      `Papers.arxiv_2403_04206.grawaCenter_eq_xStar_of_straddling`, and witness
      `Papers.arxiv_2403_04206.exists_nontrivial_straddling_center_descent`.

### 3. Non-Convex Ergodic Rate Denominator and Heterogeneity Floor (Section 3.3.3, Theorem 3, `main.tex:223-234` & Appendix E.3, Theorem 8, `appendix.tex:697-814`)

- **Compiled statements**:
  - Appendix E.3, Theorem 8 (`appendix.tex:807`) states
    $\frac{1}{MN}\sum_{m=1}^M \sum_{t=1}^N \mathbb{E}\|\nabla F(x_m^t)\|^2 \leq \frac{3(F(x^0) - F(x^*))}{MN\eta} + \frac{3}{2}(\zeta^2 + \lambda\rho^2) + \frac{3}{2}(2L\zeta^2 + L\sigma^2 + \lambda^2\rho^2 L)\eta$.
  - Section 3.3.3, Theorem 3 (`main.tex:228-230`) states the asymptotic bound
    $\frac{1}{MN}\sum_{m=1}^M \sum_{t=1}^N \mathbb{E}\|\nabla F(x_m^t)\|^2 \leq O\!\left(\frac{F(x^0) - F(x^*)}{MN\eta} + (2L\zeta^2 + L\sigma^2 + \lambda^2\rho^2 L)\eta\right)$.
- **Analysis**:
  1. Summing the per-worker telescopic bound $\sum_{t=1}^N \mathbb{E}\|\nabla F(x_m^t)\|^2 \leq
     \frac{3(F(x^0) - F(x^*))}{\eta} + \cdots$ (`appendix.tex:801`) over $m = 1, \dots, M$ multiplies
     the initialization gap by $M$, so dividing by $MN$ cancels $M$ and yields denominator $N\eta$
     rather than $MN\eta$ in both Theorem 3 (`main.tex:229`) and Theorem 8 (`appendix.tex:807`).
     For $M = 5$, $N = 1$, $F(x) = \frac{1}{2}x^2$, $x^0 = 1$, $\eta = 1/3$,
     and $\sigma = \zeta = \lambda = \rho = 0$, the left-hand side of `appendix.tex:807` equals $1$
     while the right-hand side with denominator $MN\eta$ equals $9/10 < 1$.
  2. In Theorem 3 (`main.tex:229`), omitting the $\eta$-independent floor $\frac{3}{2}(\zeta^2 + \lambda\rho^2)$
     present in Theorem 8 (`appendix.tex:807`) makes the asymptotic bound fail for every Big-$O$ constant
     $K > 0$: for $M = 2$, $F(x) = \frac{1}{2}x^2$ with heterogeneous local objectives
     $f_0(x) = \frac{1}{2}x^2 - x$ and $f_1(x) = \frac{1}{2}x^2 + x$ ($\zeta = 1$, $\sigma = 0$,
     $\lambda = 0$, $\rho = 1$) initialized at the global minimizer $x^0 = 0$ ($F(x^0) - F^* = 0$),
     the workers drift toward $\pm 1$ so the ergodic gradient norm squared exceeds $1/8$ while
     $K \cdot 2\eta < 1/8$ for small $\eta$.
  3. In `appendix.tex:736`, expanding $\|a + b\|^2 \leq 2\|a\|^2 + 2\|b\|^2$ without a cross
     inner-product sign condition gives $L\eta^2\lambda^2$ rather than $\frac{L\eta^2\lambda^2}{2}$
     (printed with `/r` on line 790), while using conditional unbiasedness
     $\mathbb{E}[\nabla f(x_m^t, \xi) \mid x_m^t] = \nabla f_m(x_m^t)$ in the cross-gradient bound
     (`appendix.tex:746-748`) eliminates $\sigma^2$ from the constant floor.
- **Formalization & repair**:
  - Counterexamples in `Papers/arxiv-2403.04206/Errata.lean`:
    `Papers.arxiv_2403_04206.counterexample_nonconvex_mn_denominator` and
    `Papers.arxiv_2403_04206.counterexample_nonconvex_omitted_constant_floor`.
  - Amended bounds in `Papers/arxiv-2403.04206/NonconvexConvergence.lean`:
    `Papers.arxiv_2403_04206.nonconvex_cross_grad_bound_of_unbiased`,
    `Papers.arxiv_2403_04206.nonconvex_one_step_descent_unbiased`,
    `Papers.arxiv_2403_04206.nonconvex_one_step_descent_unbiased_of_inner_nonpos`,
    `Papers.arxiv_2403_04206.grawa_nonconvex_avg_grad_sq_bound_unbiased`, and
    `Papers.arxiv_2403_04206.grawa_nonconvex_avg_grad_sq_bound_unbiased_of_inner_nonpos`
    (with denominator $N\eta$ and floor $\frac{3}{2}(\zeta^2 + \lambda\rho^2)$), alongside the
    general biased-estimator bounds `grawa_nonconvex_avg_grad_sq_bound` and
    `grawa_nonconvex_avg_grad_sq_bound_of_inner_nonpos`.

### 4. Consensus Deviation Second-Moment Bound (`appendix.tex:816-857`, Appendix E.4)

- **Compiled statement**: Under $\mathbb{E}[\langle x_i^t, x_j^t\rangle] \leq y^2$ for all
  $i, j \in \{1, \dots, M\}$, $\mathbb{E}[\beta_i^t \beta_j^t] \leq \frac{\rho^2 + y^2}{y^2 M^2}$,
  $\sum_{i=1}^M \beta_i^t = 1$, $\beta_i^t \geq 0$, and independence between $\beta^t$ and $x^t$,
  Appendix E.4 concludes $\mathbb{E}[\|x_m^t - x_c^t\|^2] \leq \rho^2$.
- **Analysis**: In `appendix.tex:845-846`, $-2\sum_{i=1}^M \mathbb{E}[\beta_i^t]
  \mathbb{E}[\langle x_m^t, x_i^t\rangle]$ is bounded above by $-2y^2 \sum_{i=1}^M \beta_i^t$,
  reversing the upper bound $\mathbb{E}[\langle x_m^t, x_i^t\rangle] \leq y^2$. For $M = 2$,
  deterministic iterates $x = (1, -1)$, uniform weights $\beta = (1/2, 1/2)$, $y = 1$, and
  $\rho = 0$, all assumptions hold while $\mathbb{E}[\|x_1^t - x_c^t\|^2] = 1 > 0 = \rho^2$.
  Moreover, adding $y^2 \leq \mathbb{E}[\langle x_m^t, x_i^t\rangle]$ alongside
  $\mathbb{E}[\langle x_i^t, x_j^t\rangle] \leq y^2$ forces
  $\mathbb{E}[\|x_m^t - x_i^t\|^2] \leq y^2 - 2y^2 + y^2 = 0$ (`consensus_inner_ge_implies_norm_sub_sq_eq_zero`),
  collapsing all workers to $x_m^t$ in $L^2$. By contrast, $\mathbb{E}[\|x_k^t\|^2] \leq y^2$
  always implies $-y^2 \leq \mathbb{E}[\langle x_m^t, x_i^t\rangle]$, giving the sharp bound
  $\rho^2 + 4y^2$ under the exact Appendix E.4 assumptions and $\rho^2 + 2(y^2 - c)$ under any
  strict lower bound $c < y^2$.
- **Formalization & repair**:
  - Counterexample and collapse lemma: `Papers.arxiv_2403_04206.counterexample_appendix_consensus_bound`
    and `Papers.arxiv_2403_04206.consensus_inner_ge_implies_norm_sub_sq_eq_zero` in
    `Papers/arxiv-2403.04206/Errata.lean`.
  - Amended bounds and non-collapsing witness:
    `Papers.arxiv_2403_04206.grawa_consensus_sq_bound_repaired`,
    `Papers.arxiv_2403_04206.grawaCenter_consensus_sq_bound_repaired`,
    `Papers.arxiv_2403_04206.grawa_consensus_sq_bound_of_inner_lower`,
    `Papers.arxiv_2403_04206.grawaCenter_consensus_sq_bound_of_inner_lower`, and
    `Papers.arxiv_2403_04206.exists_nontrivial_consensus_sq_bound_witness` in
    `Papers/arxiv-2403.04206/NonconvexConvergence.lean`.

### 5. Convex Convergence Rate Preconditions and Decaying Step-Size Remark (Section 3.3.2, Theorem 2 & Appendix E.2, Theorem 7)

- **Hypothesis adjustment**: In the source paper, Theorem 2 (`main.tex:206-217`) and Theorem 7
  (`appendix.tex:641-654`) inherit the preconditions of Theorem 1 / Theorem 6 (including the
  vacuous $k\mu \geq L\sqrt{M}$ condition for $M \geq 2$ and the resulting $f(x_C) \leq f(x_i)$
  claim). In `Papers/arxiv-2403.04206/ConvexConvergence.lean`,
  `Papers.arxiv_2403_04206.grawa_convex_one_step` repairs this dependency by directly assuming
  `HasLipschitzGrad L f g` and `StrongConvexOn univ m f` (retaining the explicit
  $- \eta \lambda (f(x^t) - f(x_C))$ term), while
  `Papers.arxiv_2403_04206.grawa_convex_one_step_of_center_le` adds the explicit hypothesis
  `hcenter : f xc ≤ f x` (which holds, for example, under the norm-contraction or straddling-worker
  conditions of `apply_grawaCenter_le_of_norm_sub_le` and `grawaCenter_eq_xStar_of_straddling`).
- **Decaying step-size remark**: `Papers.arxiv_2403_04206.grawa_convex_rate_recursion` unrolls
  the fixed step-size $\eta$ geometric contraction to obtain the steady-state noise floor
  $\frac{\eta L}{2m}\sigma^2$. The concluding remark in Theorems 2 and 7 that a decaying step-size
  schedule $\eta = O(1/t)$ yields $\mathbb{E}[f(x^{t+1}) - f(x^*)] \leq O(1/t)$ is not separately
  formalized in `ConvexConvergence.lean`.

## Source & Attribution

- **Title**: *GRAWA: Gradient-based Weighted Averaging for Distributed Training of Deep Learning Models*
- **Author(s)**: Tolga Dimlioglu, Anna Choromanska
- **Copyright**: Copyright © 2024 Tolga Dimlioglu, Anna Choromanska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04206 (`arXiv:2403.04206v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, theorems, counterexamples, non-vacuity witnesses, and proofs are formalized and
  verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside
  `namespace Papers.arxiv_2403_04206`.
- **Mathematical scope**: Every mathematical definition, algorithm update rule, and theoretical
  claim in Sections 3–4 and Appendices E and G of `arXiv:2403.04206v1` is formalized, with
  disproved claims documented under **Refuted Key Results** below and repaired in
  `ConvexConvergence.lean` and `NonconvexConvergence.lean`. Empirical training curves, tables, and
  benchmark measurements on CIFAR-10, CIFAR-100, and ImageNet (Section 5 and Appendices A–D) are
  experimental evaluations outside the formal theorem scope.

## Refuted Key Results

See `## Formalization Notes` for detailed derivations of each discrepancy and its sharp
repair:

- **Appendix E.2, Theorem 5 (`appendix.tex:499-552`, `arXiv:2403.04206v1`)**:
  Refuted by `Papers.arxiv_2403_04206.counterexample_theorem_grad_center_leq` (`x = ![1/10, 1]`
  on `quadHalf`), repaired with factor $M$ in `Papers.arxiv_2403_04206.sum_grawaWeight_mul_norm_grad_le`
  and `Papers.arxiv_2403_04206.norm_grad_grawaCenter_le_of_linear_grad`.
- **Section 3.3.2, Theorem 1 (`main.tex:199-202`, `arXiv:2403.04206v1`) & Appendix E.2, Theorems 4 & 6 (`appendix.tex:413-445, 555-582`, `arXiv:2403.04206v1`)**:
  Inconsistency of $k\mu \geq L\sqrt{M}$ for $M \geq 2$, rigidity of $k\mu \geq L$, and failure of
  universal $f(x_C) \leq f(x_i)$ proved in
  `Papers.arxiv_2403_04206.not_exists_hasLipschitzGrad_and_cone_of_nontrivial`,
  `Papers.arxiv_2403_04206.cone_mul_sPL_le_lipschitz_at_point`,
  `Papers.arxiv_2403_04206.not_lipschitz_mul_sqrt_card_le_cone_mul_sPL`,
  `Papers.arxiv_2403_04206.apply_eq_of_lipschitz_le_cone_mul_sPL`, and
  `Papers.arxiv_2403_04206.counterexample_center_smaller_loss`; repaired on `[Nontrivial E]` via
  `Papers.arxiv_2403_04206.div_mul_norm_grad_le_of_apply_le_on`,
  `Papers.arxiv_2403_04206.norm_grad_le_sqrt_div_mul_of_apply_le`,
  `Papers.arxiv_2403_04206.apply_grawaCenter_le_sum_grawaWeight`,
  `Papers.arxiv_2403_04206.apply_grawaCenter_le_of_norm_sub_le`, and
  `Papers.arxiv_2403_04206.grawaCenter_eq_xStar_of_straddling`.
- **Section 3.3.3, Theorem 3 (asymptotic rate, `main.tex:223-234`, `arXiv:2403.04206v1`) & Appendix E.3, Theorem 8 (explicit non-asymptotic rate, `appendix.tex:697-814`, `arXiv:2403.04206v1`)**:
  The $MN\eta$ denominator (in both Theorems 3 and 8) and omitted $\frac{3}{2}(\zeta^2 + \lambda\rho^2)$
  constant floor (in Theorem 3) are refuted by
  `Papers.arxiv_2403_04206.counterexample_nonconvex_mn_denominator` and
  `Papers.arxiv_2403_04206.counterexample_nonconvex_omitted_constant_floor`, and repaired with
  denominator $N\eta$ and conditionally unbiased local gradients in
  `Papers.arxiv_2403_04206.grawa_nonconvex_avg_grad_sq_bound_unbiased` and
  `Papers.arxiv_2403_04206.grawa_nonconvex_avg_grad_sq_bound_unbiased_of_inner_nonpos`.
- **Appendix E.4 (`appendix.tex:816-857`, `arXiv:2403.04206v1`)**:
  Refuted by `Papers.arxiv_2403_04206.counterexample_appendix_consensus_bound` (with $L^2$
  collapse of $y^2 \leq \mathbb{E}\langle x_m, x_i\rangle$ proved in
  `Papers.arxiv_2403_04206.consensus_inner_ge_implies_norm_sub_sq_eq_zero`), and repaired under
  the exact Appendix E.4 assumptions in `Papers.arxiv_2403_04206.grawa_consensus_sq_bound_repaired`
  and `Papers.arxiv_2403_04206.grawa_consensus_sq_bound_of_inner_lower`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2403.04206.lean` | Umbrella export | Re-exports all four modules below |
| `Papers/arxiv-2403.04206/Weights.lean` | Section 3 (`eq:dist_opt`), Section 3.3.1 (`eq:grawa`), Section 4 (`MGRAWA`, `LGRAWA`, Alg. 1–2, Fig. 3), Appendix E.1, Appendix G (Alg. 7) | `distributedConsensusObj`, `invNormTheta`, `invNormWeight`, `grawaTheta`, `grawaWeight`, `grawaCenter`, `grawaPullStep`, `grawaIterStep`, `LayeredModel`, `mgrawaAccumScore`, `mgrawaWeight`, `mgrawaCenter`, `lgrawaAccumScore`, `lgrawaWeight`, `lgrawaCenter`, `mgrawa_vs_lgrawa_two_worker_witness`, `localGrawaEma`, `localGrawaEst` |
| `Papers/arxiv-2403.04206/ConvexConvergence.lean` | Section 3.3.2 (Theorems 1–2), Appendix E.2 (Theorems 4–7) | `IsConeOn`, `IsStrongPLOn`, `div_mul_norm_grad_le_of_apply_le_on`, `exists_nontrivial_domain_grad_ratio_witness`, `norm_grad_le_sqrt_div_mul_of_apply_le`, `sum_grawaWeight_mul_norm_grad_le`, `norm_grad_grawaCenter_le_of_linear_grad`, `apply_grawaCenter_le_sum_grawaWeight`, `exists_apply_grawaCenter_le`, `apply_grawaCenter_le_of_norm_sub_le`, `grawaCenter_eq_xStar_of_straddling`, `exists_nontrivial_straddling_center_descent`, `grawa_convex_one_step`, `grawa_convex_one_step_of_center_le`, `grawa_convex_rate_recursion` |
| `Papers/arxiv-2403.04206/NonconvexConvergence.lean` | Section 3.3.3 (Theorem 3), Appendix E.3 (Theorem 8), Appendix E.4 | `nonconvex_cross_grad_bound_of_unbiased`, `nonconvex_stoc_full_grad_sq_bound`, `nonconvex_cross_consensus_bound`, `nonconvex_one_step_descent_unbiased`, `nonconvex_one_step_descent_unbiased_of_inner_nonpos`, `grawa_nonconvex_avg_grad_sq_bound_unbiased`, `grawa_nonconvex_avg_grad_sq_bound_unbiased_of_inner_nonpos`, `grawa_consensus_sq_bound_repaired`, `grawa_consensus_sq_bound_of_inner_lower`, `exists_nontrivial_consensus_sq_bound_witness` |
| `Papers/arxiv-2403.04206/Errata.lean` | Section 3.3.2–3.3.3, Appendix E.2–E.4 counterexamples & consistency | `counterexample_theorem_grad_center_leq`, `cone_mul_sPL_le_lipschitz_at_point`, `not_lipschitz_mul_sqrt_card_le_cone_mul_sPL`, `counterexample_center_smaller_loss`, `counterexample_nonconvex_mn_denominator`, `counterexample_nonconvex_omitted_constant_floor`, `counterexample_appendix_consensus_bound`, `consensus_inner_ge_implies_norm_sub_sq_eq_zero`, `not_exists_hasLipschitzGrad_and_cone_of_nontrivial`, `apply_eq_of_lipschitz_le_cone_mul_sPL` |
