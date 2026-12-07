# Accelerated Over-Relaxation Heavy-Ball Method (`arXiv:2406.09772v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jingrong Wei and Long Chen, *Accelerated Over-Relaxation Heavy-Ball Method:
Achieving Global Accelerated Convergence with Broad Generalization* (`arXiv:2406.09772v2`).

## Formalization Notes

Formalization notes and statement discrepancies identified while formalizing Jingrong Wei and Long
Chen, *Accelerated Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with
Broad Generalization* (`arXiv:2406.09772v2`, ICLR 2025 camera-ready revision, `AOR-HB-ICLR.tex`).
All counterexamples and amended statements are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Subdifferential Sign in Section 2 Composite Flow and Implicit Discretization

- **Source location**: `AOR-HB-ICLR.tex` (`arXiv:2406.09772v2`), Section 2, Eq. (23) (line 529) and
  the unnumbered implicit discretization display (line 538).
- **Description of discrepancy**:
  - Line 529 prints the continuous-time differential inclusion as
    $$\mu y' - [\mu(x - y) - \nabla f(x)] \in \partial g(y),$$
    which expands to $y' = x - y - \mu^{-1}(\nabla f(x) - \xi)$ for $\xi \in \partial g(y)$ rather
    than the intended splitting $y' = x - y - \mu^{-1}(\nabla f(x) + \xi)$ stated in Section 1
    (line 216) and proved in Appendix E (line 1577). At a composite minimizer $x^*$ satisfying
    $-\nabla f(x^*) \in \partial g(x^*)$, the printed sign requires $+\nabla f(x^*) \in \partial g(x^*)$
    for $(x^*, x^*)$ to be stationary, and admits non-minimizer equilibria satisfying
    $+\nabla f(z) \in \partial g(z)$.
  - Line 538 similarly prints the discrete subdifferential inclusion as
    $$\mu \frac{y_{k+1} - y_k}{\alpha} - \mu(x_{k+1} - y_{k+1}) + (2\nabla f(x_{k+1}) - \nabla f(x_k)) \in \partial g(y_{k+1}),$$
    missing an overall minus sign on the left-hand side needed for equivalence with the proximal
    update $y_{k+1} = \mathrm{prox}_{\lambda g}(z_k)$ in Algorithm 2 (lines 549–550) and for the
    convergence bound of Theorem E.1 (Eq. (49), lines 1614–1621, which also omits the subscript
    $k + 1$ on $x$ in $D_f(x_{k+1}, x^*)$ at line 1618).
- **Compiling Lean counterexamples (`Papers/arxiv_2406_09772/SourceCounterexamples.lean`)**:
  On the two-dimensional Euclidean space $H = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with
  $f(z) = \frac{1}{2}\|z\|^2$ ($\mu = L = 1$, strongly convex and $1$-smooth) and non-smooth
  convex lower-semicontinuous $\ell_1$ regularizer $g(z) = |z_0| + |z_1|$ (uniquely minimized on
  $\mathbb{R}^2$ at $x^* = (0, 0)$):
  - `Papers.arxiv_2406_09772.counterexample_printed_composite_flow`: the constant non-minimizer
    trajectory $x(t) = y(t) = (1, 1) \neq (0, 0)$ satisfies the printed Section 2 inclusion
    (`IsPrintedCompositeAORHBFlow`), yet its Lyapunov energy remains constant at $2 > 0$, strictly
    exceeding $e^{-t} \mathcal{E}(x(0), y(0))$ for every $t > 0$.
  - `Papers.arxiv_2406_09772.counterexample_printed_composite_step`: with $\alpha = \sqrt{\mu / L} = 1$,
    the constant sequence $x_k = y_k = (1, 1) \neq (0, 0)$ satisfies the printed line 538 step
    (`IsPrintedCompositeAORHBStep`) for all $k \ge 0$, whereas Algorithm 2 (`compositeAORHBSeq`)
    produces $y_1 = (0, 0) \neq (1, 1)$ and the printed sequence fails to converge to $x^* = (0, 0)$.
- **Amended statements (`Papers/arxiv_2406_09772/CompositeAOR.lean`)**:
  - `Papers.arxiv_2406_09772.IsCompositeAORHBFlow`,
    `Papers.arxiv_2406_09772.isCompositeAORHBFlow_iff_exists_subgrad`,
    `Papers.arxiv_2406_09772.compositeFlow_strong_lyapunov`, and
    `Papers.arxiv_2406_09772.compositeFlow_exp_decay` formalize the Appendix E inclusion
    $-(\mu y' - [\mu(x - y) - \nabla f(x)]) \in \partial g(y)$ and its exponential Lyapunov decay.
  - `Papers.arxiv_2406_09772.IsCompositeAORHBStep`,
    `Papers.arxiv_2406_09772.isCompositeAORHBStep_iff_proximalMap`,
    `Papers.arxiv_2406_09772.thm_convergence_rate_of_aorhb_composite`, and
    `Papers.arxiv_2406_09772.thm_convergence_rate_of_aorhb_composite_prox` prove exact proximal
    equivalence with Algorithm 2 and global accelerated linear convergence of
    $D_f(x_{k+1}, x^*) + \frac{\mu}{2}\|y_{k+1} - x^*\|^2$.

---

### 2. Factor of $1 / 2$ on $\|\cdot\|_{\mathcal{B}^{\mathrm{sym}}}^2$ and Coupling Signs in Appendix G.3

- **Source location**: `AOR-HB-ICLR.tex` (`arXiv:2406.09772v2`), Appendix G.3, Eq. (58) (lines
  1818, 1827), Lemma G.2 (Eqs. (61), (62), and (64) at lines 1903, 1909, and 1926), and the proof of
  Theorem 1.2 (Eqs. (65), (66), and (67) at lines 1971, 2004, and 2033).
- **Description of discrepancy**:
  - Under the paper's quadratic-form convention $\|y\|_{\mathcal{B}^{\mathrm{sym}}}^2 = \langle \mathcal{B}^{\mathrm{sym}} y, y \rangle = 2 \langle B v, q \rangle$
    (Section 2 line 425 and Appendix G.3 line 1827), telescoping the three-point square identity on
    line 2025,
    $$\langle y_{k+1} - y^*, y_{k+1} - y_k \rangle_{\mathcal{B}^{\mathrm{sym}}} = \frac{1}{2}\left(\|y_{k+1} - y^*\|_{\mathcal{B}^{\mathrm{sym}}}^2 + \|y_{k+1} - y_k\|_{\mathcal{B}^{\mathrm{sym}}}^2 - \|y_k - y^*\|_{\mathcal{B}^{\mathrm{sym}}}^2\right),$$
    introduces a factor of $\frac{1}{2}$ on the bilinear coupling term in $\mathcal{E}^\alpha$ (matching
    Section 2 line 448): the telescoping modified Lyapunov functional is
    $$\mathcal{E}^\alpha(\mathbf{z}) = \mathcal{E}(\mathbf{z}) + \alpha \langle \nabla F(x) - \nabla F(x^*), y - x^* \rangle - \frac{\alpha}{2}\|y - y^*\|_{\mathcal{B}^{\mathrm{sym}}}^2 = \mathcal{E}(\mathbf{z}) + \alpha \langle \nabla F(x) - \nabla F(x^*), y - x^* \rangle - \alpha \langle B(v - u^*), q - p^* \rangle.$$
    Without this $\frac{1}{2}$ factor, Eq. (64) (line 1926) picks up an extra factor of $2$
    ($\frac{2\alpha \|B\|}{(1 - \beta)\sqrt{\mu_f \mu_g}}$ vs. $\frac{\alpha}{\sqrt{\rho}}$), so at
    the step size $\alpha \le \sqrt{\rho}$ of Lemma G.2 and Theorem 1.2 the printed expression
    $\mathcal{E}(\mathbf{z}) + \alpha \langle \nabla F(x) - \nabla F(x^*), y - x^* \rangle - \alpha \|y - y^*\|_{\mathcal{B}^{\mathrm{sym}}}^2$
    can become strictly negative, violating Eqs. (61) and (62).
  - In addition, rewriting the explicit discretization Eq. (50) (specifically Eqs. (50c)–(50d),
    lines 1633–1634, where $B^\top q_k = B^\top q_{k+1} - B^\top(q_{k+1} - q_k)$ and
    $-B(2v_{k+1} - v_k) = -B v_{k+1} - B(v_{k+1} - v_k)$) as an implicit-Euler perturbation yields
    $+\alpha \mathcal{D}_\mu^{-1}\mathcal{B}^{\mathrm{sym}}(y_{k+1} - y_k)$ rather than
    $-\alpha \mathcal{D}_\mu^{-1}\mathcal{B}^{\mathrm{sym}}(y_{k+1} - y_k)$ in Eq. (65) (line 1971),
    and the identity Eq. (67) (line 2033) has
    $-\alpha \langle y_{k+1} - y_k, \nabla F(x_{k+1}) - \nabla F(x_k) \rangle + \frac{\alpha}{2}\|y_k - y_{k+1}\|_{\mathcal{B}^{\mathrm{sym}}}^2$
    on its right-hand side. Note that Theorem 1.2 (lines 254–262) and Algorithm 3 (lines 611–625)
    hold verbatim as stated in the paper once $\mathcal{E}^\alpha$ and the intermediate identities in
    Appendix G.3 use the $\frac{1}{2}$-scaled bilinear cross term.
- **Compiling Lean counterexamples (`Papers/arxiv_2406_09772/SourceCounterexamples.lean`)**:
  On $U = P = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $f(u) = \frac{1}{2}\|u\|^2$,
  $g(p) = \frac{1}{2}\|p\|^2$ ($\mu_f = L_f = \mu_g = L_g = 1$), and $B = 2 I_2$ ($\|B\| = 2$,
  unique saddle point $(u^*, p^*) = (0, 0)$):
  - `Papers.arxiv_2406_09772.counterexample_printed_saddle_lyapunov_bounds`: at both
    $\beta = \frac{1}{4} \in (0, 1)$ ($\alpha = \sqrt{\rho} = \frac{3}{8}$) and the optimal choice
    $\beta^* = 3 - 2\sqrt{2} \in (0, 1)$ ($\alpha^* = \sqrt{2} - 1$), evaluating at
    $u = p = (0, 0)$ and $v = q = (1, 0)$ gives `printedSaddleModifiedLyapunov < 0` ($-\frac{1}{2}$
    and $5 - 4\sqrt{2}$, respectively), giving a counterexample to both printed Eq. (62) and printed
    Eq. (61), while the $\frac{1}{2}$-scaled `saddleModifiedLyapunov` satisfies
    $0 < \mathcal{E}^\alpha \le 2\mathcal{E}$.
  - `Papers.arxiv_2406_09772.counterexample_printed_saddle_correction_and_bridge`: along the
    Algorithm 3 iterate sequence `aorhbSaddleSeq` initialized at
    $(u_0, v_0, p_0, q_0) = (0, (1, 0), 0, 0)$ with optimal step size $\alpha^* = \sqrt{2} - 1$,
    at step $k = 0$ both the printed $-\alpha$ coupling sign in Eq. (65) and the printed right-hand
    side of Eq. (67) fail strictly.
- **Amended statements (`Papers/arxiv_2406_09772/SaddleAOR.lean`)**:
  - `Papers.arxiv_2406_09772.saddleModifiedLyapunov` defines $\mathcal{E}^\alpha$ with
    $-\alpha \langle B(v - u^*), q - p^* \rangle = -\frac{\alpha}{2}\|y - y^*\|_{\mathcal{B}^{\mathrm{sym}}}^2$.
  - `Papers.arxiv_2406_09772.saddleLyapunovBregman_cross_bounds` and
    `Papers.arxiv_2406_09772.saddleModifiedLyapunov_bounds` prove the two-sided Lemma G.2 bounds
    for all $\beta \in (0, 1)$ and $\alpha \le \sqrt{\rho}$.
  - `Papers.arxiv_2406_09772.saddle_aorhb_correctionIE` and
    `Papers.arxiv_2406_09772.saddleModifiedLyapunov_diff_eq` establish the exact correction and
    telescoping bridge identities, yielding Theorem 1.2 in
    `Papers.arxiv_2406_09772.thm_convergence_rate_of_aorhb_saddle`,
    `Papers.arxiv_2406_09772.thm_convergence_rate_of_aorhb_saddle_optAlpha`, and
    `Papers.arxiv_2406_09772.thm_convergence_rate_of_aorhb_saddle_hilbert`.

## Source & Attribution

- **Title**: *Accelerated Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad Generalization*
- **Author(s)**: Jingrong Wei, Long Chen
- **Copyright**: Copyright © 2024 Jingrong Wei, Long Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.09772 (`arXiv:2406.09772v2`, updated 2025-02-17; initial submission 2024-06-14); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Version Note**: This formalization targets the post-review ICLR 2025 camera-ready revision `arXiv:2406.09772v2` (`AOR-HB-ICLR.tex`, updated 2025-02-17), which introduces the $\beta \in (0, 1)$ step-size optimization in Theorem 1.2 and Appendix G.3.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2406_09772` (exported via
`Papers/arxiv_2406_09772.lean`) and are verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture
hypotheses.

- **Formalized scope**: Every mathematical definition, ODE flow, discrete algorithm, equivalence,
  remark, lemma, and theorem in Sections 1–3, Section 4.3, and Appendices A–H is formalized on
  general real inner product and Hilbert spaces (generalizing $\mathbb{R}^d$, $\mathbb{R}^m$, and
  $\mathbb{R}^n$), including global Banach/Hilbert Picard–Lindelöf IVP existence and uniqueness on
  $[0, \infty)$ and $\mathbb{R}$ for all Lipschitz continuous-time flows (`IsVelocityHeavyBallFlow`,
  `IsHeavyBallFlow`, `IsAGDFlow`, `IsAGDFlowIci`, `IsMonotoneAccFlow`, and `IsHBSaddleFlow`) and
  unconditional exponential-decay theorems from arbitrary initial states, accompanied by concrete
  `Matrix` spectral/Loewner specializations and two-dimensional `EuclideanSpace ℝ (Fin 2)`
  instantiations.
- **Empirical material**: Numerical benchmark plots and MATLAB timing comparisons in Section 4
  (Figures 1–6) are empirical simulations rather than mathematical theorems; the analytical
  saddle-point reformulations used in Section 4.3 and Appendix B.4 (regularized empirical risk
  minimization and mean squared projected Bellman error) are formalized in `SaddleApplications.lean`.
- **Statement discrepancies**: Two sign/factor discrepancies in Section 2 (Eq. (23), lines 529 and
  538) and Appendix G.3 (Eqs. (58), (61)–(62), (64)–(67), lines 1818–2033) are documented with
  two-dimensional counterexamples and repaired statements in `## Formalization Notes` and
  `SourceCounterexamples.lean` (Theorem 1.1, Theorem 1.2, Theorem D.1, Theorem E.1, Theorem G.1,
  Theorem G.2, and Theorem H.1 all hold with their stated convergence rates). Note also that in
  Theorem 1.2 (`thm_convergence_rate_of_aorhb_saddle`), dividing by $\|B\|$ in
  $(1 - \beta)\sqrt{\mu_f \mu_g} / \|B\|$ makes $B \neq 0$ explicit, while the division-free form
  (`thm_convergence_rate_of_aorhb_saddle_with_step`) and uncoupled specialization $B = 0$
  (`thm_convergence_rate_of_aorhb_saddle_zero_coupling`) cover arbitrary $B$.

## Section-to-Module Mapping

| Paper section / appendix | Module (`Papers/arxiv_2406_09772/`) | Main formalized results |
|:--- |:--- |:--- |
| Sec. 1 (Eq. (1)), Sec. 2 (Eq. (12), Lemma 2.1), App. A (Lemma A.1, Eqs. (30a)–(30d); Lemma A.2, Eq. (31)) | `BregmanLemmas.lean` | Unique Hilbert minimizers, Nesterov Bregman two-sided bounds (`bregman_bounds`), three-point Bregman identity (`inner_grad_sub_eq_bregmanDivergence_three_point`), continuous-time strong Lyapunov comparison (`strong_lyapunov_exp_decay`) |
| Sec. 1–2 (Eqs. (3), (5)–(7), (14a)–(14b), Algorithm 1), App. C (Lemma C.1, Eq. (36)) | `StrongConvexFlow.lean` | Equivalence of second-order HB, velocity HB, and $2 \times 2$ AGD flows; continuous strong Lyapunov decay (`agdFlow_strong_lyapunov`, `agdFlow_exp_decay`); bidirectional equivalence between two-variable `AOR-HB` and three-term Algorithm 1 (`isAORHBTwoVarStep_forall_iff_threeTerm`) |
| Sec. 1–2 (Eqs. (3), (6)–(7)), App. C (Lemma C.1) | `StrongConvexFlowExistence.lean` | Global Banach/Hilbert Picard–Lindelöf IVP existence and uniqueness on $\mathbb{R}$ and $[0, \infty)$ for `IsVelocityHeavyBallFlow`, `IsHeavyBallFlow`, and `IsAGDFlow` under Lipschitz gradients (`existsUnique_isVelocityHeavyBallFlow`, `existsUnique_isHeavyBallFlow`, `existsUnique_isAGDFlow`), unconditional exponential decay from arbitrary initial states (`agdFlow_unconditional_exp_decay`, `velocityHeavyBallFlow_unconditional_exp_decay`, `heavyBallFlow_unconditional_exp_decay`), and 2D witness |
| Sec. 2 (Eqs. (15)–(22)) | `StrongConvexQuad.lean` | Quadratic operator and block-matrix Loewner bounds (`quadOp_loewner`, `quadBlockD_posSemidef_loewner_lower`, `quadBlockD_posSemidef_loewner_upper`), $\pm\sqrt{\lambda(A)/\mu}$ eigenpairs, quadratic `AOR-HB` convergence (`quad_aorhb_convergence_rate`) |
| Sec. 1 (Theorem 1.1, Eq. (8)), App. C (Lemma C.2, Eqs. (37)–(40)) | `StrongConvexAOR.lean` | Cross-term Bregman bounds (`agdLyapunovBregman_cross_bounds`), modified Lyapunov telescoping bridge (`agdModifiedLyapunov_diff_eq`), and **Theorem 1.1** (`thm_convergence_rate_of_aorhb`, `thm_convergence_rate_of_aorhb_hilbert`, `thm_convergence_rate_of_aorhb_threeTerm`) |
| Sec. 1 (Eq. (9)), App. D (Eqs. (41)–(46), Theorem D.1, Eq. (47)) | `NonStrongAOR.lean` | Equivalence of `AOR-HB-0` and dynamic-rescaling HNAG (`isAORHB0TwoVarStep_iff_isHNAGStep`), continuous HNAG decay (`hnagFlow_lyapunov_decay`), and global $\mathcal{O}(1 / k^2)$ convergence (**Theorem D.1**: `hnag_convergence_rate`, `aorhb0_twoVar_convergence_rate`, `aorhb0_recurrence_convergence_rate`) |
| Sec. 1–2 (Eqs. (10), (23), Algorithm 2), App. E (Lemma E.1, Theorem E.1, Eq. (49)) | `CompositeAOR.lean` | Composite Fermat subdifferential optimality, continuous flow decay (`compositeFlow_strong_lyapunov`, `compositeFlow_exp_decay`), proximal equivalence with Algorithm 2 (`isCompositeAORHBStep_iff_proximalMap`), and **Theorem E.1** (`thm_convergence_rate_of_aorhb_composite`, `thm_convergence_rate_of_aorhb_composite_prox`) |
| Sec. 1 ($2 \times 2$ monotone flow), Sec. 3 (Eqs. (11), (24)–(25)), App. G.1–G.2 (Theorem G.1, Theorem G.2) | `MonotoneAndSaddleFlow.lean` | Skew-operator strong monotonicity and unique zero (`existsUnique_monotoneOp_eq_zero`), **Theorem G.1** (`monotoneAccFlow_strong_lyapunov`, `monotoneAccFlow_exp_decay`), block symmetric-part matrix inequality (`posSemidef_symPart_monotoneFlowQuadMatrix_sub`), saddle KKT uniqueness (`existsUnique_saddlePoint_of_strongConvexOn`), and **Theorem G.2** (`hbSaddleFlow_strong_lyapunov`, `hbSaddleFlow_exp_decay`) |
| Sec. 3 (Eq. (25)), App. G.1–G.2 (Theorem G.1, Theorem G.2) | `SaddleFlowExistence.lean` | Global Banach/Hilbert Picard–Lindelöf IVP existence and uniqueness on $[0, \infty)$ and $\mathbb{R}$ for `IsMonotoneAccFlow`, `IsAGDFlowIci`, and `IsHBSaddleFlow` under Lipschitz gradients (`exists_isMonotoneAccFlow_and_unique_on_Ici`, `exists_isHBSaddleFlow_and_unique_on_Ici`), unconditional exponential decay for **Theorem G.1** (`monotoneAccFlow_unconditional_exp_decay`) and **Theorem G.2** (`hbSaddleFlow_unconditional_exp_decay`, `hbSaddleFlow_unconditional_exp_decay_adjoint`) from arbitrary initial states, and 2D witness |
| Sec. 1 & 3 (Theorem 1.2, Algorithm 3), App. F (Eq. (50)), App. G.3 (Lemma G.1, Lemma G.2, Eqs. (58)–(68)) | `SaddleAOR.lean` | Explicit Algorithm 3 equivalence (`isAORHBSaddleStep_iff_explicit`), closed-form optimal step size $\alpha^*$ (`sSup_aorhbSaddleStepBound_eq_optAlpha`), block spectral bounds (**Lemma G.1**: `saddleDμ_posSemidef_loewner_lower`, `saddleDμ_inv_mul_saddleBsym_eigenvector_of_svd`), amended **Lemma G.2** (`saddleLyapunovBregman_cross_bounds`), and **Theorem 1.2** (`thm_convergence_rate_of_aorhb_saddle`, `thm_convergence_rate_of_aorhb_saddle_hilbert`) |
| Sec. 3 Remark 3.1 (Eq. (26)), App. H (Algorithm 4, Theorem H.1, Eqs. (70)–(71)) | `SaddleImplicitAOR.lean` | Lax–Milgram and finite-dimensional Schur-complement solves (`isAORHBSaddleIStep_iff_schurSolve`, `isUnit_saddleImplicitBlockMatrix`), Algorithm 4 (`aorhbSaddleISeq`), and $\|B\|$-independent **Theorem H.1** (`thm_convergence_rate_of_aorhb_saddleI`, `thm_convergence_rate_of_aorhb_saddleI_hilbert`) |
| Sec. 4.3 (Eq. (29)), App. B.4 (Eqs. (32)–(33)), multi-dimensional benchmarks | `SaddleApplications.lean` | Regularized ERM Fenchel saddle duality (`iSup_saddleLagrangian_eq_ermPrimalObj`), MSPBE primal-dual equivalence and convergence (`isSaddlePointOn_mspbe_iff`, `mspbe_aorhb_saddle_convergence`, `mspbe_aorhb_saddleI_convergence`), and two-dimensional `EuclideanSpace ℝ (Fin 2)` benchmarks |
| Source discrepancy counterexamples (`## Formalization Notes`) | `SourceCounterexamples.lean` | Two-dimensional counterexamples on `EuclideanSpace ℝ (Fin 2)` (`counterexample_printed_composite_flow`, `counterexample_printed_composite_step`, `counterexample_printed_saddle_lyapunov_bounds`, `counterexample_printed_saddle_correction_and_bridge`) |
