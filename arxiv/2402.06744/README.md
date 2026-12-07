# The Energy Landscape of the Kuramoto Model in Random Geometric Graphs in a Circle

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The energy landscape of the Kuramoto model in random geometric graphs in
a circle* (`arXiv:2402.06744v2`) by Cecilia De Vita, Julián Fernández Bonder, and Pablo Groisman,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

While formalizing Cecilia De Vita, Julián Fernández Bonder, and Pablo Groisman, *The energy
landscape of the Kuramoto model in random geometric graphs in a circle* (`arXiv:2402.06744v2`), we
recorded five minor prefactor, boundary-compatibility, finite-$n$ regime, and sign-bound
adjustments. None of these affect the main twisted-state theorem (**Theorem 1.1**). Each note below
cites the exact location in the preprint, explains the mathematical adjustment, points to a
compiling counterexample where applicable on circle random geometric graphs satisfying the paper's
standing assumptions, and cites the sharp statement proved in Lean.

---

### 1. Unordered-Edge Factor `1 / 2` in Proposition 3.1

- **Source location**: `arXiv:2402.06744v2`, Section 3, Proposition 3.1, the passage from
  Equation (3.2) to $\mathsf{E}(u)$ in its proof, and the specialization to $u_q(x) = q x$ in the
  proof of Theorem 1.1.
- **Note**: The Poissonized Kuramoto energy $\mathsf{E}(u)$ carries prefactor
  $\frac{\pi}{2 n^2 \varepsilon_n^3}$, whereas the single-vertex neighbor sum $Z_i^n$
  (Equation (3.2)) carries prefactor $\frac{\pi}{n \varepsilon_n^3}$. Consequently,
  $$\mathsf{E}(u) = \frac{1}{2n} \sum_{i=0}^{\mathsf{N}-1} Z_i^n$$
  (`poissonKuramotoEnergy_eq_half_sum_poissonVertexSum` in
  `Papers/arxiv_2402_06744/PoissonDePoissonization.lean`). The proof of Proposition 3.1 writes
  $\mathsf{E}(u) = \frac{1}{n} \sum_{i=1}^{\mathsf{N}} Z_i^n$, omitting the factor $\frac{1}{2}$.
  Because $\mathbb{E}[Z_i^n] \to \frac{1}{12\pi} \int_0^{2\pi} |u'(x)|^2 \, dx$
  (**Lemma 3.3**), the true in-probability limit of $E_n(u)$ and $\mathsf{E}(u)$ is
  $\frac{1}{24\pi} \int_0^{2\pi} |u'(x)|^2 \, dx$ (giving $\frac{q^2}{12}$ for $u_q(x) = qx$),
  rather than $\frac{1}{12\pi} \int_0^{2\pi} |u'(x)|^2 \, dx$ ($\frac{q^2}{6}$). Note that since
  $\frac{q^2}{12} < \frac{q^2}{5}$ for every $q \ne 0$, the separation event $A_{n,q}$ in the proof
  of Theorem 1.1 still has probability tending to $1$.
- **Compiling counterexample**: `not_tendsto_sampleKuramotoEnergy_id_one_div_twelve_pi`
  (`Papers/arxiv_2402_06744/PoissonLLN.lean`), showing for $u(x) = x$ ($u \in C^2([0, 2\pi])$ with
  $e^{\mathrm{i} u(2\pi)} = e^{\mathrm{i} u(0)}$) and $\varepsilon_n = n^{-3/4}$ (satisfying
  Equation (1.1)) that $E_n(u)$ does not converge in probability to
  $\frac{1}{12\pi} \int_0^{2\pi} |u'(x)|^2 \, dx = \frac{1}{6}$.
- **Sharp amended statement**: `tendsto_measureReal_abs_sampleKuramotoEnergy_sub_deriv`,
  `tendsto_measureReal_abs_sampleKuramotoEnergy_sortedCircleSample_sub`,
  `tendsto_measureReal_abs_poissonKuramotoEnergy_sub`, and
  `tendsto_measureReal_abs_sampleKuramotoEnergy_twisted_sub`
  (`Papers/arxiv_2402_06744/PoissonLLN.lean`).

---

### 2. Circle Seam Compatibility in Proposition 3.1 and Lemmas 3.2–3.3

- **Source location**: `arXiv:2402.06744v2`, Section 3, Proposition 3.1, Lemma 3.2, and Lemma 3.3,
  compared with the standing circle-valued function convention in Section 1.
- **Note**: In Section 1, test functions are introduced as maps into $\mathbb{S}^1$, equivalently
  real lifts $u \colon [0, 2\pi] \to \mathbb{R}$ satisfying $u(2\pi) = u(0) + 2 q \pi$ for some
  $q \in \mathbb{Z}$ (i.e. $e^{\mathrm{i} u(2\pi)} = e^{\mathrm{i} u(0)}$). The standalone
  statement of Proposition 3.1 writes only $u \in C^2([0, 2\pi], \mathbb{R})$ without repeating
  this seam condition, and the same standing condition applies to Lemmas 3.2 and 3.3. If
  $e^{\mathrm{i} u(2\pi)} \ne e^{\mathrm{i} u(0)}$, pairs of circle nodes $(x_i, x_j)$ straddling
  $0 \equiv 2\pi$ within geodesic distance $\varepsilon_n$ experience an $O(1)$ phase jump
  $1 - \cos(u(x_j) - u(x_i)) \asymp 1 - \cos(u(2\pi) - u(0)) > 0$; multiplying
  $\asymp n^2 \varepsilon_n^2$ such edges by the scaling factor
  $\frac{\pi}{2 n^2 \varepsilon_n^3}$ drives $E_n(u)$ to $+\infty$ at rate
  $\Theta(\varepsilon_n^{-1})$.
- **Compiling counterexample**: `tendsto_sampleKuramotoEnergy_half_id_atTop_in_prob` and
  `not_exists_tendsto_sampleKuramotoEnergy_half_id` (`Papers/arxiv_2402_06744/PoissonLLN.lean`),
  proving for $u(x) = x / 2 \in C^2([0, 2\pi], \mathbb{R})$ and $\varepsilon_n = n^{-3/4}$ that
  $E_n(u) \to +\infty$ in probability and hence fails to converge in probability to any finite real
  limit.
- **Sharp amended statement**: `tendsto_measureReal_abs_sampleKuramotoEnergy_sub_deriv` and
  `tendsto_measureReal_abs_avg_poissonVertexSum_sub` (`Papers/arxiv_2402_06744/PoissonLLN.lean`),
  as well as `abs_covariance_poissonVertexSum_le` and
  `eventually_abs_covariance_poissonVertexSum_le` (`Papers/arxiv_2402_06744/PoissonCovariance.lean`),
  each including the explicit circle-seam hypothesis
  `Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)` from Section 1.

---

### 3. Sufficiently Large $n$ Regime in Lemma 3.2

- **Source location**: `arXiv:2402.06744v2`, Section 3, Lemma 3.2.
- **Note**: Lemma 3.2 states that for $i \ne j$,
  $$|\mathrm{Cov}(Z_i^n, Z_j^n)| \le \frac{4 \|(u')^2\|_\infty^2 \varepsilon_n}{\pi}.$$
  For finite $n$ with small $n \varepsilon_n$, however, the shared-edge contribution to
  $\mathrm{Cov}(Z_i^n, Z_j^n)$ scales as $\Theta(1 / (n^2 \varepsilon_n))$, which exceeds
  $4 \|(u')^2\|_\infty^2 \varepsilon_n / \pi$ unless $n \varepsilon_n$ is sufficiently large.
  Specifically, the explicit finite-$n$ bound proved in `abs_covariance_poissonVertexSum_le` gives
  $$|\mathrm{Cov}(Z_i^n, Z_j^n)| \le \|(u')^2\|_\infty^2 \left(\frac{\pi}{4 n^2 \varepsilon_n} + \frac{7}{4 n}\right)$$
  for all $n \ge 1$ and $\varepsilon_n \in (0, \pi]$. Under the standing scaling regime
  (Equation (1.1)), $n \varepsilon_n \to \infty$ and $\varepsilon_n \to 0$, so
  $n \varepsilon_n \ge \pi$ and $\varepsilon_n \in (0, \pi]$ hold eventually, yielding the paper's
  bound $4 \|(u')^2\|_\infty^2 \varepsilon_n / \pi$ for all sufficiently large $n$. This does not
  affect Lemma 3.3, Proposition 3.1, or Theorem 1.1.
- **Sharp statements**: `abs_covariance_poissonVertexSum_le` (explicit finite-$n$ bound) and
  `eventually_abs_covariance_poissonVertexSum_le` (asymptotic bound under `∀ᶠ n in atTop`,
  specifically once `n * ε n ≥ π` and `ε n ∈ (0, π]`), both in
  `Papers/arxiv_2402_06744/PoissonCovariance.lean`.

---

### 4. Quarter-Turn Common-Neighbor Energy Constant (Proof of Theorem 1.1)

- **Source location**: `arXiv:2402.06744v2`, Section 3, proof of Theorem 1.1 (immediately following
  Equation (3.8)).
- **Note**: When an equilibrium $u_q^*$ has an adjacent pair $k \sim \ell$ with phase
  separation $|u_q^*(x_k) - u_q^*(x_\ell)| \ge \frac{\pi}{2}$, the proof bounds the energy below by
  $$E_n(u_q^*) \ge \frac{\pi}{n^2 \varepsilon_n^3} N_{k,\ell} = \kappa N_{k,\ell}, \qquad
    \kappa := \frac{\pi}{n^2 \varepsilon_n^3}.$$
  For a common neighbor $m$ of $k$ and $\ell$ sitting at the midpoint phase between $u_q^*(x_k)$
  and $u_q^*(x_\ell)$ when $|u_q^*(x_k) - u_q^*(x_\ell)| = \frac{\pi}{2}$, the two incident
  unordered edges $\{k, m\}$ and $\{\ell, m\}$ contribute
  $\kappa \big((1 - \cos\frac{\pi}{4}) + (1 - \cos\frac{\pi}{4})\big) = (2 - \sqrt{2})\kappa
  \approx 0.5858\,\kappa$ rather than $\kappa$. Because $2 - \sqrt{2} > \frac{1}{2} > 0$, the
  common-neighbor lower bound still diverges at rate $\Theta((n \varepsilon_n^2)^{-1})$ and the
  asymptotic-stability argument for Theorem 1.1 holds unchanged.
- **Compiling counterexample**: `exists_openGeometricGraph_geodesicDist_ge_pi_div_two_kuramotoEnergy_lt`
  (`Papers/arxiv_2402_06744/SectorBoundary.lean`; see also
  `exists_geodesicDist_ge_pi_div_two_kuramotoTorusEnergy_lt_mul_ncard` in
  `Papers/arxiv_2402_06744/KuramotoLandscape.lean`), exhibiting `5` distinct points on
  `AddCircle (2 * Real.pi)` with connected circle geometric graph `openGeometricGraph ω r`, a
  zero-sum configuration $u$, and adjacent vertices $k \sim \ell$ at geodesic phase distance
  $\frac{\pi}{2}$ with $N_{k,\ell} = 3$ common neighbors whose total energy is
  $(7 - 3\sqrt{2})\kappa < 3\kappa = \kappa N_{k,\ell}$.
- **Sharp amended statement**: `two_sub_sqrt_two_mul_ncard_commonNeighbors_le_kuramotoTorusEnergy`
  (`Papers/arxiv_2402_06744/KuramotoLandscape.lean`), proving the sharp bound
  $E_n(u) \ge (2 - \sqrt{2})\kappa N_{k,\ell}$ (and $E_n(u) \ge \kappa + (2 - \sqrt{2})\kappa
  N_{k,\ell}$ when including the edge $\{k, \ell\}$ itself).

---

### 5. Absolute Value in Growing Winding-Number Condition (Section 4.2)

- **Source location**: `arXiv:2402.06744v2`, Section 4.2 (*Bounds for the existence of $u_q$*).
- **Note**: Section 4.2 first derives the two-sided threshold
  $|q| < \frac{1}{2\sqrt{n}\varepsilon_n}$ from $(8 n \varepsilon_n^2)^{-1} > q^2 / 4$, and then
  states for $n$-dependent winding numbers that if $q_n < \frac{1}{2\sqrt{n}\varepsilon_n}$ for $n$
  large enough, the probability of an asymptotically stable equilibrium of index $q_n$ tends to
  $1$, omitting the absolute value $|q_n|$. Any negative sequence with
  $|q_n| > \lfloor (n - 1) / 2 \rfloor$ satisfies $q_n < 0 < \frac{1}{2\sqrt{n}\varepsilon_n}$
  while having empty winding sector $K_{q_n} = \emptyset$ (`torusSector_nonempty_iff` in
  `Papers/arxiv_2402_06744/TorusIndex.lean`).
- **Compiling counterexample**: `not_tendsto_twistedEq_neg_natCast`
  (`Papers/arxiv_2402_06744/TwistedStates.lean`), showing for $\varepsilon_n = n^{-3/4}$ and
  $q_n = -n$ that $q_n < \frac{1}{2\sqrt{n}\varepsilon_n}$ holds eventually while the event of an
  asymptotically stable equilibrium of index $q_n$ has probability $0$ for every $n$.
- **Sharp amended statement**: `tendsto_measureReal_hasAsymptoticallyStableTwistedEq_seq` and
  `tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_seq_succ`
  (`Papers/arxiv_2402_06744/TwistedStates.lean`), proved under the two-sided bound
  $|(q_n : \mathbb{R})| < \frac{1}{2\sqrt{n}\varepsilon_n}$.

## Source & Attribution

- **Title**: *The energy landscape of the Kuramoto model in random geometric graphs in a circle*
- **Author(s)**: Cecilia De Vita, Julián Fernández Bonder, Pablo Groisman
- **Copyright**: Copyright © 2024 Cecilia De Vita, Julián Fernández Bonder, Pablo Groisman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.06744 (`arXiv:2402.06744v2`); DOI: https://doi.org/10.1137/24m1642111; *SIAM Journal on Applied Dynamical Systems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, propositions, and theorems reside in
`namespace Papers.arxiv_2402_06744` and depend solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or conditional conjecture
hypotheses.

- **Formalized in full**:
  - **Section 1 (Introduction & Main Result)**: open-ball random geometric graphs on the circle,
    counterclockwise vertex sorting, scaling regime $n \varepsilon_n^2 \to 0$ and
    $n \varepsilon_n / \log n \to \infty$ (Equation (1.1)) with power-law witnesses
    $\varepsilon_n = n^{-a}$ for $1/2 < a < 1$, the scaled homogeneous Kuramoto gradient system
    (Equation (1.2)) restricted to the invariant zero-sum hyperplane, and **Theorem 1.1**
    in counterclockwise-sorted, $(n+1)$-indexed, and unsorted-graph forms.
  - **Section 2 (Geometry of the space $\mathbb{T}^n$)**: signed geodesic angle
    $\theta \circleddash \theta'$, open dense non-antipodal domain
    $\mathcal{D} \subset \mathbb{T}^n$, discrete winding index $I(\mathbf{z})$ identified both with
    `Circle.degree` of the piecewise-geodesic loop $\gamma_{\mathbf{z}}$ and with the complex
    contour integral $\frac{1}{2\pi\mathrm{i}} \int_{\gamma_{\mathbf{z}}} \frac{dz}{z}$, open
    connected components $K_q = I^{-1}(\{q\})$ homeomorphic to $\mathbb{S}^1 \times \Delta_{n,q}$,
    frontier $\partial K_q = \overline{K_q} \setminus \mathcal{D}$, torus partition
    $\mathbb{T}^n = \bigcup_{q \in \mathbb{Z}} K_q \cup \bigcup_{q \in \mathbb{Z}} \partial K_q$,
    exact nonemptiness condition $|q| \le \lfloor (n-1)/2 \rfloor$, and shared alternating
    antipodal boundary witness $(1, -1, 1, -1, \dots)$.
  - **Section 3 (Proof of the main theorem)**: Poissonization and de-Poissonization of the sampled
    Kuramoto energy in $L^1$ and in probability, continuum Taylor kernel asymptotics
    (Equation (3.1)), uniform $O(\varepsilon_n)$ covariance bound (**Lemma 3.2**), Poissonized law
    of large numbers (**Lemma 3.3**), continuum Dirichlet-energy limit in probability
    (**Proposition 3.1**), Bernstein degree concentration (Equations (3.3)–(3.4)), multiplicative
    Chernoff common-neighbor concentration (Equation (3.5)), antipodal boundary energy lower bound
    (Equation (3.6)), almost-sure and in-probability boundary divergence (Equation (3.7)),
    high-probability separation event $A_{n,q}$, quarter-turn Hessian coercivity (Equation (3.8)),
    variational local minima, and nonlinear Lyapunov plus exponential asymptotic stability in every
    sector $K_q$.
  - **Section 4 (Discussion)**: random geometric graphs on an $\varepsilon_n$-tubular
    neighborhood $C^{\varepsilon_n} \subset \mathbb{R}^d$ ($d \ge 2$) via angular projection
    measure preservation (Section 4.1e), growing winding numbers
    $|q_n| < \frac{1}{2\sqrt{n}\varepsilon_n}$ (Section 4.2), invariance under arbitrary positive
    coupling scales $\kappa_n > 0$ (Section 4.3), and incompatibility of $n \varepsilon_n^2 \to 0$
    with $n \varepsilon_n^d / \log n \to \infty$ for $d \ge 2$ versus $d = 1$ (Section 4.4,
    Equation (4.1)).
- **Out of scope (informal prose remarks)**:
  - Section 1: passing remark noting that $\sin(\theta)$ may be replaced by general odd
    $2\pi$-periodic functions $J(\theta) = \theta + o(\theta^2)$.
  - Section 4.1a–d: heuristic outlook remarks describing $k$-nearest-neighbor graphs, random-radius
    Boolean models, random $N$-nearest-neighbor graphs, and kernel-weighted graphs as related
    families where the authors expect analogous behavior, without theorem statements or proofs.

## Canonical Shared Carriers

| Mathematical object | Upstream Lean carrier |
|:--- |:--- |
| Circle with normalized Haar measure | `AddCircle (2 * Real.pi)`, `AddCircle.haarAddCircle` |
| Unit circle, geodesic metric, and winding degree | `Circle`, `Circle.geodesicDist`, `Circle.degree` |
| Finite i.i.d. uniform circle samples | `ProbabilityTheory.uniformSampleMeasure` (`circleSampleMeasure`) |
| Infinite i.i.d. circle sequence & Poisson coupling | `Measure.infinitePi`, `ProbabilityTheory.poissonMeasure` |
| Graphs, vertex degrees, and connectivity | `SimpleGraph (Fin n)`, `SimpleGraph.Connected` |
| Phase space, gradient, and autonomous ODE flow | `EuclideanSpace ℝ (Fin n)`, `ODE.cyclicPrev` |

## Section-to-Module Mapping

| Source section (`arXiv:2402.06744v2`) | Module | Key declarations |
|:--- |:--- |:--- |
| §1, Equation (1.1) | `Papers/arxiv_2402_06744/RandomGeometricGraph.lean` | `openGeometricGraph`, `circleSampleMeasure`, `infiniteCircleMeasure`, `sortedCircleSample`, `summable_pow_mul_exp_neg_mul_of_regime`, `tendsto_mul_rpow_neg_sq_zero` |
| §3, Equations (3.3)–(3.5) | `Papers/arxiv_2402_06744/GraphConcentration.lean` | `measureReal_exists_abs_degree_sub_gt_le`, `measureReal_exists_two_mul_le_degree_le`, `measureReal_exists_adj_and_commonNeighbors_lt_le`, `measureReal_compl_sortedAngleSample_gap_and_connected_le` |
| §2 | `Papers/arxiv_2402_06744/TorusIndex.lean` | `signedGeodesicAngle`, `torusIndexDomain`, `torusIndex`, `degree_torusGeodesicLoop`, `sum_contourIntegral_eq_torusIndex`, `torusSector`, `torusSectorHomeomorph`, `connectedComponentIn_torusIndexDomain_eq_torusSector`, `frontier_torusSector_eq`, `torusSector_nonempty_iff` |
| §1 (Equation (1.2)), §3 (Equations (3.6), (3.8)), §4.3 | `Papers/arxiv_2402_06744/KuramotoLandscape.lean` | `kuramotoScale`, `kuramotoEnergy`, `kuramotoVectorField`, `gradient_kuramotoEnergy`, `kuramotoZeroSumSubspace`, `exists_pos_kuramotoHessian_coercive`, `IsLocalMinKuramotoEq`, `IsAsymptoticallyStableKuramotoEq`, `exists_asymptoticallyStableKuramotoEq_of_sector_bounds`, `isAsymptoticallyStableKuramotoEq_iff_of_pos` |
| §3, Equation (3.2) | `Papers/arxiv_2402_06744/PoissonDePoissonization.lean` | `sampleKuramotoEnergy`, `poissonProcessMeasure`, `poissonKuramotoEnergy`, `poissonVertexSum`, `poissonKuramotoEnergy_eq_half_sum_poissonVertexSum`, `tendsto_integral_abs_poissonKuramotoEnergy_sub_prefixKuramotoEnergy` |
| §3, Equation (3.1) | `Papers/arxiv_2402_06744/ContinuumLimit.lean` | `tendsto_mul_integral_one_sub_cos_nhdsGT_zero`, `tendsto_mul_integral_one_sub_cos_nhdsGT_zero_deriv` |
| §3, Lemma 3.2 | `Papers/arxiv_2402_06744/PoissonCovariance.lean` | `variance_sampleKuramotoEnergy_le`, `integral_poissonVertexSum`, `eventually_integral_sq_poissonVertexSum_le`, `abs_covariance_poissonVertexSum_le`, `eventually_abs_covariance_poissonVertexSum_le` |
| §3, Proposition 3.1 & Lemma 3.3 | `Papers/arxiv_2402_06744/PoissonLLN.lean` | `tendsto_measureReal_abs_sampleKuramotoEnergy_sub_deriv`, `tendsto_measureReal_abs_sampleKuramotoEnergy_sortedCircleSample_sub`, `tendsto_measureReal_abs_avg_poissonVertexSum_sub`, `tendsto_measureReal_abs_sampleKuramotoEnergy_twisted_sub` |
| §3, Equations (3.6)–(3.8) | `Papers/arxiv_2402_06744/SectorBoundary.lean` | `sortedOpenGeometricGraph`, `sectorBoundaryInfEnergy`, `ae_tendsto_sInf_frontier_kuramotoTorusEnergy_atTop`, `exists_asymptoticallyStableKuramotoEq_sorted_of_good`, `asymptoticallyStableKuramotoEq_unsorted_of_sorted` |
| §4.1e, §4.4 (Equation (4.1)) | `Papers/arxiv_2402_06744/TubularNeighborhood.lean` | `circleTubularNeighborhood`, `circleTubularProj`, `measurePreserving_circleTubularProj_tubularSampleMeasure`, `not_exists_higherDim_scaling_regime`, `exists_oneDim_scaling_regime` |
| §1 (Theorem 1.1), §3, §4.1e, §4.2, §4.3 | `Papers/arxiv_2402_06744/TwistedStates.lean` | `HasAsymptoticallyStableTwistedEq`, `tendsto_measureReal_hasAsymptoticallyStableTwistedEq`, `tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_succ`, `tendsto_measureReal_hasAsymptoticallyStableTwistedEq_seq`, `tendsto_tubularSampleMeasure_hasAsymptoticallyStableTwistedEq`, `exists_powerLaw_twisted_landscape_witness` |

## Statement & Proof Notes

Five minor constant, boundary-seam, finite-$n$ regime, and sign-bound adjustments encountered while
formalizing `arXiv:2402.06744v2`—together with their sharp statements and compiling counterexamples
on circle random geometric graphs—are documented in `## Formalization Notes`. None of them affect
the validity of **Theorem 1.1**.
