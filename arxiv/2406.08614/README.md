# Percolation with Random One-Dimensional Reinforcements (`arXiv:2406.08614`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of A. Nascimento, R. Sanchis, and D. Ungaretti, *Percolation with random one-dimensional reinforcements*, [`arXiv:2406.08614v1`](https://arxiv.org/abs/2406.08614v1) (`main.tex`).

## Formalization Notes

- **Standing infiniteness assumption**: Proposition 1 (`overlapRegion_eq_univ_ae_iff`) carries `[Infinite V]` explicitly matching Section 1 (`main.tex` line 166), with `exists_finite_graph_integrable_overlapRegion_eq_univ` verifying necessity on `⊤ : SimpleGraph (Fin 2)`.
- **Smooth inverse in Lemma 1**: `exists_improved_moment_of_integrable` constructs $f$ piecewise-linearly and strictly increasing on $[0, \infty)$ so $x \mapsto x f(x)$ has an exact two-sided inverse $g$.
- **Layer alignment & joint shifts in Theorem 1**: `OverlapCones.lean` and `Overlap.lean` align the cone-layer sum index to `Set.Ici n₀`, use threshold `2 * n₀` from Definition 2, and shift the joint event `{Λ ∈ overlapGoodEnv} ∩ {annealedConfig ∈ overlapConeDisconnEvent}`.
- **Bounded radii, generalized inverse & `q = 0` in Theorem 2**: `inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball` handles bounded $X$ via deterministic finite cylinders (`inhomBondTheta_cylinder_eq_zero`), `stackPhiInv` gives the right-continuous generalized inverse $\psi(y) = \sup\{m \in \mathbb{N} \mid \varphi(m) \le y\}$ for discrete ball cardinalities, and at $q = 0$ the Stack box $B_0$ gives $p_c^{R(\Lambda)}(0) = 1$, with equality $p_c^{R(\Lambda)}(q) = p_c(G \square \mathbb{Z})$ on $(p_c(G \square \mathbb{Z}), 1)$.

Verified discrepancies in `main.tex` (`arXiv:2406.08614v1`) relative to the paper's standing and local assumptions, together with compiling Lean 4 counterexamples and proved adjusted formulations in `Papers.arxiv_2406_08614`.

### 1. Exponential Metric-Ball Growth Bound (Equation (3), `main.tex` lines 189–191)

- **Compiled source statement**: Under the standing assumption that $G = (V, E)$ is a locally finite, connected, infinite, quasi-transitive graph (`main.tex` line 166) with maximum degree $\Delta_G = \max_{x \in V_0} \Delta_x$, Equation (3) (`main.tex` lines 189–191) states:
  $$|B_G^x(n)| \le \Delta_G^n.$$
- **Note**: Because $B_G^x(n) = \{v \in V : d_G(x, v) \le n\}$ includes the center $x$ itself at distance $0$, one has $|B_G^x(1)| = 1 + \deg_G(x)$. Whenever $x \in V_0$ attains $\deg_G(x) = \Delta_G$, this gives $|B_G^x(1)| = \Delta_G + 1 > \Delta_G^1$. On the bi-infinite integer line $G = \mathbb{Z}$ with nearest-neighbor edges (which satisfies all standing assumptions of Section 1: locally finite, connected, infinite, and vertex-transitive), $\Delta_{\mathbb{Z}} = 2$ while $|B_{\mathbb{Z}}^0(1)| = |\{-1, 0, 1\}| = 3 > 2^1$.
- **Counterexample (`Papers.arxiv_2406_08614.not_ncard_metricBall_le_maxDeg_pow`)**: Exhibits `G = SimpleGraph.hasse ℤ`, `x = 0`, `Δ = 2`, and `n = 1`, proving `∀ v : ℤ, G.degree v ≤ 2` and `¬ (G.metricBall 0 1).ncard ≤ 2 ^ 1` (exact value `3`).
- **Adjusted formulation (`Papers.arxiv_2406_08614.ncard_metricBall_le_exp`, `exists_exp_growth_of_isQuasiTransitive`)**: Proves $|B_G^x(n)| \le (\Delta_G + 1)^n$ for all $n \in \mathbb{N}$ via `SimpleGraph.ncard_metricBall_le`, and deduces $|B_G^x(r)| \le e^{c_G r}$ for all $r \ge 0$ with $c_G = \log(\Delta_G + 2) > 0$, preserving all downstream growth arguments of Sections 3–4.

### 2. Overlap Tail Cone Inclusion (Equation (18), `main.tex` lines 603–610)

- **Compiled source statement**: Defining $R^+ = \bigcup_{n \ge n_0} B(n, X_n)$ and $R^- = \bigcup_{n \ge n_0} B(-n, X_{-n})$ (`main.tex` lines 603–607), the text asserts on line 609:
  $$\text{"Since }\Lambda \in \mathcal{A}\text{, we have that } R^\pm \subset W^\pm\text{."}$$
- **Note**: By Definition 1 (`main.tex` lines 443–448), $W^+ = \bigcup_{n \ge 2n_0} B_G^o(g(n)) \times [n/2, \infty) \subseteq V \times [n_0, \infty)$ and $W^- \subseteq V \times (-\infty, -n_0]$, and Definition 2 only constrains $X_{\pm n}$ for $n \ge 2n_0$ into $W^\pm$. Because $X_{\pm n_0} \ge 1$ holds for every environment, every $n_0 \ge 1$ and $\Lambda \in \mathcal{A}(n_0)$ satisfies $(o, n_0 - 1) \in B(n_0, X_{n_0}) \subseteq R^+ \setminus W^+$ and $(o, -(n_0 - 1)) \in B(-n_0, X_{-n_0}) \subseteq R^- \setminus W^-$.
- **Counterexample (`Papers.arxiv_2406_08614.not_overlapTail_from_n0_subset_overlapUpCone`)**: On `G = SimpleGraph.hasse ℤ`, `o = 0`, `g(x) = 1 + Real.sqrt (max x 0) / 2`, `n₀ = 4`, and `Λ ≡ 1 ∈ overlapGoodEnv`, proves both `¬ (⋃ n ≥ 4, B(n, X_n)) ⊆ W^+` (via `(0, 3)`) and `¬ (⋃ n ≥ 4, B(-n, X_{-n})) ⊆ W^-` (via `(0, -3)`).
- **Adjusted formulation (`Papers.arxiv_2406_08614.overlapRegion_subset_of_mem_overlapGoodEnv`)**: Covers $R$ directly as $R \subseteq (B_G^o(g(2n_0)) \times [-n_0, n_0]) \cup W^+ \cup W^-$ without invoking $R^\pm \subseteq W^\pm$, leaving Equation (18) (`quenched_overlapConeDisconnEvent_ge_of_mem_overlapGoodEnv`) intact.

### 3. Stack Homogeneous Cone-Crossing Prefactor (Equation (23), `main.tex` lines 695–700)

- **Compiled source statement**: Inside the proof of Proposition 2, for $\Lambda \in A_k$ and $c > 0$ from Equation (4), Equation (23) states:
  $$\mathbb{P}_p(W_k^+ \leftrightarrow W_k^-) \le e^{-2 c l_0} \biggl(\sum_{n \ge 1} |B_G(\varphi^{-1}(n + L))|\, e^{-cn}\biggr)^2.$$
- **Note**: In Definition 3 (`main.tex` lines 674–679), the $n = 0$ layers of $W_k^\pm$ lie at height $Z(k) \pm l_0$ with radius $\varphi^{-1}(L + 1)$ and minimum vertical distance $2 l_0$. Shifting the index $n \ge 0$ to $m = n + 1 \ge 1$ replaces $2l_0 + n + n'$ by $2(l_0 - 1) + m + m'$, introducing a missing factor $e^{2c}$ (`e^{-2c(l_0 - 1)}` instead of `e^{-2c l_0}`). At $l_0 = 1$, the stated prefactor $e^{-2c l_0}$ is false under all standing, Lemma 3, and Proposition 2 hypotheses.
- **Counterexample (`Papers.arxiv_2406_08614.not_bondMeasure_real_stackCone_conn_le_paper`)**: On `G = SimpleGraph.hasse ℤ`, `o = 0`, `μ = Geom(1/2)` on `ℕ+`, `p = 1/1000 < p_c(ℤ²)`, `c = Real.log 200` (valid two-point decay rate on `ℤ²` via `bondTwoPoint_le_exp_decay_of_locallyFinite`), `φ(r) = ψ(r) = max r 0`, `L = 1`, `l₀ = 1`, `k = 1`, and `Λ ≡ 1 ∈ A_1` (`Z(1) = 2`), the length-2 path `(0, 3)-(0, 2)-(0, 1)` gives $\mathbb{P}_p(W_1^+ \leftrightarrow W_1^-) \ge p^2 = 10^{-6}$, while $e^{-2c}(\sum_{n \ge 1} (2n+3)200^{-n})^2 \le 40000^{-1}(1/10)^2 = 2.5 \times 10^{-7} < 10^{-6}$.
- **Adjusted formulation (`Papers.arxiv_2406_08614.bondMeasure_real_stackCone_conn_le`)**: Proves the corrected bound with prefactor $e^{-2c(l_0 - 1)}$ for all $l_0 \ge 1$ and $k \in \mathbb{Z}$; since $e^{-2c(l_0 - 1)} \to 0$ as $l_0 \to \infty$, Proposition 2 (`exists_stack_disconn_ge_of_summable`) holds verbatim.

### 4. Stack Exploration Failure Probability Bound (Equation (26), `main.tex` lines 789–796)

- **Compiled source statement**: In the proof of Theorem 2 (`main.tex` lines 789–792), the text writes:
  $$\mathbb{P}_{p,q}^\Lambda(T^+ > m) = \prod_{k=1}^m \mathbb{P}_{p,q}^\Lambda(\mathcal{E}_{n_k}\text{ failed}) \le \left(\frac{1}{2}(1 - q)^{c(G, l_0)}\right)^m \le \frac{1}{2^m}.$$
- **Note**: Proposition 2 gives a **lower** bound $\delta \coloneqq \frac{1}{2}(1 - q)^{c(G, l_0)} \le \mathbb{P}_{p,q}^\Lambda(\mathcal{E}_{n_k}\text{ succeeded})$, so the conditional failure probability is bounded above by $1 - \delta$, not by $\delta$. In particular, at $m = 1$ the claimed upper bound $\mathbb{P}_{p,q}^\Lambda(\mathcal{E}_{n_1}\text{ failed}) \le \delta$ is false whenever $q$ is sufficiently close to $1$.
- **Counterexample (`Papers.arxiv_2406_08614.not_inhomBondMeasure_fail_le_paper`)**: On `G = SimpleGraph.hasse ℤ`, `o = 0`, `μ = Geom(1/2)` on `ℕ+`, `p = 1/4 < p_c(ℤ²)`, `q = 4/5`, `φ(r) = ψ(r) = max r 0`, `L = 1`, `l₀ = 1`, `Λ ≡ 1 ∈ A_1`, and `k = 1` (`Z(1) = 2`), the two vertical edges `{s((0, 1), (0, 2)), s((0, 2), (0, 3))}` lie inside $B_1 \subseteq R(\Lambda)$ and join $W_1^-$ to $W_1^+$, giving failure probability $\ge q^2 = 16/25 > 1/2 \ge \frac{1}{2}(1 - q)^{c(\mathbb{Z}, 1)}$.
- **Adjusted formulation (`Papers.arxiv_2406_08614.ae_exists_stackDownCone_disconn_of_infinite`)**: Replaces $\delta^m$ by $(1 - \delta)^m$, which still converges to $0$ as $m \to \infty$ since $0 < \delta \le 1$, proving $\mathbb{P}_{p,q}^\Lambda(T^+ = \infty) = 0$ and Theorem 2 intact.

## Source & Attribution

- **Title**: *Percolation with random one-dimensional reinforcements*
- **Author(s)**: A. Nascimento, R. Sanchis, D. Ungaretti
- **Copyright**: Copyright © 2025 A. Nascimento, R. Sanchis, D. Ungaretti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08614v1 (`arXiv:2406.08614v1`); DOI: https://doi.org/10.1016/j.spa.2025.104704; Stochastic Processes and their Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, propositions, main theorems, corollaries, and domain witnesses are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero extra axioms.

- **Subcritical sharpness on quasi-transitive graphs** (`PaperLib.Probability.Percolation.QuasiTransitiveSharpness`): proves box-product quasi-transitivity (`SimpleGraph.IsQuasiTransitive.boxProd`) and Duminil-Copin–Tassion / Antunović–Veselić uniform exponential decay below $p_c^{\mathrm{bond}}$ on locally finite, connected, quasi-transitive graphs (`SimpleGraph.exists_subcritical_exp_decay_of_isQuasiTransitive`, `SimpleGraph.exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive`).
- **Overlap Model (`Papers.arxiv_2406_08614.Overlap`)**: proves the sharp dichotomy $\theta^\Lambda(p, q) = 0$ $\Lambda$-almost surely $\iff \mathbb{E}[X] < \infty$ for $0 \le p < p_c(G \square \mathbb{Z}) < q < 1$ (`inhomBondTheta_overlap_eq_zero_ae_iff`), together with the Szabó–Valesin deterministic-cylinder results $p_c(G \square \mathbb{Z}) \le p_c^{(F \times \mathbb{Z})}(q)$ for all $q \in [0, 1)$ (`bondCritProb_le_inhomCritProbCurve_cylinder`) and constant critical curve $p_c^{(F \times \mathbb{Z})}(q) = p_c(G \square \mathbb{Z})$ for $q \in (p_c(G \square \mathbb{Z}), 1)$ (`inhomCritProbCurve_cylinder_eq_bondCritProb`).
- **Stack Model (`Papers.arxiv_2406_08614.Stack`)**: proves $\theta^\Lambda(p, q) = 0$ $\Lambda$-almost surely whenever $\mathbb{E}[\log |B_G(X)|] < \infty$ for $0 \le p < p_c(G \square \mathbb{Z})$ and $0 \le q < 1$ both per parameter pair (`inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball`) and simultaneously across all $(p, q)$ (`inhomBondTheta_stack_eq_zero_forall_ae_of_integrable_log_ball`), critical-curve invariance (`inhomCritProbCurve_stack_eq_bondCritProb_ae_of_integrable_log_ball`), the exponential-growth ($\mathbb{E}[X] < \infty$) and polynomial-growth ($\mathbb{E}[\log X] < \infty$) corollaries, and concrete non-vacuity and heavy-tailed St. Petersburg witnesses on $\mathbb{Z}^2$.

See `## Formalization Notes` for the four verified source discrepancies, their compiling counterexamples, and their proved adjusted formulations (ball growth Equation (3), Overlap tail cone inclusion Equation (18), Stack crossing prefactor Equation (23), and exploration failure bound Equation (26)).

## Module Map

- [`Papers/arxiv_2406_08614.lean`](Papers/arxiv_2406_08614/): top-level umbrella re-exporting all paper modules.
- [`Papers/arxiv_2406_08614/Defs.lean`](Papers/arxiv_2406_08614/Defs.lean): ambient product graph `G □ SimpleGraph.hasse ℤ`, metric balls and boxes, inhomogeneous Bernoulli bond percolation measures $\mathbb{P}_{p,q}^{(R)}$ and critical curves $p_c(q)$, i.i.d. environment product law, and Overlap/Stack reinforcement regions (Equations (1)–(3), (5)–(7), (9)–(11), (19)–(20)).
- [`Papers/arxiv_2406_08614/ImprovedMoment.lean`](Papers/arxiv_2406_08614/ImprovedMoment.lean): de la Vallée Poussin improved-moment lemma (Lemma 1), infinite first moment criterion (Proposition 1), and nontrivial domain witnesses.
- [`Papers/arxiv_2406_08614/OverlapCones.lean`](Papers/arxiv_2406_08614/OverlapCones.lean): Overlap upwards/downwards cones (Definition 1), layer decomposition (Equation (13)), good environment events (Definition 2, Lemma 2), homogeneous crossing decay (Equation (15)), and quenched disconnection bounds (Equations (16), (18)).
- [`Papers/arxiv_2406_08614/Overlap.lean`](Papers/arxiv_2406_08614/Overlap.lean): annealed uniform coupling, vertical-shift ergodicity, Theorem 1 (Equation (8)), and the Szabó–Valesin cylinder corollary (Remark 1).
- [`Papers/arxiv_2406_08614/StackSymmetry.lean`](Papers/arxiv_2406_08614/StackSymmetry.lean): vertical reflection symmetry and Lemma 3 on bilateral recurrence of good Stack environments.
- [`Papers/arxiv_2406_08614/StackCones.lean`](Papers/arxiv_2406_08614/StackCones.lean): Stack cones (Definition 3), quenched cone disconnection (Proposition 2), logarithmic ball-growth inverse (Proposition 3), and finite-reinforced cluster reductions.
- [`Papers/arxiv_2406_08614/StackExploration.lean`](Papers/arxiv_2406_08614/StackExploration.lean): sequential adaptive boundary explorations $\mathcal{E}_{n_k}$, $\mathcal{E}_{n_{-k}}$ and hitting times $T^+$, $T^-$ (Equations (26)–(28)).
- [`Papers/arxiv_2406_08614/Stack.lean`](Papers/arxiv_2406_08614/Stack.lean): finite-cylinder blockade persistence, Theorem 2, critical-curve invariance, exponential and polynomial ball-growth corollaries, and nontrivial witnesses.

## Correspondence with Source Paper

| Source Location | Lean Declaration (`Papers.arxiv_2406_08614`) |
|:--- |:--- |
| Equation (1) (`main.tex`:168) | `verticalProd`, `verticalShiftIso`, `edist_verticalProd` |
| Equations (2)–(3) (`main.tex`:180–191) | `realMetricBall`, `box`, `ncard_metricBall_le_exp`, `exists_exp_growth_of_isQuasiTransitive`, `not_ncard_metricBall_le_maxDeg_pow` |
| Equation (4) (`main.tex`:194) | `SimpleGraph.IsQuasiTransitive.boxProd`, `SimpleGraph.exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive` |
| Equation (5) (`main.tex`:211) | `edgeInRegion`, `inhomBondProfile`, `inhomBondMeasure`, `inhomBondTheta`, `inhomCritProbCurve` |
| Lemma 1 (`main.tex`:231) | `tendsto_inv_div_zero_of_mul_tendsto`, `exists_improved_moment_of_integrable` |
| Equations (6)–(7) (`main.tex`:274–280) | `overlapBox`, `overlapRegion` |
| Theorem 1, Equation (8) (`main.tex`:338–345) | `inhomBondTheta_overlap_eq_zero_ae_of_integrable`, `inhomBondTheta_overlap_eq_zero_ae_iff` |
| Remark 1 (`main.tex`:349) | `inhomBondTheta_cylinder_eq_zero_of_lt_bondCritProb`, `bondCritProb_le_inhomCritProbCurve_cylinder`, `inhomCritProbCurve_cylinder_eq_bondCritProb` |
| Equations (9)–(11) (`main.tex`:366–376) | `stackCenter`, `stackBox`, `stackRegion` |
| Theorem 2 (`main.tex`:408–415) | `inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball`, `inhomBondTheta_stack_eq_zero_forall_ae_of_integrable_log_ball`, `inhomCritProbCurve_stack_eq_bondCritProb_ae_of_integrable_log_ball` |
| Exponential & polynomial growth corollaries (`main.tex`:422–423) | `inhomBondTheta_stack_eq_zero_ae_of_integrable`, `inhomBondTheta_stack_eq_zero_ae_of_poly_growth` |
| Definition 1 (`main.tex`:442) | `overlapUpCone`, `overlapDownCone` |
| Definition 2 (`main.tex`:451) | `overlapGoodEnv`, `overlapRegion_subset_of_mem_overlapGoodEnv` |
| Lemma 2 (`main.tex`:468) | `summable_tail_of_integrable_mul`, `exists_pos_measure_overlapGoodEnv` |
| Proposition 1 (`main.tex`:497) | `overlapRegion_ne_univ_ae_of_integrable`, `overlapRegion_eq_univ_ae_of_not_integrable`, `overlapRegion_eq_univ_ae_iff` |
| Equations (13)–(18) (`main.tex`:520–613) | `overlapLayerUp`, `overlapLayerDown`, `exists_homogeneous_cone_crossing_le_half`, `quenched_overlapConeDisconnEvent_ge_of_mem_overlapGoodEnv`, `not_overlapTail_from_n0_subset_overlapUpCone` |
| Lemma 3 (`main.tex`:639) | `stackMinCutoff`, `stackGoodEvent`, `envMeasure_real_stackGoodEvent_eq`, `envMeasure_real_stackGoodEvent_pos`, `ae_infinite_stackGoodEvent_both_sides` |
| Equations (19)–(20) (`main.tex`:661–665) | `stackUpperRegion`, `stackLowerRegion` |
| Definition 3 (`main.tex`:670) | `stackUpCone`, `stackDownCone` |
| Proposition 2 (`main.tex`:683) | `bondMeasure_real_stackCone_conn_le`, `inhomBondMeasure_real_stackRegion_disconn_ge`, `exists_stack_disconn_ge_of_summable`, `not_bondMeasure_real_stackCone_conn_le_paper` |
| Proposition 3 (`main.tex`:712) | `stackPhi`, `stackPhiInv`, `exists_stackPhi_of_integrable_log_ball` |
| Explorations, Equations (26)–(28) (`main.tex`:733–810) | `ae_exists_stackDownCone_disconn_of_infinite`, `ae_exists_stackUpCone_disconn_of_infinite`, `not_inhomBondMeasure_fail_le_paper` |
