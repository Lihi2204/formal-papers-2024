# A Two-Point Generalisation of the Agmon Estimate for Schrödinger Operators on Connected Graphs

Lean 4 formalization of `arXiv:2405.07118v1` (submitted 2024-05-11) by Yi C. Huang. All definitions, remarks, and valid cases of the paper are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, custom axioms, or megatheorems. When both endpoints lie in the classically forbidden region $\mathcal{F}_V$, the unadjusted two-point Agmon inequality admits a counterexample on a 4-vertex path graph (proved in `Papers/arxiv_2405_07118/Errata.lean` and detailed in `## Formalization Notes`), alongside sharp global repaired two-point bounds proved for all vertex pairs in `Papers/arxiv_2405_07118/AgmonEstimate.lean`.

## Formalization Notes

The notes below record a statement discrepancy identified while formalizing Yi C. Huang,
*A two-point generalisation of the Agmon estimate for Schrödinger operators on connected graphs*,
`arXiv:2405.07118v1` (`Hua-AgmonTwoPoint.ltx`). The counterexample
below is proved on canonical finite connected `SimpleGraph` carriers in
`Papers/arxiv_2405_07118/Errata.lean`, and the corresponding sharp amended statements are proved in
`Papers/arxiv_2405_07118/AgmonEstimate.lean`.

---

### 1. Two-Point Agmon Estimate When Both Vertices Lie in the Forbidden Region (`arXiv:2405.07118v1`, Section 1, Theorem 1.1, and Section 2, Stopping Condition)

- **Source location**:
  - Section 1, Theorem 1.1 (lines 380–385): *"For $\phi$ a solution of the stationary Schrödinger equation $L\phi + W\phi = E\phi$, and for any $u, v\in V$, we have
    $$\min\{|\phi(u)|, |\phi(v)|\}\leq \frac{\|\phi\|_{\ell^\infty(V)}}{e^{\rho (u,v)}}.$$"*
  - Section 2, Proof of Theorem 1.1 (greedy stopping condition, lines 425–430): *"But this argument can be
    applied iteratively as long as the new vertex still lies in the forbidden region $\mathcal{F}_V$.
    Altogether this results in a path such that
    $$u=v_1\sim\cdots \sim v_m \sim v_{m+1}, \quad \frac{(W(v_{m+1})-E)_+}{\mathrm{deg}(v_{m+1})}\geq \frac{(W(v)-E)_+}{\mathrm{deg}(v)}.$$
    Note in particular that $v\in \mathcal{A}_V\Rightarrow v_{m+1}\in \mathcal{A}_V$ and $v\in \mathcal{F}_V\Rightarrow v_{m+1}\in \mathcal{F}_V$."*

- **Note**:
  When at least one of $u, v$ lies in the classically allowed region $\mathcal{A}_V = \{x \in V:
  W(x) \le E\}$ (in particular in the two-region case $u \in \mathcal{F}_V, v \in \mathcal{A}_V$
  reducing to Steinerberger's estimate), $(W(v) - E)_+ = 0$, so the greedy ascent walk $u = v_1
  \sim \cdots \sim v_m \sim v_{m+1}$ maximizing $|\phi|$ among neighbors terminates upon first
  entering $\mathcal{A}_V$ and satisfies both the Section 2 stopping condition and the Theorem 1.1
  two-point estimate.

  However, when **both** $u \in \mathcal{F}_V$ and $v \in \mathcal{F}_V$, a greedy ascent walk from
  $u$ (or from $v$) can enter $\mathcal{A}_V$ before visiting any vertex whose excess
  potential-to-degree ratio $(W(w) - E)_+ / \mathrm{deg}(w)$ is at least $(W(v) - E)_+ /
  \mathrm{deg}(v)$ (respectively $(W(u) - E)_+ / \mathrm{deg}(u)$). In that situation, the
  implication $v \in \mathcal{F}_V \Rightarrow v_{m+1} \in \mathcal{F}_V$ in Section 2 does not
  hold, and any walk satisfying the Section 2 stopping condition must traverse $\mathcal{A}_V$ to
  reach the high-barrier region, incurring the product of both barrier factors
  $(1 + (W(u)-E)_+/\mathrm{deg}(u))(1 + (W(v)-E)_+/\mathrm{deg}(v))$ in $e^{\rho(u, v)}$ while
  $|\phi(u)|$ and $|\phi(v)|$ each decay only by their single-vertex distance to $\mathcal{A}_V$.

  Specifically, let $G = P_4$ be the connected 4-vertex path $0 \sim 1 \sim 2 \sim 3$ with
  eigenvalue $E = 0$, potential
  $$W(0) = -\frac{3}{4}, \qquad W(1) = \frac{12}{5}, \qquad W(2) = \frac{21}{2}, \qquad
    W(3) = -\frac{9}{10},$$
  and eigenfunction
  $$\phi(0) = 1, \qquad \phi(1) = \frac{1}{4}, \qquad \phi(2) = \frac{1}{10}, \qquad \phi(3) = 1.$$
  Then $(L\phi + W\phi)(x) = 0$ at every vertex $x \in \{0, 1, 2, 3\}$, $\mathcal{A}_V = \{0, 3\}$,
  $\mathcal{F}_V = \{1, 2\}$, $\|\phi\|_{\ell^\infty(V)} = 1$, and for $u = 1, v = 2 \in \mathcal{F}_V$:
  $$\frac{(W(1) - E)_+}{\mathrm{deg}(1)} = \frac{6}{5}, \qquad
    \frac{(W(2) - E)_+}{\mathrm{deg}(2)} = \frac{21}{4}, \qquad
    \rho(1, 2) = \log\left(1 + \frac{6}{5}\right) + \log\left(1 + \frac{21}{4}\right) = \log\left(\frac{55}{4}\right).$$
  Consequently,
  $$\min\{|\phi(1)|, |\phi(2)|\} = \frac{1}{10} > \frac{4}{55} = \frac{\|\phi\|_{\ell^\infty(V)}}{e^{\rho(1, 2)}}.$$

- **Lean counterexamples** (`Papers/arxiv_2405_07118/Errata.lean`):
  - `Papers.arxiv_2405_07118.isSchrodingerSolution_pathGraph4`
  - `Papers.arxiv_2405_07118.agmonDist_pathGraph4_one_two`
  - `Papers.arxiv_2405_07118.not_twopointAgmon_pathGraph4`
  - `Papers.arxiv_2405_07118.exists_counterexample_twopointAgmon`
  - `Papers.arxiv_2405_07118.not_exists_greedy_stop_pathGraph4`

- **Sharp amended statements** (`Papers/arxiv_2405_07118/AgmonEstimate.lean` & `Errata.lean`):
  1. **Exact domain restriction $(V \times V) \setminus (\mathcal{F}_V \times \mathcal{F}_V)$**:
     Whenever at least one of $u, v$ lies in $\mathcal{A}_V$, the paper's unmodified bound holds:
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_agmonDist_of_mem_allowedRegion`,
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_agmonDist_of_not_mem_forbidden_prod`, and
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_agmonDist_allowed_eq`.
  2. **Global two-point repair via `correctedAgmonDist` ($\tilde{\rho}$)**:
     Permitting walks in $\mathcal{F}_V \times \mathcal{F}_V$ to terminate either upon entering
     $\mathcal{A}_V$ (with terminal weight $0$) or upon reaching $(W(w) - E)_+ / \mathrm{deg}(w) \ge
     (W(v) - E)_+ / \mathrm{deg}(v)$ (with terminal weight $\log(1 + (W(v) - E)_+ / \mathrm{deg}(v))$)
     agrees identically with $\rho$ off $\mathcal{F}_V \times \mathcal{F}_V$ and satisfies
     $$\min\{|\phi(u)|, |\phi(v)|\} \le \frac{\|\phi\|_{\ell^\infty(V)}}{e^{\tilde{\rho}(u, v)}}
       = \frac{\|\phi\|_{\ell^\infty(\mathcal{A}_V)}}{e^{\tilde{\rho}(u, v)}}$$
     for all $u, v \in V$:
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_correctedAgmonDist`,
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_correctedAgmonDist_allowed_eq`, and
     `Papers.arxiv_2405_07118.repaired_twopointAgmon_pathGraph4`.
  3. **Global two-well repair using unmodified $\rho$**:
     For all $u, v \in V$ when $\mathcal{A}_V \neq \emptyset$,
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_max_agmonDist_allowedRegion` proves
     $\min\{|\phi(u)|, |\phi(v)|\} \le \|\phi\|_{\ell^\infty(V)} /
     e^{\max\{\rho(u, \mathcal{A}_V), \rho(v, \mathcal{A}_V)\}}$.

## Source & Attribution

- **Title**: *A two-point generalisation of the Agmon estimate for Schrödinger operators on connected graphs*
- **Author(s)**: Yi C. Huang
- **Copyright**: Copyright © 2024 Yi C. Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07118 (`arXiv:2405.07118v1`); arXiv math.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For a finite simple graph $G = (V, E)$, potential $W : V \to \mathbb{R}$, and real energy $E \in \mathbb{R}$, let $L$ be the combinatorial graph Laplacian $(L\phi)(v) = \mathrm{deg}(v)\phi(v) - \sum_{w \sim v} \phi(w)$, and consider solutions $\phi : V \to \mathbb{R}$ to the discrete Schrödinger equation $L\phi + W\phi = E\phi$. Partition $V$ into the classically allowed region $\mathcal{A}_V = \{v \in V : W(v) \le E\}$ and the classically forbidden region $\mathcal{F}_V = V \setminus \mathcal{A}_V$.

1. **Maximum principle and Steinerberger reduction (Remark 1)**: Any solution $\phi$ to $L\phi + W\phi = E\phi$ attains its global $\ell^\infty$ norm on the allowed region: $\|\phi\|_{\ell^\infty(V)} = \|\phi\|_{\ell^\infty(\mathcal{A}_V)}$. Consequently, whenever $u \in \mathcal{F}_V$ and $v \in \mathcal{A}_V$, the two-point estimate reduces to Steinerberger's Agmon bound $|\phi(u)| \le \|\phi\|_{\ell^\infty(\mathcal{A}_V)} / e^{\rho(u, v)}$.
2. **Disconnectedness of the allowed region (Remark 2)**: Two points in $\mathcal{A}_V$ need not be joined by a walk whose vertices all lie in $\mathcal{A}_V$, explaining why $\rho|_{\mathcal{A}_V \times \mathcal{A}_V} \equiv 0$ is imposed explicitly. This is witnessed on a 3-vertex path graph $0 \sim 1 \sim 2$ where $0, 2 \in \mathcal{A}_V$ attain $\|\phi\|_{\ell^\infty(V)}$ while $1 \in \mathcal{F}_V$.
3. **Two-point Agmon estimate and $\mathcal{F}_V \times \mathcal{F}_V$ repair (Theorem 1.1 & Section 2)**:
   - On $(V \times V) \setminus (\mathcal{F}_V \times \mathcal{F}_V)$ (whenever at least one of $u, v$ lies in $\mathcal{A}_V$), greedy neighbor ascent from any nonvanishing vertex in $\mathcal{F}_V$ produces a strictly ascending walk terminating in $\mathcal{A}_V$ and establishes $\min\{|\phi(u)|, |\phi(v)|\} \le \|\phi\|_{\ell^\infty(V)} / e^{\rho(u, v)}$.
   - When both $u, v \in \mathcal{F}_V$, a greedy ascent walk from $u$ can enter $\mathcal{A}_V$ before reaching a vertex whose ratio $(W(w) - E)_+ / \mathrm{deg}(w)$ dominates $(W(v) - E)_+ / \mathrm{deg}(v)$. On the 4-vertex path $P_4$ with $E = 0$, $W = (-3/4, 12/5, 21/2, -9/10)$, and $\phi = (1, 1/4, 1/10, 1)$, both $1, 2 \in \mathcal{F}_V$ and $\min\{|\phi(1)|, |\phi(2)|\} = 1/10 > 4/55 = \|\phi\|_{\ell^\infty(V)} / e^{\rho(1, 2)}$.
   - Allowing walks in $\mathcal{F}_V \times \mathcal{F}_V$ to stop upon entering $\mathcal{A}_V$ with zero terminal weight defines `correctedAgmonDist` ($\tilde{\rho}$) and yields $\min\{|\phi(u)|, |\phi(v)|\} \le \|\phi\|_{\ell^\infty(V)} / e^{\tilde{\rho}(u, v)}$ for all $u, v \in V$, alongside the two-well bound using $\max\{\rho(u, \mathcal{A}_V), \rho(v, \mathcal{A}_V)\}$.

## Module Mapping

| Source section (`arXiv:2405.07118v1`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 1 (Schrödinger equation & two-point Agmon distance) | `Papers/arxiv_2405_07118/Defs.lean` | `discreteLaplacian`, `IsSchrodingerSolution`, `allowedRegion`, `forbiddenRegion`, `agmonDirectedDist₁`, `agmonDirectedDist₂`, `agmonDist`, `correctedAgmonDist`, `linfNormOn`, `linfNorm` |
| Section 1 (Theorem 1.1, Remarks 1–2) & Section 2 (forbidden-region identities, greedy ascent, and stopping condition) | `Papers/arxiv_2405_07118/AgmonEstimate.lean` | `linfNorm_eq_linfNormOn_allowedRegion`, `schrodingerSolution_forbidden_eq`, `abs_le_inv_mul_max_neighbor_of_forbidden`, `exists_walk_to_allowedRegion_of_forbidden`, `abs_le_div_exp_agmonDist_allowed_eq`, `min_abs_le_div_exp_agmonDist_of_not_mem_forbidden_prod`, `min_abs_le_div_exp_correctedAgmonDist`, `min_abs_le_div_exp_max_agmonDist_allowedRegion`, `remark2_disconnected_allowedRegion_witness` |
| Section 1 (Theorem 1.1) & Section 2 (stopping condition) | `Papers/arxiv_2405_07118/Errata.lean` | `pathGraph4`, `isSchrodingerSolution_pathGraph4`, `agmonDist_pathGraph4_one_two`, `not_twopointAgmon_pathGraph4`, `exists_counterexample_twopointAgmon`, `not_exists_greedy_stop_pathGraph4`, `repaired_twopointAgmon_pathGraph4` |
| Paper umbrella | `Papers/arxiv_2405_07118.lean` | Re-exports `Defs`, `AgmonEstimate`, and `Errata` |
