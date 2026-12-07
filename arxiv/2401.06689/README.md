# Hierarchical Band Gaps in Complex Periodic Systems (`arXiv:2401.06689v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **"Hierarchical band gaps in complex periodic systems"** by **Lucas Dunckley**
and **Bryn Davies** (`arXiv:2401.06689v1`).

## Formalization Notes

The notes below record four statement discrepancies and one resonance-pole domain split
encountered while formalizing the compiled source `hierarchical_ljd.tex` of Lucas Dunckley and
Bryn Davies, *"Hierarchical band gaps in complex periodic systems"* (`arXiv:2401.06689v1`). All
items leave the main theoretical result of the paper (Theorem 3.1) and all qualitative physical
conclusions intact, and each is accompanied by compiling Lean theorems on the paper's canonical
carriers.

---

### 1. Boundary Equality in Lemma 3.1

- **Source location**: `hierarchical_ljd.tex`, Section 3, Lemma 3.1 (lines 221–224),
  `arXiv:2401.06689v1`.
- **Note**: Lemma 3.1 assumes the non-strict threshold bound
  $\min_{1 \le i \le n} |t_i| \ge 2$ ($n \ge 1$) and asserts the strict entrywise inequalities
  $$|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2| > |\mathbf{e}_1^\dagger \Pi_1^n \mathbf{e}_2| + 1
    \quad \text{and} \quad
    |\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2| > |\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_1| + 1,$$
  where $\Pi_1^n = \prod_{i=1}^n \begin{bmatrix} 0 & -1 \\ 1 & t_i \end{bmatrix}$. At the parabolic
  boundary $t_1 = \dots = t_n = 2$ (and similarly at $t_1 = \dots = t_n = -2$), Propositions 3.1 and
  3.2 give
  $$\Pi_1^n = \begin{bmatrix} -(n - 1) & -n \\ n & n + 1 \end{bmatrix}$$
  (up to sign), so for every $n \ge 1$,
  $$|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2| = n + 1
    = |\mathbf{e}_1^\dagger \Pi_1^n \mathbf{e}_2| + 1
    = |\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_1| + 1,$$
  yielding equality rather than strict inequality. In the inductive proof (lines 226–230 and
  249–252), both the $n = 1$ base case at $|t_1| = 2$ and the step $(|t_1| - 1)|\Pi_{2,2}| \ge
  |\Pi_{2,2}|$ hold as non-strict inequalities ($\ge$) unless $|t_i| > 2$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2401_06689/MainResults.lean`):
  - `Papers.arxiv_2401_06689.not_lemma_proof2_1_strict_range_at_two` (for every $n \ge 1$ at $t_i \equiv 2$),
  - `Papers.arxiv_2401_06689.not_lemma_proof2_1_strict_range_at_neg_two` (for every $n \ge 1$ at $t_i \equiv -2$),
  - `Papers.arxiv_2401_06689.not_lemma_proof2_1_strict_at_two` (`Fin n` formulation for $0 < n$),
  - `Papers.arxiv_2401_06689.counterexample_lemma_proof2_1_strict` (concrete $n = 2$ witness).
- **Sharp amended statements** (`Papers/arxiv_2401_06689/MainResults.lean`):
  - Under the original hypothesis $\min_{1 \le i \le n} |t_i| \ge 2$ ($1 \le n$), non-strict
    dominance ($\ge$) holds (`Papers.arxiv_2401_06689.transferRangeProd_basis_le_of_two_le_abs` and
    `Papers.arxiv_2401_06689.symplecticTransferProd_basis_le_of_two_le_abs`), which already suffices to
    establish Theorem 3.1 (`Papers.arxiv_2401_06689.abs_trace_transferRangeProd_gt_two`) without
    altering any hypothesis or conclusion of Theorem 3.1.
  - Strict dominance ($>$) holds whenever $\min_{1 \le i \le n} |t_i| \ge 2$ and at least one factor
    satisfies $|t_{i_0}| > 2$ (`Papers.arxiv_2401_06689.transferRangeProd_basis_lt_of_exists_two_lt_abs`),
    and in particular when $|t_i| > 2$ for all $1 \le i \le n$
    (`Papers.arxiv_2401_06689.transferRangeProd_basis_lt_of_two_lt_abs`).

---

### 2. Parenthesization of $1/m_i$ in Eq. (4.4)

- **Source location**: `hierarchical_ljd.tex`, Section 4.2.1, Eq. (4.4) (line 376) and Eq. (4.5)
  (lines 379–387), `arXiv:2401.06689v1`.
- **Note**: Resolving spring and pendulum restoring forces on mass $m_i$ yields Newton's
  time-harmonic balance $(\omega_i^2 - \omega^2) m_i u_i + 2\kappa u_i = \kappa(u_{i-1} + u_{i+1})$,
  or after dividing by $m_i$,
  $$\left(\omega_i^2 + \frac{2\kappa}{m_i} - \omega^2\right) u_i
    = \frac{1}{m_i}(\kappa u_{i-1} + \kappa u_{i+1}),$$
  which rearranges to the first-order transfer-matrix system (4.5) with trace
  $2 - \omega^2 m_i / \kappa + \omega_0^2 m_i / \kappa$. Display (4.4) (line 376) prints
  $$\left(\omega_i^2 + \frac{1}{m_i}(2\kappa - \omega^2)\right) u_i
    = \frac{1}{m_i}(\kappa u_{i-1} + \kappa u_{i+1}),$$
  placing $-\omega^2$ inside $\frac{1}{m_i}(2\kappa - \omega^2)$. Whenever $m_i \ne 1$, $\omega \ne 0$,
  and $u_i \ne 0$, literal Eq. (4.4) is algebraically inequivalent to Eq. (4.5): for example, at
  $m_i \equiv 2$, $\kappa = 1$, $\omega_0 \equiv 1$, $\omega = 1$, and $u_i \equiv 1$, the transfer
  system (4.5) holds at every site whereas literal Eq. (4.4) evaluates to $(3/2) \cdot 1 = 1$.
- **Compiling Lean counterexample** (`Papers/arxiv_2401_06689/CoupledPendulums.lean`):
  - `Papers.arxiv_2401_06689.counterexample_pendulums_1_literal` (exhibiting strictly positive
    $m_i > 0$, $\kappa > 0$, $\omega_0(i) > 0$, $\omega > 0$, and nonzero $u$ on $\mathbb{Z}$
    satisfying `IsPendulumSolution` while giving a counterexample to literal Eq. (4.4)).
- **Sharp amended statement** (`Papers/arxiv_2401_06689/CoupledPendulums.lean`):
  - `Papers.arxiv_2401_06689.isPendulumSolution_iff_forceBalance` proves that for $m_i \ne 0$ and
    $\kappa \ne 0$, `IsPendulumSolution m ω0 κ ω u` (Eq. (4.5)) is equivalent to
    $(\omega_0(i)^2 + 2\kappa / m_i - \omega^2) u_i = (\kappa u_{i-1} + \kappa u_{i+1}) / m_i$ for
    all $i \in \mathbb{Z}$. All subsequent transfer matrices and band-gap formulas in Section 4.2 use
    Eq. (4.5) and are unaffected.

---

### 3. Zero Fifth Mass $m_5 = 0$ in the Figure 4 Homogeneous-Pendulum Benchmark

- **Source location**: `hierarchical_ljd.tex`, Section 4.2.1, Figure 4 and accompanying text (lines
  396–404), `arXiv:2401.06689v1`.
- **Note**: Line 403 specifies a five-element homogeneous coupled-pendulum unit cell with
  $m = (0.6, 0.4, 0.8, 0.7, 0)$, $\kappa = 0.5$, and $\omega_0^2 = 2$, stating that the combined
  five-element periodic system exhibits both low- and high-frequency hierarchical band gaps. At the
  literal value $m_5 = 0$, the fifth transfer matrix has constant trace
  $2 - \omega^2 \cdot 0 / \kappa + \omega_0^2 \cdot 0 / \kappa = 2$ for all $\omega \in \mathbb{R}$,
  so $|\mathrm{tr}\,T_5(\omega)| = 2 \not> 2$, which does not satisfy the strict single-site
  hyperbolicity condition of Definition 2.1 on any nonempty interval.
- **Compiling Lean counterexamples** (`Papers/arxiv_2401_06689/CoupledPendulums.lean`):
  - `Papers.arxiv_2401_06689.fig4_not_isHierarchicalBandGapOn` and
    `Papers.arxiv_2401_06689.fig4_not_isHierarchicalBandGap` (via `fig4_site_four_trace_eq_two` and
    `fig4_site_four_param_eq_neg_two`).
- **Sharp amended statements** (`Papers/arxiv_2401_06689/CoupledPendulums.lean`):
  - Even at literal $m_5 = 0$, sites $1, \dots, 4$ ($m_1 = 3/5, m_2 = 2/5, m_3 = 4/5, m_4 = 7/10$)
    satisfy $|t_i(\omega)| > 2$ while site $5$ satisfies $|t_5(\omega)| = 2 \ge 2$ throughout both
    $(0, \sqrt{2})$ and $(\sqrt{7}, \infty)$ (where $\max_{1 \le i \le 4}(4\kappa / m_i + \omega_0^2)
    = 7$ is attained at $m_2 = 2/5$). Consequently, by the sharp form of Theorem 3.1
    (`abs_trace_symplecticTransferNegProd_gt_two_of_exists`), the five-site combined transfer product
    still satisfies $|\mathrm{tr}(\prod_{i=1}^5 T_i(\omega))| > 2$ on $(0, \sqrt{2})$ and
    $(\sqrt{7}, \infty)$ (`Papers.arxiv_2401_06689.fig4_combined_abs_trace_gt_two_low`,
    `Papers.arxiv_2401_06689.fig4_combined_abs_trace_gt_two_high`), and the $5$-periodic lattice on
    $\mathbb{Z}$ admits zero Floquet–Bloch modes and zero nonzero bounded real or complex solutions
    on $(0, \sqrt{2}) \cup (\sqrt{7}, \infty)$ (`Papers.arxiv_2401_06689.fig4_periodic_stop_bands`).
  - Replacing $m_5 = 0$ by any strictly positive fifth mass $m_5 > 0$ (`fig4PosMasses m₅`) yields
    full `IsHierarchicalBandGap` on $(0, \sqrt{2})$
    (`Papers.arxiv_2401_06689.fig4Pos_low_isHierarchicalBandGap`) and `IsHierarchicalBandGapOn` on
    $(\sqrt{\max(7, 4\kappa / m_5 + 2)}, \infty)$
    (`Papers.arxiv_2401_06689.fig4Pos_high_isHierarchicalBandGapOn`).

---

### 4. Intermediate-Frequency Threshold $\Omega_2$ for Modulated Pendulums (Eq. (4.9))

- **Source location**: `hierarchical_ljd.tex`, Section 4.2.2, Figure 5 caption and Eq. (4.9) (lines
  429–443), `arXiv:2401.06689v1`.
- **Note**: For a periodic chain of $n$ coupled mass-pendulum elements with spring stiffness
  $\kappa > 0$, masses $m_i > 0$, and pendulum eigenfrequencies $\omega_i^2 > 0$, each individual
  constituent element supports a single-site band gap precisely when $\omega^2 < \omega_i^2$ or
  $\omega^2 > 4\kappa / m_i + \omega_i^2$ (Eq. (4.8)), so its pass band is
  $[\omega_i^2, 4\kappa / m_i + \omega_i^2]$. Eq. (4.9) states that hierarchical band gaps occur on
  $0 < \omega^2 < \Omega_1$, $\Omega_2 < \omega^2 < \Omega_3$, and $\Omega_4 < \omega^2$, where
  $$\Omega_1 = \min_{1 \le i \le n} \omega_i^2, \qquad
    \Omega_2 = \min_{1 \le i \le n} \left(\frac{4\kappa}{m_i} + \omega_i^2\right), \qquad
    \Omega_3 = \max_{1 \le i \le n} \omega_i^2, \qquad
    \Omega_4 = \max_{1 \le i \le n} \left(\frac{4\kappa}{m_i} + \omega_i^2\right).$$
  While $0 < \omega^2 < \Omega_1$ and $\Omega_4 < \omega^2$ always lie in every constituent band
  gap, defining $\Omega_2$ via the global minimum over $\{1, \dots, n\}$ rather than the maximum
  upper pass-band edge across the low-eigenfrequency subpopulation can overlap a constituent pass
  band. On the five-element benchmark of Section 4.2.2 ($\kappa = 0.5$,
  $m = (1.2, 2, 1, 2.2, 1.2)$, $\omega_i^2 = (2, 0.5, 2, 0.5, 2)$ from $g = 10$ and
  $l = (5, 20, 5, 20, 5)$), one has $\Omega_2 = 31/22 \approx 1.409$ (from $i = 4$) and
  $\Omega_3 = 2$, whereas site $i = 2$ ($m_2 = 2, \omega_2^2 = 0.5$) has pass band $[0.5, 1.5]$. At
  $\omega = 6/5$ ($\omega^2 = 36/25 = 1.44 \in (31/22, 2)$), the single-site transfer trace at
  $i = 2$ has magnitude $|2 - 144/25 + 2| = 44/25 = 1.76 \le 2$, violating the single-site
  hyperbolicity condition of Definition 2.1.
- **Compiling Lean counterexample** (`Papers/arxiv_2401_06689/CoupledPendulums.lean`):
  - `Papers.arxiv_2401_06689.fig5_mid_omega_mem_Omegai_interval_not_bandGap` (verifies all physical
    positivity relations on the Figure 5 system, $\Omega_2 = 31/22 < (6/5)^2 < 2 = \Omega_3$,
    $|\mathrm{tr}\,S_2(6/5)| = 44/25 \le 2$, and refutes `IsHierarchicalBandGap` on
    $(\sqrt{\Omega_2}, \sqrt{\Omega_3})$).
- **Sharp amended statements** (`Papers/arxiv_2401_06689/CoupledPendulums.lean`):
  - The low- and high-frequency intervals $0 < \omega^2 < \Omega_1$ and $\Omega_4 < \omega^2$ of
    Eq. (4.9) are proved unconditionally in
    `Papers.arxiv_2401_06689.pendulum_modulated_low_isHierarchicalBandGap` and
    `Papers.arxiv_2401_06689.pendulum_modulated_high_isHierarchicalBandGapOn`.
  - Given any bipartition $\{1, \dots, n\} = I_{\mathrm{low}} \cup I_{\mathrm{high}}$ into nonempty
    low- and high-eigenfrequency site sets with
    $$\Omega_2^{\mathrm{sharp}} := \max_{i \in I_{\mathrm{low}}} \left(\frac{4\kappa}{m_i} + \omega_i^2\right)
      < \min_{i \in I_{\mathrm{high}}} \omega_i^2 =: \Omega_3^{\mathrm{sharp}},$$
    the interval $(\sqrt{\Omega_2^{\mathrm{sharp}}}, \sqrt{\Omega_3^{\mathrm{sharp}}})$ is a
    hierarchical band gap (`Papers.arxiv_2401_06689.pendulum_bipartition_mid_isHierarchicalBandGap`).
    For the Figure 5 system, this yields the exact intermediate hierarchical band gap
    $3/2 < \omega^2 < 2$ (`Papers.arxiv_2401_06689.fig5_repaired_mid_isHierarchicalBandGap`), matching
    the hatched intermediate region of Figures 5 and 9.

---

### 5. Resonance-Pole Split of Figure 8's Intermediate Band Gap

- **Source location**: `hierarchical_ljd.tex`, Section 4.3, Figure 8 and accompanying text (lines
  482–489), `arXiv:2401.06689v1`.
- **Note**: The five-resonator benchmark of Figure 8 uses host mass $M = 2$, resonator mass
  $m = 1/2$, spring stiffness $\kappa = 1$, and squared resonant frequencies
  $\omega_1^2 = 6$, $\omega_2^2 = 4$, $\omega_3^2 = 8$, $\omega_4^2 = 6$, $\omega_5^2 = 10$, with
  intermediate band-gap thresholds $\Omega_1 = (29 - \sqrt{521})/4 \in (1, 2)$ and $\Omega_2 = 5$.
  Because the second resonator has its local resonance pole at $\omega_2^2 = 4 \in (\Omega_1,
  \Omega_2)$, the effective mass $M_2^{\mathrm{eff}}(\omega) = M + m\omega_2^2 / (\omega_2^2 -
  \omega^2)$ (Eq. (4.11)) is singular at $\omega = 2$. In the formalization, the intermediate
  hierarchical band gap $(\sqrt{\Omega_1}, \sqrt{\Omega_2})$ is therefore split around the
  $\omega = 2$ resonance pole into the two resonance-free open intervals $(\sqrt{\Omega_1}, 2)$ and
  $(2, \sqrt{\Omega_2})$.
- **Formalized theorems** (`Papers/arxiv_2401_06689/ResonantPhononic.lean`):
  - `Papers.arxiv_2401_06689.fig8_mid_lower_isHierarchicalBandGap` establishes the pole-free
    hierarchical band gap on $(\sqrt{\Omega_1}, 2)$,
  - `Papers.arxiv_2401_06689.fig8_mid_upper_isHierarchicalBandGap` establishes the pole-free
    hierarchical band gap on $(2, \sqrt{\Omega_2})$,
  - `Papers.arxiv_2401_06689.fig8_high_isHierarchicalBandGapOn` establishes the high-frequency
    hierarchical band gap on $(\sqrt{\Omega_3}, \infty)$, and
  - `Papers.arxiv_2401_06689.fig8_periodic_stop_bands` establishes periodic stop-band exclusion of
    Floquet–Bloch modes and nonzero bounded solutions on
    $(\sqrt{\Omega_1}, 2) \cup (2, \sqrt{\Omega_2}) \cup (\sqrt{\Omega_3}, \infty)$.

## Source & Attribution

- **Title**: Hierarchical band gaps in complex periodic systems
- **Authors**: Lucas Dunckley and Bryn Davies (Department of Mathematics, Imperial College London)
- **Source**: https://arxiv.org/abs/2401.06689 (formalized version: `arXiv:2401.06689v1`, submitted 2024-01-12, `math.CA`)
- **Copyright**: Copyright © 2024 Lucas Dunckley and Bryn Davies, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2401_06689.lean` and
  `Papers/arxiv_2401_06689/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:2401.06689v1`, translating the mathematical
  definitions, statements, examples, and proofs into machine-checked Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, lemmas, theorems, and concrete physical and quasicrystalline models
in the compiled preprint are formalized under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`). No external megatheorems or conditional open-conjecture
hypotheses are used.

Four minor boundary, parenthesization, and index-aggregation statement discrepancies in
`arXiv:2401.06689v1` (boundary equality at $t_i = \pm 2$ in Lemma 3.1, parenthesization of $1/m_i$
in Eq. (4.4), the $m_5 = 0$ boundary parameter in Figure 4, and the intermediate-frequency threshold
$\Omega_2$ in Section 4.2.2), together with the $\omega = 2$ resonance-pole split of Figure 8's
intermediate band gap, are documented in `## Formalization Notes`; Theorem 3.1 and all qualitative
physical conclusions hold unchanged.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Sections 1–2 | `Papers/arxiv_2401_06689/ProblemSetting.lean` | Hyperbolic locus $\mathcal{M} \subset \mathrm{SL}_2(\mathbb{R})$, similarity trace formula and uncountable multiplicative non-closure of $\mathcal{M}$, symplectic transfer subset $\mathcal{T} \subset \mathcal{M}$, nearest-neighbor difference equation (Eq. (2.1)) and transfer recurrence (Eqs. (2.2)–(2.3)), unit-cell propagation (Eq. (2.4)), Floquet–Bloch dispersion relation (Eqs. (2.5)–(2.6)) over $[-\pi/n, \pi/n)$, exponential stop-band exclusion of nonzero bounded solutions on $\mathbb{Z}$, and Definition 2.1 (`IsHierarchicalBandGap`, `IsHierarchicalBandGapOn`). |
| Section 3 | `Papers/arxiv_2401_06689/MainResults.lean` | Closed-form parabolic power formulas at $t = \pm 2$ (Propositions 3.1 and 3.2), entrywise dominance inequalities and boundary sharpness for Lemma 3.1, Theorem 3.1 ($|\mathrm{tr}(\prod_{i=1}^n T(t_i))| > 2$ whenever $|t_i| > 2$), multiplicative closure of $\mathcal{T}$ into $\mathcal{M}$, reduction of `IsHierarchicalBandGap` to constituent single-site gaps, finite open-interval intersections, reindexing invariance, and non-necessity witness. |
| Section 4.1 | `Papers/arxiv_2401_06689/MassSpring.lean` | Modulated mass-spring chains (Eqs. (4.1)–(4.2)), quantitative high-frequency cutoff $4\kappa / \min_i m_i$, periodic stop-band exclusion of Bloch and bounded modes, arrangement/repetition invariance, and the Figure 2 five-mass benchmark. |
| Section 4.2 | `Papers/arxiv_2401_06689/CoupledPendulums.lean` | Homogeneous coupled pendulums (Eqs. (4.4)–(4.6)), force-balance equivalence and Eq. (4.4) counterexample, the Figure 4 five-pendulum benchmark ($m_5 = 0$ boundary analysis, $5$-site stop bands on $(0, \sqrt{2}) \cup (\sqrt{7}, \infty)$, and $m_5 > 0$ repair), and modulated coupled pendulums (Eqs. (4.7)–(4.9)) including low/high-frequency gaps, the Figure 5 counterexample at $\omega = 6/5$, and the sharp bipartition mid-frequency band-gap theorem ($3/2 < \omega^2 < 2$). |
| Section 4.3 | `Papers/arxiv_2401_06689/ResonantPhononic.lean` | Locally resonant phononic crystals with singular effective mass $M + m\omega_i^2/(\omega_i^2 - \omega^2)$ (Eqs. (4.10)–(4.11)), exact pass/stop band-edge ordering, low-frequency pass-band persistence, intermediate and high-frequency hierarchical band gaps, and the Figure 8 five-resonator benchmark (split around the $\omega = 2$ resonance pole). |
| Section 4.4 & Section 5 | `Papers/arxiv_2401_06689/FibonacciTilings.lean` | Fibonacci substitution tilings ($\mathrm{A} \mapsto \mathrm{AB}, \mathrm{B} \mapsto \mathrm{A}$, Eq. (4.12), via `PaperLib.Combinatorics.Words.FibonacciWord`), explicit verification of $F_1, \dots, F_6$ (Eq. (4.13), `F_{k+2} = F_{k+1} F_k`), and persistence of low-, mid-, and high-frequency hierarchical band gaps across all Fibonacci approximants of the Figure 9 coupled-pendulum system. |
| Umbrella | `Papers/arxiv_2401_06689.lean` | Top-level module re-exporting all six submodules above. |

Reusable $\mathrm{SL}_2(R)$ symplectic transfer-matrix and discrete Jacobi Floquet–Bloch
infrastructure is developed in `PaperLib/Analysis/Spectral/JacobiOperator/`
(`SymplecticTransfer.lean` and `FloquetBloch.lean`).

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Analysis.Spectral.JacobiOperator.SymplecticTransfer \
  PaperLib.Analysis.Spectral.JacobiOperator.FloquetBloch Papers.arxiv_2401_06689
lake exe runLinter --no-build PaperLib.Analysis.Spectral.JacobiOperator.SymplecticTransfer \
  PaperLib.Analysis.Spectral.JacobiOperator.FloquetBloch Papers.arxiv_2401_06689
lake exe axioms --module Papers.arxiv_2401_06689
```
