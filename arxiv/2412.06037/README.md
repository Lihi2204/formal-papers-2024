# Formalization of `arXiv:2412.06037`: The Emergence of Chaos in Population Game Dynamics Induced by Comparisons

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jakub Bielawski, Łukasz Cholewa, and Fryderyk Falniowski, *The emergence of chaos in population game dynamics induced by comparisons* (`arXiv:2412.06037v2`, staged TeX source `revchaos-rev2.tex`, dated 2025-04-21).

## Formalization Notes

Source reference: Jakub Bielawski, Łukasz Cholewa, and Fryderyk Falniowski, *The emergence of chaos in population game dynamics induced by comparisons*, `arXiv:2412.06037` (staged compiled TeX source `revchaos-rev2.tex`, dated 2025-04-21).

All counterexamples and amended statements below are formalized and machine-checked in Lean 4 inside [Errata.lean](Papers/arxiv_2412_06037/Errata.lean), [PerturbedPPI.lean](Papers/arxiv_2412_06037/PerturbedPPI.lean), [ImitativeChaos.lean](Papers/arxiv_2412_06037/ImitativeChaos.lean), and [TruncatedPPI.lean](Papers/arxiv_2412_06037/TruncatedPPI.lean).

---

### 1. Critical step-size formula in the proof of Proposition 4 (`revchaos-rev2.tex:2990–2992`)

- **Compiled location**: Proof of Proposition 4, `revchaos-rev2.tex:2990–2992`.
- **Note**: Solving $F(z_l^\delta) = z_l^\delta(1 + \delta(1 - z_l^\delta)h(z_l^\delta)) = 1$ for $\delta$ requires $\delta z_l^\delta h(z_l^\delta) = 1$, i.e., $\delta = \frac{1}{z_l^\delta h(z_l^\delta)}$. The compiled proof instead writes $\delta^* := \frac{1}{z_l^\delta(1 - h(z_l^\delta))}$ and treats the maximizer $z_l^\delta$ as fixed in $\delta$.
- **Counterexamples**: Using the genuine symmetric anti-coordination matrices (`antiCoordEqProb M = 1/2`) and standard PPI rates `ppiRate M` (which satisfy every hypothesis of Proposition 4):
  - `GameTheory.erratum_prop4_formula_symMatrixTwo` ($a = d = 0$, $b = c = 2$): the unique maximizer of $F_4$ on $[0, 1/2]$ is $z_l = 1/4$ with $F_4(1/4) = 1$, where $h(1/4) = 1$ makes the factor $1 - h(1/4) = 0$ vanish whereas $1/(z_l h(z_l)) = 4$.
  - `GameTheory.erratum_prop4_formula_symMatrixFour` ($a = d = 0$, $b = c = 4$): at the unique maximizer $z_l = 1/4$ of $F_2$ on $[0, 1/2]$ ($F_2(1/4) = 1$), the proof formula evaluates to $\frac{1}{(1/4)(1 - 2)} = -4 < 0$, whereas $1/(z_l h(z_l)) = 2$.
  - `GameTheory.erratum_prop4_formula_symMatrixHalf` ($a = d = 0$, $b = c = 1/2$): for every $z \in [0, 1/2]$, setting $\delta = \frac{1}{z(1 - h(z))}$ yields $F_\delta(z) < 1$ (so $F_\delta(z) \neq 1$).
- **Amended formalization**: `GameTheory.imitUpdateMap_chaos_at_half` ([PerturbedPPI.lean](Papers/arxiv_2412_06037/PerturbedPPI.lean)) establishes Proposition 4 rigorously via the intermediate value theorem applied to $\delta \mapsto \sup_{x \in [0, 1/2]} F_\delta(x)$, proving existence of $0 < \delta_0 < \delta^*$ such that every $\delta \in (\delta_0, \delta^*]$ gives a continuous surjection of $[0, 1]$ onto itself that is Li–Yorke chaotic with all minimal periods $n \ge 1$ and entropy at least $(\log 2)/3$.

---

### 2. Swapped extrema polarity in Proposition 10 (`revchaos-rev2.tex:2846`)

- **Compiled location**: Appendix B, statement of Proposition 10 (`revchaos-rev2.tex:2846`), compared with its proof (`revchaos-rev2.tex:2922`) and Figure 4(d) (`revchaos-rev2.tex:1470–1482`).
- **Note**: Line 2846 states that the conjugate map $\widetilde{F}$ has a local minimum at $\widetilde{c}_l := 1 - c_r$ and a local maximum at $\widetilde{c}_r := 1 - c_l$. Because $\widetilde{F}(x) = 1 - F(1 - x)$ reverses vertical order and $F$ has a local maximum at $c_l$ and a local minimum at $c_r$, $\widetilde{F}$ instead has a **local maximum** at $\widetilde{c}_l$ and a **local minimum** at $\widetilde{c}_r$ (as correctly stated in the proof at line 2922 and plotted in Figure 4(d)).
- **Counterexample**: `GameTheory.erratum_prop_chaos_imit_gt_half_extrema` instantiates the genuine Figure 4(d) game `gtHalfFig4Matrix` ($a = d = 0$, $b = 3$, $c = 2$, $\widetilde{p} = 3/5$) and proves $\neg\,\mathrm{IsLocalMin}\;\widetilde{F}\;(13/25)$ and $\neg\,\mathrm{IsLocalMax}\;\widetilde{F}\;(4/5)$, while $\mathrm{IsLocalMax}\;\widetilde{F}\;(13/25)$ and $\mathrm{IsLocalMin}\;\widetilde{F}\;(4/5)$ hold.
- **Amended formalization**: `GameTheory.prop_imitative_chaos_gt_half` ([ImitativeChaos.lean](Papers/arxiv_2412_06037/ImitativeChaos.lean)) establishes local maximum at $\widetilde{c}_l$ and local minimum at $\widetilde{c}_r$, together with monotonicity on the three laps, repelling fixed point $\widetilde{p}$, all minimal periods, and Li–Yorke chaos.

---

### 3. Right-branch interval domain in Proposition 8 (`revchaos-rev2.tex:2174`)

- **Compiled location**: Section 6, Step 3, Proposition 8 (update map definition for $\widetilde{F}^*$, `revchaos-rev2.tex:2174`).
- **Note**: The piecewise formula for $\widetilde{F}^*(x)$ defines the first branch on $[0, \widetilde{\gamma}]$ and writes the second branch on $(\gamma, 1]$ rather than $(\widetilde{\gamma}, 1]$. Whenever $\widetilde{p} \in (1/2, 1)$ is distinct from the point where $\gamma = \widetilde{\gamma}$, the sets $[0, \widetilde{\gamma}]$ and $(\gamma, 1]$ either overlap with conflicting formulas or leave an interval $(\widetilde{\gamma}, \gamma]$ uncovered.
- **Counterexamples**:
  - `GameTheory.erratum_trunc_step3_overlap`: on `truncStep3OverlapMatrix` ($a = d = 0$, $b = 3$, $c = 1$, $\widetilde{p} = 3/4$), $\gamma = 9/32 < 23/32 = \widetilde{\gamma}$, so $1/2 \in [0, \widetilde{\gamma}] \cap (\gamma, 1]$ belongs to both branches and the two branch expressions differ strictly for every $\eta, \xi, \delta > 0$.
  - `GameTheory.erratum_trunc_step3_gap`: on `truncStep3GapMatrix` ($a = d = 0$, $b = 11$, $c = 9$, $\widetilde{p} = 11/20$), $\widetilde{\gamma} = 359/800 < 441/800 = \gamma$, so $1/2 \in [0, 1] \setminus ([0, \widetilde{\gamma}] \cup (\gamma, 1])$.
- **Amended formalization**: `GameTheory.truncatedPpiDualMap` and `GameTheory.prop_truncatedPPI_chaos_gt_half` ([TruncatedPPI.lean](Papers/arxiv_2412_06037/TruncatedPPI.lean)) use the intended complementary domain $(\widetilde{\gamma}, 1]$ and prove exact agreement with `imitUpdateMap (truncatedPpiRate M ξ η γ_tilde) δ` across all of $\mathbb{R}$.

---

### 4. Boundary truncation parameter $\gamma \in \{0, 1\}$ at $p = 1/2$ (`revchaos-rev2.tex:2100`)

- **Compiled location**: Section 6, skeleton proof of Theorem 3, `revchaos-rev2.tex:2100` (compared with the theorem statement at `revchaos-rev2.tex:1931`).
- **Note**: Theorem 3 asserts the existence of $\gamma \in (0, 1) \setminus \{p\}$, whereas line 2100 handles $p = 1/2$ by setting $\gamma := 0$ or $\gamma := 1$, neither of which lies in the open interval $(0, 1)$.
- **Counterexample and formalization**: `GameTheory.erratum_trunc_half_gamma_choice` ([Errata.lean](Papers/arxiv_2412_06037/Errata.lean)) records $0, 1 \notin (0, 1) \setminus \{1/2\}$ and verifies that the interior truncation level $\gamma = 7/8 \in (0, 1) \setminus \{1/2\}$ with $\eta = \xi = \frac{8}{b - d}$ works on `symMatrixTwo`. `GameTheory.prop_truncatedPPI_chaos_eq_half` ([TruncatedPPI.lean](Papers/arxiv_2412_06037/TruncatedPPI.lean)) proves that this construction satisfies all chaos, period, and repelling-equilibrium conclusions of Theorem 3 for every anti-coordination game with $p = 1/2$ across $\delta \in (31/32, 1]$.

---

### 5. Third-branch domain symbol in Proposition 9 (`revchaos-rev2.tex:2648`)

- **Compiled location**: Appendix B, Proposition 9 (update map definition, `revchaos-rev2.tex:2648`, compared with line 2621 and the proof at line 2735).
- **Note**: The third piecewise branch of the map in Proposition 9 writes $[b + p^2/2, 1]$ instead of $[p + p^2/2, 1]$ (reusing the payoff matrix symbol $b = M_{01}$, which is not fixed equal to $p$, in place of $p$; line 2735 inside the proof uses $[p + p^2/2, 1]$).
- **Counterexample**: `GameTheory.erratum_imit_map_g_branch_domain` ([Errata.lean](Papers/arxiv_2412_06037/Errata.lean)) instantiates `unitOffDiagMatrix` ($a = d = 0$, $b = 1$, $c = 2$), where $p = 1/3 \in (0, 1/2)$, $b = 1$, and $[b + p^2/2, 1] = [19/18, 1] = \emptyset$, whereas $[p + p^2/2, 1] = [7/18, 1]$ matches the third affine branch established in `GameTheory.prop_imitative_chaos_lt_half` ([ImitativeChaos.lean](Papers/arxiv_2412_06037/ImitativeChaos.lean)).

## Source & Attribution

- **Title**: The emergence of chaos in population game dynamics induced by comparisons
- **Authors / Creators**: Jakub Bielawski, Łukasz Cholewa, Fryderyk Falniowski
- **Source Preprint**: [arXiv:2412.06037](https://arxiv.org/abs/2412.06037) (`https://arxiv.org/abs/2412.06037`, source file `revchaos-rev2.tex`, dated 2025-04-21, `math.DS`)
- **Copyright**: Copyright © 2025 Jakub Bielawski, Łukasz Cholewa, Fryderyk Falniowski (retained under the license below).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
- **Adaptation / Modification Notice**: This README, `## Formalization Notes`, [../arxiv-2412.06037.lean](Papers/arxiv_2412_06037/), and the Lean 4 modules in this directory are an AI-generated formalization adapted and modified from the source preprint.
- **Non-Endorsement Notice**: Neither the authors of the source preprint nor the licensors endorse this formalization or any modifications made herein.

## Mathematical Scope & Formalization Notes

Every compiled mathematical definition, lemma, proposition, theorem, and corollary across Sections 2–6 and Appendices A–D of `revchaos-rev2.tex` (`arXiv:2412.06037`) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Simplex and 1D dynamics**: $2 \times 2$ symmetric random-matching anti-coordination games (`GameTheory.IsAntiCoordMatrix`) are modeled on `Convexity.StdSimplex ℝ (Fin 2)` and coupled via `GameTheory.simplexHomeomorphIcc` to the discrete-time interval maps `GameTheory.updateMap` and `GameTheory.imitUpdateMap` on $[0, 1]$. Headline results establish minimal periods of every order $n \ge 1$ on both $[0, 1]$ and the strategy simplex, Li–Yorke chaos (`Dynamics.IsLiYorkeChaoticOn`), topological entropy at least $(\log 2) / 3$, and repelling equilibrium behavior (`Dynamics.IsRepellingFixedPtOn`).
- **Complete innovative protocol coverage including $p = 1/2$**: For $p \in (0, 1/2)$ and $\widetilde{p} \in (1/2, 1)$, `InnovativeChaos.lean` formalizes the paper's three-lap piecewise linear construction (`GameTheory.innovSwitchRate`, `GameTheory.innovDualSwitchRate`). To complete Remark 3's innovative branch for the symmetric case $p = 1/2$ (where $p / (1 - p) = 2p$ collapses), `Dynamics.innovHalfMap` and `GameTheory.innovHalfSwitchRate` give an explicit four-piece piecewise linear innovative protocol with derivative $-4$ at $p = 1/2$.
- **Statement and proof discrepancies**: Five discrepancies in `revchaos-rev2.tex` (covering the critical step-size formula in the proof of Proposition 4, swapped extrema labels in the statement of Proposition 10, the second-branch domain in Proposition 8, the $\gamma \in \{0, 1\}$ choice for Theorem 3 at $p = 1/2$, and a domain endpoint typo in Proposition 9) are documented in `## Formalization Notes` and proved via concrete counterexamples on genuine anti-coordination matrices in [Errata.lean](Papers/arxiv_2412_06037/Errata.lean), together with non-vacuity witnesses across all six equilibrium regimes $p \in (0, 1/5)$, $[1/5, 1/3]$, $(1/3, 1/2)$, $\{1/2\}$, $(1/2, 2/3)$, and $[2/3, 1)$.

## Section-to-Module Mapping

| Source Section / Appendix | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| Umbrella re-export | Re-exports all modules of `arXiv:2412.06037` | [../arxiv-2412.06037.lean](Papers/arxiv_2412_06037/) |
| Sections 2–3, Appendix A, Lemma 5 | Game simplex, payoffs, mixed Nash equilibrium, imitative/innovative protocols, inflow-outflow maps, stability, Proposition 1, period-3 / Sharkovskii / Li–Yorke / entropy bridge, reflection conjugacies | [Settings.lean](Papers/arxiv_2412_06037/Settings.lean) |
| Section 4 (Theorem 1, Remark 3) & Appendix A | Piecewise linear bimodal family (Lemma 1), innovative protocols for $p < 1/2$ (Proposition 2), $p > 1/2$ (Proposition 3), $p = 1/2$ (`innovHalfSwitchRate`), simplex lifts | [InnovativeChaos.lean](Papers/arxiv_2412_06037/InnovativeChaos.lean) |
| Section 5 & Appendix C | Symmetric imitative chaos at $p = 1/2$ (Proposition 4), perturbed PPI protocol, extremal map (Lemma 7), $\Delta_p$ interval maps (Lemma 2), chaos thresholds (Proposition 5, Proposition 6, Theorem 2), stability (Lemma 3, Corollary 1) | [PerturbedPPI.lean](Papers/arxiv_2412_06037/PerturbedPPI.lean) |
| Section 4 (Theorem 1, Remark 3) & Appendix B | Bimodal family (Lemma 6), imitative protocols for $p < 1/2$ (Proposition 9), $p > 1/2$ (Proposition 10), unified imitative/general chaos theorem (Theorem 1) & Remark 3 | [ImitativeChaos.lean](Papers/arxiv_2412_06037/ImitativeChaos.lean) |
| Section 6 & Appendix D | Truncated PPI rates, $\Delta^*_p$ & $\Gamma^*_p$, extremal map (Lemma 8), self-maps (Lemma 4), chaos thresholds (Proposition 7, Proposition 8), $p = 1/2$ repair ($\gamma = 7/8$), Theorem 3 | [TruncatedPPI.lean](Papers/arxiv_2412_06037/TruncatedPPI.lean) |
| Compiled discrepancies & regime checks | Concrete counterexamples for five source discrepancies and joint non-vacuity witnesses across all six equilibrium regimes | [Errata.lean](Papers/arxiv_2412_06037/Errata.lean) |

## Building and Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2412_06037'
```
