# Stability and Decay Rate Estimates for a Nonlinear Dispersed Flow Reactor Model with Boundary Control

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2411.11550` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below document three minor discrepancies identified in the compiled preprint `preprint.tex` (`arXiv:2411.11550v2`, dated 2025-04-22; *Stability and decay rate estimates for a nonlinear dispersed flow reactor model with boundary control*, Y. Yevgenieva, A. Zuyev, P. Benner). All main theorem statements of the paper (Lemma 4.1, Theorem 4.2, Theorem 4.3) remain valid and are proved unconditionally in this formalization.

### 1. Constant `\mu_r` in the proof of Theorem 4.2 (`n = 1`, `0 < l < 1`)

- **Source location**: `preprint.tex` (`arXiv:2411.11550v2`, 2025-04-22), Section 4.1, proof of Theorem 4.2, lines 342–350.
- **Note**: In estimating the operator norm of the Gateaux derivative `r'(\xi)` on `X = L^2(0, l)`, the displayed calculation computes an `L^2(0, l)` norm of the multiplier rather than its `L^\infty(0, l)` norm, obtaining the Lipschitz constant
  $$\mu_r := k n l^{1/2} \left(M + \sup_{x \in [0, l]} \overline{C}_A(x)\right)^{n - 1}.$$
  For a multiplication operator `(\varphi \mapsto m \cdot \varphi)` on `L^2(0, l)`, the `L^2 \to L^2` operator norm is `\|m\|_{L^\infty(0, l)}`, not `\|m\|_{L^2(0, l)}`. In particular, when `n = 1` and `0 < l < 1`, the formula evaluates to `\mu_r = k l^{1/2} < k`, whereas the true Lipschitz constant of `r` on `L^2(0, l)` is `k`.
- **Lean counterexample**:
  - `Papers.arxiv_2411_11550.dftrReaction_mu_r_counterexample_linear_steadyState` (`Papers/arxiv_2411_11550/Examples.lean`), specializing `dftrReaction_mu_r_counterexample_of_nonneg` (`Papers/arxiv_2411_11550/WellPosedness.lean`): for the explicit positive `n = 1` steady state `\overline{C}_A = \mathrm{dftrSteadyStateLinear}(1/4, 1, 1, 1, 1)` solving Eq. (3.2) (`IsSteadyState (1/4) 1 1 1 1 1 \overline{C}_A`) with `M = 1`, the nonnegative deviations `\xi_1 \equiv 1` and `\xi_2 \equiv 0` (where `\mathrm{Sat}_M(\xi_i) + \overline{C}_A > 0` everywhere, so `dftrReaction` coincides with the raw expression) satisfy `\mu_r \|\xi_1 - \xi_2\|_{L^2} < \|r(\xi_1) - r(\xi_2)\|_{L^2}` for `\mu_r = 1/2`.
- **Formalized statement**:
  - `Papers.arxiv_2411_11550.dftrReaction_lipschitz_of_one_le` (`Papers/arxiv_2411_11550/WellPosedness.lean`) establishes the exact global `L^2`-Lipschitz bound `\|r(\xi_1) - r(\xi_2)\|_{L^2} \le k n (M + B)^{n - 1} \|\xi_1 - \xi_2\|_{L^2}` for all `n \ge 1` (without the spurious `l^{1/2}` factor), where `B \ge \sup_{x \in [0, l]} |\overline{C}_A(x)|`.

### 2. Global Lipschitz continuity for `0 < n < 1` in the proof of Theorem 4.2

- **Source location**: `preprint.tex` (`arXiv:2411.11550v2`, 2025-04-22), Section 3 (line 196, definition of `r`) and Section 4.1, proof of Theorem 4.2, lines 337–351.
- **Note**: The proof of Theorem 4.2 bounds `(\mathrm{Sat}_M(\xi) + \overline{C}_A)^{n - 1}` above by `(M + \sup_{x \in [0, l]} \overline{C}_A)^{n - 1}` and invokes the global Lipschitz hypothesis Eq. (2.1) of Theorem 2.2 for all `n > 0`. However, when `0 < n < 1` (such as `n = 1/2`, treated in Section 5), the exponent `n - 1` is negative, so `(M + \sup \overline{C}_A)^{n - 1}` is a lower bound rather than an upper bound as `\mathrm{Sat}_M(\xi) + \overline{C}_A \to 0^+`. Moreover, whenever `M > \sup_{x \in [0, l]} \overline{C}_A(x)` and `n = 1/2`, even restricted to states with nonnegative concentrations `\mathrm{Sat}_M(\xi) + \overline{C}_A \ge 0`, the derivative blows up at `\xi = -\overline{C}_A` and `r : L^2(0, l) \to L^2(0, l)` fails to satisfy any global Lipschitz condition Eq. (2.1). Consequently, Theorem 2.2 does not apply directly to `r` in this regime.
- **Lean counterexample**:
  - `Papers.arxiv_2411_11550.dftrReaction_not_lipschitz_half_steadyState` (`Papers/arxiv_2411_11550/Examples.lean`), combining `exists_isSteadyState_half` and `dftrReaction_not_lipschitz_half` (`Papers/arxiv_2411_11550/WellPosedness.lean`): constructs via Picard--Lindelöf a genuine `C^2` positive steady state `\overline{C}_A` of Eq. (3.2) for `n = 1/2` on `[0, 1/4]` (`D_{ax} = v = k = 1`, `3/2 \le \overline{u}`, `5/2 \le \overline{C}_A(x) \le 6`) and proves that for `M = 7`, there exists no `L \in \mathbb{R}` with `\|r(\xi_1) - r(\xi_2)\|_{L^2} \le L \|\xi_1 - \xi_2\|_{L^2}` for all `\xi_1, \xi_2 \in L^2(0, 1/4)`. The witnessing pairs `\xi_1 = -\overline{C}_A + \delta` and `\xi_2 = -\overline{C}_A` (`0 < \delta \le M - 6`) keep `\mathrm{Sat}_M(\xi_i) + \overline{C}_A \in \{0, \delta\} \subset [0, \infty)`.
- **Amended statements**:
  - In the strictly positive sub-saturation regime `0 \le n \le 1`, `0 \le M`, and `0 < c \le \overline{C}_A(x) - M` for all `x \in [0, l]` (so `c` is a positive lower bound on `\inf_{[0, l]} \overline{C}_A - M`), `Papers.arxiv_2411_11550.dftrReaction_lipschitz_of_lt_inf` (`Papers/arxiv_2411_11550/WellPosedness.lean`) proves the global `L^2`-Lipschitz bound `|k| n c^{n - 1}`, under which Theorem 2.2 applies directly (`Papers.arxiv_2411_11550.existsUnique_dftrMildSol_liYong_of_lt_inf`; the `n \ge 1` case is handled by `existsUnique_dftrMildSol_liYong`).
  - For arbitrary `n \ge 0` and `M \ge 0` (including `0 < n < 1` with `M \ge \inf \overline{C}_A`), `Papers.arxiv_2411_11550.existsUnique_dftrMildSol` (`Papers/arxiv_2411_11550/WellPosedness.lean`) proves Theorem 4.2 unconditionally by uniformly approximating `r` with globally Lipschitz, monotone dissipative regularizations `posRpowReg` and passing to the limit via the Hilbert energy approximation theorem `SemilinearEvolution.existsUnique_semilinearMildSolution_of_dissipative_approx`.

### 3. Negative-concentration domain of `r(\xi)` in Section 3

- **Source location**: `preprint.tex` (`arXiv:2411.11550v2`, 2025-04-22), Section 3, lines 170–179 and 194–197 (`r(\xi) = k \overline{C}_A^n - k (\mathrm{Sat}_M(\xi) + \overline{C}_A)^n`).
- **Note**: The saturation constant `M` is only assumed to be a positive finite constant (`M < \infty`), without imposing `M \le \inf_{x \in [0, l]} \overline{C}_A(x)`. Whenever `M > \inf_{x \in [0, l]} \overline{C}_A(x)`, arbitrary deviations `\xi \in L^2(0, l)` can produce negative shifted values `\mathrm{Sat}_M(\xi) + \overline{C}_A < 0` (`dftrReactionRawFun_neg_base_of_gt_inf`), where:
  1. real fractional powers `(\mathrm{Sat}_M(\xi) + \overline{C}_A)^n` (such as `n = 1/2` in Section 5) are undefined in `\mathbb{R}` without clamping negative concentrations to `0`; and
  2. even for integer powers such as `n = 2` (Table 1 of Section 5), when `M > 2 \sup_{x \in [0, l]} \overline{C}_A(x)`, the unclamped expression fails dissipativity (`0 < \langle r_{\mathrm{raw}}(\xi), \xi \rangle_{L^2}` at `\xi \equiv -M`), breaking Theorem 4.3 for mild solutions.
- **Lean counterexample & equivalence**:
  - `Papers.arxiv_2411_11550.dftrReactionRawFun_not_dissipative_sq` (`Papers/arxiv_2411_11550/WellPosedness.lean`) proves `0 < \int_0^l r_{\mathrm{raw}}(-M) (-M)\,dx` for `n = 2` whenever `0 \le \overline{C}_A \le B` and `2 B < M`.
  - In the physical sub-saturation regime `0 \le M` and `\forall x \in [0, l], M \le \overline{C}_A(x)` (where `\mathrm{Sat}_M(\xi) + \overline{C}_A \ge 0` everywhere on `[0, l]`), `dftrReactionRaw` (`Papers/arxiv_2411_11550/Model.lean`) defines the literal unclamped operator without clamping and `dftrReactionRaw_eq_dftrReaction` proves `dftrReactionRaw = dftrReaction` on all of `L^2(0, l)`, yielding Theorem 4.2 (`existsUnique_dftrMildSol_raw`) and Theorem 4.3 (`dftrMildSolRaw_weighted_norm_le`) for the literal unclamped operator. Outside that regime, `dftrReaction` uses the standard monotone nonnegative clamp `posRpow y n := (\max(y, 0))^n`, which agrees almost everywhere with `dftrReactionRawFun` on all nonnegative concentrations (`dftrReaction_ae_eq_raw`), while the classical PDE statements (`IsOriginalDFTRSol`, `IsDFTRClassicalSol`, and the Theorem 4.3 bounds in `Stability.lean`) use literal unclamped powers on explicitly nonnegative concentrations.

## Source & Attribution

- **Title**: *Stability and decay rate estimates for a nonlinear dispersed flow reactor model with boundary control*
- **Author(s)**: Yevgeniia Yevgenieva, Alexander Zuyev, Peter Benner
- **Copyright**: Copyright © 2025 Yevgeniia Yevgenieva, Alexander Zuyev, Peter Benner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11550 (`arXiv:2411.11550v2`, dated 2025-04-22); DOI: https://doi.org/10.23919/ECC65951.2025.11187013; Published (math.AP, DOI 10.23919/ECC65951.2025.11187013)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper studies a one-dimensional nonlinear isothermal dispersed flow tubular reactor (DFTR) on `(0, l)` with Danckwerts boundary conditions and an inlet proportional boundary feedback law `u_w(t) = α w(0, t)` (`α ∈ [0, 1/2]`) for reactions of arbitrary nonnegative order `n > 0`.

- **Formalized results**: Every mathematical definition, lemma, theorem, remark, and analytical formula in Sections 2–5 of `preprint.tex` is formalized unconditionally under standard Lean axioms, with zero `sorry`s and no additional axioms.
- **Outside scope**: The MATLAB R2019b (`bvp4c` / `pdepe`) numerical PDE simulations in Section 5 (Figs. 1–3 and the numerically estimated decay rates `\lambda_N` in Table 1) are empirical computations and are not formally reproduced. All analytical Section 5 formulas — the physical parameter set Eq. (5.1), Péclet number `Pe = v l / D_ax = 4`, quadratic initial perturbation Eq. (5.2), explicit `n = 1` steady state (`C_5`, `C_6`), and theoretical decay rate `\lambda_T = 0.0025` — are formally verified.
- **Mathematical notes**:
  - Across all reaction orders `n ≥ 0`, `dftrReaction` defines `r(\xi)` using the nonnegative power clamp `posRpow y n := (max y 0)^n`, which coincides identically with the literal unclamped operator `dftrReactionRaw` whenever `0 ≤ M ≤ \overline{C}_A` (`dftrReactionRaw_eq_dftrReaction`) and almost everywhere with `dftrReactionRawFun` whenever `0 ≤ \overline{C}_A` and `0 ≤ \mathrm{Sat}_M(\xi) + \overline{C}_A` (`dftrReaction_ae_eq_raw`). Because `r` is not globally Lipschitz when `0 < n < 1` and `M > \inf \overline{C}_A` (see `## Formalization Notes`), global mild well-posedness (Theorem 4.2) is proved unconditionally for all `n ≥ 0` via uniform monotone dissipative regularizations (`existsUnique_dftrMildSol`), while Theorem 2.2 is also applied directly in both globally Lipschitz regimes (`existsUnique_dftrMildSol_liYong` for `n ≥ 1`, and `existsUnique_dftrMildSol_liYong_of_lt_inf` for `0 ≤ n ≤ 1` with `0 < c ≤ \overline{C}_A - M`).
  - In Section 4.2, with `\mathcal{E} = \frac{1}{2} \int_0^l \rho w^2 dx` and `\gamma = v / (2 D_{ax})`, integration by parts yields the sharper differential inequality `\dot{\mathcal{E}} \le -(v^2 / (4 D_{ax})) \mathcal{E}`, which directly implies both the paper's bound Eq. (4.6) (`-(v^2 / (8 D_{ax})) \mathcal{E}`) and decay rate `\lambda_T = v^2 / (16 D_{ax})` (Eqs. (4.7)–(4.8)) as well as the sharpened norm decay rate `v^2 / (8 D_{ax})`. Both bounds are proved in `Stability.lean` (for mild solutions without extra regularity, and for classical `C^{2,1}` solutions under explicit joint-continuity hypotheses justifying differentiation under the integral sign).

## Module Structure & Source Mapping

All paper declarations live inside `namespace Papers.arxiv_2411_11550` across the modules in [`Papers/arxiv_2411_11550/`](Papers/arxiv_2411_11550/).

| Paper Section / Reference | Module | Key Declarations |
| --- | --- | --- |
| Sec. 2, Theorem 2.1 (Lumer--Phillips) | `Semigroup.lean` | `dftrOperator_isMDissipative`, `exists_contractionSemigroup_dftrOperator` |
| Sec. 2, Theorem 2.2 (Eq. (2.1)) | `WellPosedness.lean` | `existsUnique_dftrMildSol_liYong`, `existsUnique_dftrMildSol_liYong_of_lt_inf` (via `SemilinearEvolution.existsUnique_semilinearMildSolution_liYong`) |
| Sec. 3, Eq. (3.1), Eq. (3.2), Eq. (3.3), Eq. (3.4), Remark 3.1 | `Model.lean` | `IsSteadyState`, `dftrFeedbackControl`, `IsOriginalDFTRSol`, `IsDFTRClassicalSol`, `originalDFTRSol_iff_dftrClassicalSol` |
| Sec. 3, `\mathrm{Sat}_M`, Eq. (3.5), `r(\xi)`, Eq. (3.6) | `Model.lean` | `dftrL2`, `dftrH2`, `dftrDomain`, `dftrZeroDomain`, `dftrOperator`, `sat`, `posRpow`, `dftrReaction`, `dftrReactionRaw`, `dftrReactionRaw_eq_dftrReaction`, `dftrClassicalSol_eq_dftrOperator_add_dftrReaction` |
| Sec. 4.1, Lemma 4.1, Eqs. (4.1)–(4.2) | `Semigroup.lean` | `dftrOperator_inner_eq`, `dftrOperator_isDissipative`, `dense_dftrZeroDomain`, `dense_dftrDomain`, `dftrOperator_subScalar_surjective`, `dftrContractionSemigroup`, `dftrSemigroup`, `dftrSemigroup_generator` |
| Sec. 4.1, Definition 4.1, Eq. (4.3) | `WellPosedness.lean` | `IsDFTRMildSol`, `IsDFTRMildSolRaw`, `isDFTRMildSol_iff`, `isDFTRMildSol_iff_integral`, `isDFTRMildSolRaw_iff_isDFTRMildSol` |
| Sec. 4.1, Theorem 4.2 | `WellPosedness.lean` | `existsUnique_dftrMildSol`, `existsUnique_dftrMildSol_raw`, `existsUnique_dftrMildSol_liYong`, `existsUnique_dftrMildSol_liYong_of_lt_inf`, `dftrReaction_lipschitz_of_one_le`, `dftrReaction_lipschitz_of_lt_inf`, `dftrReaction_continuous`, `dftrReactionRawFun_not_dissipative_sq` |
| Sec. 4.2, Theorem 4.3, Eq. (4.4), Eq. (4.5), Eq. (4.6), Remarks 4.1–4.2, Eq. (4.7), Eq. (4.8) | `Stability.lean` | `dftrWeight`, `dftrWeightedL2`, `dftrEnergy`, `dftrL2EquivWeighted`, `dftrWeightedSemigroup`, `dftrWeightedH2_inner_eq`, `dftrWeightedContractionSemigroup`, `dftrTheoreticalDecayRate`, `dftrMildSol_weighted_norm_le_of_gamma`, `dftrMildSol_weighted_norm_le`, `dftrMildSolRaw_weighted_norm_le`, `dftrMildSol_norm_le`, `dftrClassicalSol_energy_hasDerivAt_le`, `dftrClassicalSol_energy_le`, `dftrClassicalSol_weighted_norm_le` |
| Sec. 5, Eq. (5.1), `Pe`, Eq. (5.2), linear `n = 1` steady state (`C_5`, `C_6`), `\lambda_T = 0.0025` | `Examples.lean` | `dftrPeclet`, `dftrPeclet_eq_values`, `dftrTheoreticalDecayRate_eq_values`, `dftrNumericalValues_wellPosed_and_stable`, `dftrInitialProfile`, `exists_mem_dftrH2Submodule_initialProfile`, `dftrSteadyStateLinear`, `dftrSteadyStateLinear_isSteadyState`, `exists_isSteadyState_half`, `dftrSteadyState_isOriginalDFTRSol_zero`, `exists_nonzero_dftrClassicalSol_energy_decay`, `exists_nonzero_dftrMildSol_values` |
