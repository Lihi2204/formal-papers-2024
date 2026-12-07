# An Areal Continuum Model for Mixed Traffic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Nandan Maiti, Bhargava Rama Chilukuri
- **Source**: `arXiv:2408.02353v1` (posted 2024-08-05; published in *Physica A* **690**, 2026, 131465, DOI `10.1016/j.physa.2026.131465`; staged TeX file `cas-refs.tex`)
- **Umbrella module**: `Papers.arxiv_2408_02353` (`Papers/arxiv_2408_02353.lean`)

## Formalization Notes

All notes below refer to the compiled LaTeX source `cas-refs.tex` of Nandan Maiti and Bhargava Rama Chilukuri, *An areal continuum model for mixed traffic* (`arXiv:2408.02353v1`, posted 2024-08-05; *Physica A* **690**, 2026, 131465). For each item, the literal printed expression is formalized alongside a compiling counterexample on physical highway parameters satisfying the paper's standing assumptions, followed by the repaired mathematical statement.

---

### 1. Temporal-Platoon Spatio-Temporal-Width Volume in Eq. `(9a)` (`\eqref{eq:ed_vol1}`)

- **Source location**: Section 2.1.2, Eq. `(9a)` (`\label{eq:ed_vol1}`, `cas-refs.tex` line 183) and Figure 2(b) (`\label{fig:edie_def}`, `EDIE_2.jpg`, line 193).
- **Note**: For a platoon observed over a fixed duration $T > 0$ spanning longitudinal bounding length $X > 0$ across road width $W > 0$ between boundary trajectories of speeds $v_0, v_N > 0$ (Figure 2(b)), Eq. `(9a)` prints
  $$\mathrm{Vol.} = T X W - \frac{T^2 W}{2}\left(\frac{1}{v_0} + \frac{1}{v_N}\right),$$
  carrying over the reciprocal-speed factor $\frac{1}{v_0} + \frac{1}{v_N}$ from the fixed-distance strip Eq. `(6)` (`\eqref{eq:ed_vol}`, line 161). Over duration $T$, the boundary vehicles traverse longitudinal distances $T v_0$ and $T v_N$, so the excluded triangular corners in $(t, x)$-space have areas $\frac{1}{2} T^2 v_0$ and $\frac{1}{2} T^2 v_N$. Integrating 3D Lebesgue measure over the trajectory strip $\{(t, x, y) : 0 \le t \le T,\; 0 \le y \le W,\; v_N t \le x \le X - v_0 T + v_0 t\}$ yields the dimensionally consistent volume
  $$\mathrm{Vol}_b = T X W - \frac{T^2 W}{2}(v_0 + v_N).$$
  At finite $T > 0$ (highlighted on `cas-refs.tex` line 188), the two expressions agree if and only if $v_0 + v_N = \frac{1}{v_0} + \frac{1}{v_N}$, whereas in the short-time limit $T \to 0^+$ both denominators are $T X W + O(T^2)$ and yield the same limiting areal flow and areal density after dividing numerator and denominator by $T$.
- **Lean counterexample**: `ArealContinuumTraffic.printedTemporalPlatoonVolume_ne_volume_highway` (and `ArealContinuumTraffic.printedTemporalPlatoonVolume_eq_iff`) in `Papers/arxiv_2408_02353/ContinuumVariables.lean`, evaluated on a $100\;\mathrm{m}$ segment of the $10.5\;\mathrm{m}$ corridor ($T = 1$, $X = 100$, $W = 21/2$, $v_0 = 15$, $v_N = 10$).
- **Amended statements**: `ArealContinuumTraffic.volume_temporalPlatoonRegion`, `ArealContinuumTraffic.toReal_volume_temporalPlatoonRegion`, `ArealContinuumTraffic.tendsto_temporalPlatoonArealFlow_short_time`, and `ArealContinuumTraffic.tendsto_temporalPlatoonArealDensity_short_time` in `Papers/arxiv_2408_02353/ContinuumVariables.lean`.

---

### 2. Printed Chennai Car Wave-Speed Entry in Table 4

- **Source location**: Section 3.3, displayed wave-speed inequality (`cas-refs.tex` lines 453–455), Table 4 (`\label{tab:model_com_smulders}`, line 493), Section 4.3.1 prose (line 701), and Appendix Table A.6 (`\label{tab:model_com_car}`, line 842).
- **Note**: Section 3.3 states that calibrated congestion wave speeds follow the strict ordering $\omega_a^{\mathrm{HVs}} > \omega_a^{\mathrm{cars}} > \omega_a^{\mathrm{TWs}}$ across all three study corridors. Evaluating the class-specific Smulders wave-speed formula Eq. `(17)` (`\eqref{eq:str_wave1}`, line 441, $\omega_a^i = v_{\mathrm{crit}}^i k_{a,\mathrm{crit}}^i / (k_{a,\mathrm{jam}} - k_{a,\mathrm{crit}}^i)$) at $k_{a,\mathrm{jam}} = 1000$ on Chennai's calibrated car parameters ($v_{\mathrm{cr}}^{\mathrm{car}} = 25$, $k_{a,\mathrm{cr}}^{\mathrm{car}} = 200$) gives $\omega_a^{\mathrm{car}} = 25 \times 200 / 800 = 6.25$, which satisfies $7.67 > 6.25 > 5.94$. Table 4 and Appendix Table A.6 instead print `5.25` for Chennai cars, reversing the car and two-wheeler entries ($5.25 < 5.94$).
- **Lean verification**: `ArealContinuumTraffic.table4PrintedWaveSpeed_chennai_car_lt_twoWheeler` and `ArealContinuumTraffic.table4ExactWaveSpeed_chennai_car` in `Papers/arxiv_2408_02353/FundamentalDiagrams.lean`.
- **Formalized statement**: `ArealContinuumTraffic.table4ExactWaveSpeed_strict_order` in `Papers/arxiv_2408_02353/FundamentalDiagrams.lean` (proving $\omega_a^{\mathrm{TWs}} < \omega_a^{\mathrm{cars}} < \omega_a^{\mathrm{HVs}}$ across Chennai, Surat, and Guwahati under Eq. `\eqref{eq:str_wave1}`).

---

### 3. Single-Stream Smulders Demand–Supply Flux in Eq. `(24)` (`\eqref{eq:dem_sup}`)

- **Source location**: Section 4.3.1, Eq. `(24)` (`\label{eq:dem_sup}`, `cas-refs.tex` lines 649–651) and Figure 10 (`\label{fig:godu}`, `godu_fd.jpg`, lines 652–656).
- **Note**: Eq. `(23)` (lines 645–647) and Figure 10 specify the Godunov / Cell Transmission Model interface flux $\Phi_j = \min\{\lambda(k_{a,j-1}), \mu(k_{a,j}), q_{a,\max}\}$ using a nondecreasing sending demand $\lambda(k_a)$ that saturates at capacity $q_{a,\max}$ above the capacity density. Eq. `(24)` (`\eqref{eq:dem_sup}`) instead substitutes the raw Smulders flow expression $v(k_{a,j-1}) k_{a,j-1}$ directly into the minimum:
  $$\Phi_j(k_{a,j-1}, k_{a,j}) = \min\{v(k_{a,j-1}) k_{a,j-1},\; (K_{a,\mathrm{jam}} - k_{a,j}) \omega_a,\; q_{a,\max}\}.$$
  Because $v(k_a) k_a = \omega_a (K_{a,\mathrm{jam}} - k_a)$ decreases to $0$ on $(k_{a,\mathrm{crit}}, K_{a,\mathrm{jam}}]$, this expression under-discharges every congested upstream state $k_{a,j-1} \in (k_{a,\mathrm{crit}}, K_{a,\mathrm{jam}}]$ into an uncongested downstream cell and evaluates to $0$ at $(K_{a,\mathrm{jam}}, 0)$ (preventing a stopped queue at jam density from discharging into an empty downstream cell).
- **Lean counterexamples**: `ArealContinuumTraffic.printedSmuldersDemSupFlux_lt_ctmInterfaceFlux`, `ArealContinuumTraffic.printedSmuldersDemSupFlux_kJam_zero_freeze`, `ArealContinuumTraffic.printedSmuldersDemSupFlux_chennai_stream`, and `ArealContinuumTraffic.printedSmuldersDemSupFlux_table4_calibrated` in `Papers/arxiv_2408_02353/CellTransmissionModel.lean`.
- **Amended statements**: `ArealContinuumTraffic.smuldersDemand`, `ArealContinuumTraffic.smuldersSupply`, `ArealContinuumTraffic.ctmInterfaceFlux_smulders_self`, `ArealContinuumTraffic.ctmInterfaceFlux_smulders_eq_capacity`, `ArealContinuumTraffic.conservativeUpdate_ctmInterfaceFlux_mem_Icc`, and `ArealContinuumTraffic.iterate_conservativeUpdate_ctmInterfaceFlux_mem_Icc` in `Papers/arxiv_2408_02353/CellTransmissionModel.lean`.

---

### 4. Multi-Class CTM Supply-Constrained Merge Formula in Eq. `(26)` (`\eqref{eq:mc_ctm3}`)

- **Source location**: Section 4.3.1, Eq. `(26a–b)` (`\label{eq:mc_ctm3}`, `cas-refs.tex` lines 678–683).
- **Note**: To adapt Daganzo's (1995) priority-proportional merge rule to cars and heavy vehicles with density shares $p_j^{\mathrm{car}} + p_j^{\mathrm{HV}} = 1$ when $\mu_{j+1}^{\mathrm{mix}} < \lambda_j^{\mathrm{car}} + \lambda_j^{\mathrm{HV}}$, Eq. `(26)` writes a four-way minimum:
  $$q_{a,j}^{\mathrm{car}}(t) = \min\{\lambda_j^{\mathrm{car}},\; \mu_{j+1}^{\mathrm{mix}} - \lambda_j^{\mathrm{HV}},\; p_j^{\mathrm{car}} \mu_{j+1}^{\mathrm{mix}},\; q_{a,\max}\}$$
  (and analogously for $q_{a,j}^{\mathrm{HV}}(t)$, with a minor subscript typo $\lambda_l^{\mathrm{HV}}$ for $\lambda_j^{\mathrm{HV}}$). Whenever $\mu_{j+1}^{\mathrm{mix}} < \lambda_j^{\mathrm{HV}}$, the term $\mu_{j+1}^{\mathrm{mix}} - \lambda_j^{\mathrm{HV}}$ is strictly negative, making the four-way `min` strictly negative; moreover, whenever neither class's demand is exhausted ($p_j^{\mathrm{car}} \mu_{j+1}^{\mathrm{mix}} \le \lambda_j^{\mathrm{car}}$ and $p_j^{\mathrm{HV}} \mu_{j+1}^{\mathrm{mix}} < \lambda_j^{\mathrm{HV}}$), the `min` evaluates to $\mu_{j+1}^{\mathrm{mix}} - \lambda_j^{\mathrm{HV}} < p_j^{\mathrm{car}} \mu_{j+1}^{\mathrm{mix}}$ rather than the proportional allocation stated on `cas-refs.tex` line 671. Replacing the outer comparison by Daganzo's (1995) median operator $\min\{\lambda_j^{\mathrm{car}}, \max\{\tilde{\mu}_{j+1} - \lambda_j^{\mathrm{HV}}, p_j^{\mathrm{car}} \tilde{\mu}_{j+1}\}\}$ (with $\tilde{\mu}_{j+1} = \min\{\mu_{j+1}^{\mathrm{mix}}, q_{a,\max}\}$) restores nonnegativity, feasibility (`\eqref{eq:mc_ctm_1}`), capacity saturation, unexhausted proportional sharing, and exhausted-class spillover.
- **Lean counterexamples**: `ArealContinuumTraffic.printedMctmFlowCar_neg_of_supply_lt_hv_demand`, `ArealContinuumTraffic.printedMctmFlowHV_neg_of_supply_lt_car_demand`, `ArealContinuumTraffic.printedMctmFlowCar_eq_sub_and_lt_prop_share`, and `ArealContinuumTraffic.printedMctmFlow_chennai_platoon_neg` in `Papers/arxiv_2408_02353/CellTransmissionModel.lean`.
- **Amended statements**: `ArealContinuumTraffic.daganzoMergeFlowCar`, `ArealContinuumTraffic.daganzoMergeFlowHV`, `ArealContinuumTraffic.daganzoMergeFlow_add_eq_min`, `ArealContinuumTraffic.isFeasibleMergeFlow_daganzoMergeFlow`, `ArealContinuumTraffic.daganzoMergeFlow_eq_prop_share_of_unexhausted`, and `ArealContinuumTraffic.daganzoMergeFlow_eq_spillover_of_car_exhausted` in `Papers/arxiv_2408_02353/CellTransmissionModel.lean`.

---

### 5. Multi-Class CTM Cell Density Update Stencil in Eq. `(28a–b)` (`\eqref{eq:mc_ctm5}`)

- **Source location**: Section 4.3.1, Eq. `(28a–b)` (`\label{eq:mc_ctm5}`, `cas-refs.tex` lines 692–698) and Figure 11 (`\label{fig:mc_ctm}`, `mc_ctm.jpg`, lines 672–676).
- **Note**: In Figure 11 and Eqs. `(26)`–`(27)` (`\eqref{eq:mc_ctm3}`–`\eqref{eq:mc_ctm4}`), $q_{a,j}^i(t)$ denotes the advancing vehicle-area flow leaving sending cell $j$ and entering downstream receiving cell $j + 1$. Eq. `(28a–b)` writes the cell density update with forward-shifted index $q_{a,j+1}^i(t) - q_{a,j}^i(t)$:
  $$k_{a,j}^i(t + 1) = k_{a,j}^i(t) + \frac{\Delta t}{l_j}\bigl(q_{a,j+1}^i(t) - q_{a,j}^i(t)\bigr)$$
  rather than upstream inflow minus downstream outflow $q_{a,j-1}^i(t) - q_{a,j}^i(t)$. Under the printed index shift, an isolated platoon in cell $j_0$ leaves downstream cell $j_0 + 1$ at zero density while moving positive areal density backward into upstream cell $j_0 - 1$, and if cell $j_0 - 1$ is already at jam density $K_{a,\mathrm{jam}}$ while cell $j_0 + 1$ has spare supply, $q_{a,j_0}(t) > 0$ pushes $k_{a,j_0 - 1}(t + 1)$ strictly above $K_{a,\mathrm{jam}}$. Using the upstream-inflow stencil $q_{a,j-1}^i(t) - q_{a,j}^i(t)$ restores forward downstream propagation, exact discrete vehicle-area conservation, and `[0, K_{a,\mathrm{jam}}]` invariant-domain preservation under the CFL condition.
- **Lean counterexamples**: `ArealContinuumTraffic.printedMctmStep_isolated_platoon_backward` and `ArealContinuumTraffic.printedMctmStep_gt_kJam` in `Papers/arxiv_2408_02353/CellTransmissionModel.lean`.
- **Amended statements**: `ArealContinuumTraffic.mctmStep`, `ArealContinuumTraffic.mctmStep_const_length_eq_conservativeUpdate`, `ArealContinuumTraffic.sum_Icc_area_mctmStep`, `ArealContinuumTraffic.sum_Icc_area_mctmTotalDensity_mctmStep`, `ArealContinuumTraffic.mctmStep_invariant_domain`, `ArealContinuumTraffic.iterate_mctmCoupledStep_invariant_domain`, `ArealContinuumTraffic.carDensityShare_lt_downstream_of_faster`, and `ArealContinuumTraffic.carDensityShare_tail_lt_of_faster` in `Papers/arxiv_2408_02353/CellTransmissionModel.lean`.

## Source & Attribution

- **Title**: *An areal continuum model for mixed traffic*
- **Author(s)**: Nandan Maiti, Bhargava Rama Chilukuri
- **Copyright**: Copyright © 2024 Nandan Maiti, Bhargava Rama Chilukuri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02353 (`arXiv:2408.02353v1`); DOI: https://doi.org/10.1016/j.physa.2026.131465; Volume 690, 15 May 2026, 131465
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

This directory formalizes the mathematical definitions, analytical derivations, fundamental diagram models, hyperbolic shock-wave and characteristic PDE equations, empirical parameter inequalities, and single-stream / multi-class Cell Transmission Model (CTM) numerical schemes of `arXiv:2408.02353v1` in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external-pillar axioms.

**Scope boundary**: Video image-processing trajectory extraction, nonlinear least-squares regression fitting ($R^2$ and $\mathrm{RMSE}$ scores computed on proprietary trajectory datasets from Chennai, Surat, and Guwahati), and graphical multi-step numerical plot renderings (Figures 3–7 and 12) are empirical data analyses and visual illustrations rather than deductive theorems. Every analytical formula, functional relationship, calibrated Smulders parameter inequality, continuum conservation and characteristic theorem, distributional shock/entropy characterization, and discrete CTM conservation, invariant-domain, and platoon-overtaking property stated in `cas-refs.tex` is formalized. Statement discrepancies identified in the compiled `arXiv:2408.02353v1` TeX source are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`cas-refs.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2.1.1 & Section 2.1.2 (`\eqref{eq:cnt_eqn0}`–`\eqref{eq:ed_vol1}`) | `Papers/arxiv_2408_02353/ContinuumVariables.lean` | Space-time-width control-volume vehicle-area conservation, classical areal continuum PDE $\partial_x q_a + \partial_t k_a = f(t, x)$, equivalence with scalar conservation laws, finite-difference limit passage, space-time rectangle integral balance, generalized Edie areal variables ($q_a, k_a, v_a$), space-mean speed identity $v_a = v_s$, 3D Lebesgue volume (`MeasureTheory.volume`) of spatial and temporal platoon regions, and short-distance / short-time limits. |
| Section 2.1.3 & Section 3.1 (`\eqref{eq:k_ka}`–`\eqref{eq:ka_oa1}`, Table 1) | `Papers/arxiv_2408_02353/VariableRelationships.lean` | Scaling laws $k_a = (\bar{e} / w) k$, $q_a = (\bar{b} / w) q$, and $v_a = v_s$; heterogeneous and homogeneous point-detector occupancy formulas; area-occupancy formula and road-width invariance; Chebyshev mixed-traffic bound $k_a < ao$ when larger vehicles move no faster than smaller vehicles; and Table 1 study corridor vehicle footprint comparisons against the $10.5\;\mathrm{m}$ carriageway width. |
| Section 3.2, Section 3.3 & Appendix (`\eqref{eq:str_wave}`–`\eqref{eq:str_wave1}`, Tables 2–4 & A.5–A.7) | `Papers/arxiv_2408_02353/FundamentalDiagrams.lean` | Oblique cumulative arrival and occupancy curves; analytical properties (roots, monotonicity, continuity, concavity, and capacity) of all six speed–density and flow–density models in Table 2 (Greenshields, Greenberg, Underwood, Del Castillo–Benítez, Daganzo, and Smulders); general finite-class areal fundamental diagrams; and calibrated Smulders three-city / three-class critical-density and wave-speed strict orderings. |
| Section 4.1 & Section 4.2 (`\eqref{eq:shock}`–`\eqref{eq:wave}`) | `Papers/arxiv_2408_02353/ShockAndCharacteristics.lean` | Control-volume and distributional weak-solution Rankine–Hugoniot shock-speed characterizations; Kružkov and Oleinik chord admissibility for concave and Smulders areal fluxes versus expansive-jump non-admissibility; Smulders characteristic wave speed $c(k_a)$ and critical-density differentiability criterion; quasilinear transport equivalence, straight-line characteristics, centered Smulders free-flow rarefaction fan, and Chennai shock/wave benchmarks. |
| Section 4.3 & Section 4.3.1 (`\eqref{eq:dem_sup}`–`\eqref{eq:mc_ctm5}`) | `Papers/arxiv_2408_02353/CellTransmissionModel.lean` | Single-stream Smulders Godunov demand–supply CTM flux and explicit-CFL `[0, K_{a,\mathrm{jam}}]` invariant-domain preservation; Daganzo priority-proportional median two-class merge flows, feasibility, capacity saturation, and spillover; conservative cell updates on non-uniform highway meshes, exact discrete vehicle-area conservation, multi-step `[0, K_{a,\mathrm{jam}}]` invariance, and leading-edge fast-class overtaking / trailing-edge slow-class lag during platoon dispersion. |
