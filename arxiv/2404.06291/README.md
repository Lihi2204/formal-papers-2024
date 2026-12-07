# Formalization of `arxiv-2404.06291`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Lanjing Bao, Rachel Kuske, Daniil Yurchenko, and Igor
Belykh, *"Computer-assisted global analysis for vibro-impact dynamics: a reduced smooth maps
approach"* (`arXiv:2404.06291`), exported via `Papers/arxiv-2404.06291.lean`.

## Formalization Notes

All five formalization notes identified during the formalization of Lanjing Bao, Rachel Kuske, Daniil Yurchenko,
and Igor Belykh, *"Computer-assisted global analysis for vibro-impact dynamics: a reduced smooth
maps approach"* (`arXiv:2404.06291`), follow the Formalization notes: exact source
location, mathematical counterexample, compiling Lean disproof satisfying all remaining original
hypotheses, and sharp amended Lean theorem.

---

### Note 1: Omitted Decreasing-Orientation Hypothesis in Statement 1, Part 1

1. **Source location**:
   `SIADS_computer_assisted_global_analysis.tex`, Section 6.3,
   Statement 1 (Part 1, lines 940–955; cf. Remark 6.2, lines 960–961).
2. **Mathematical counterexample**:
   Part 1 states that whenever each WCS iterate $I_{kv}^{(N)}, I_{k\phi}^{(N)}$ ($k \ge 1$)
   excludes the global maximizer of $\xi_U$ / $\eta_U$ and global minimizer of $\xi_L$ / $\eta_L$
   on the preceding interval (Eqs. (6.15)–(6.16)), the generic alternating
   auxiliary cobweb map (Eqs. (6.1)–(6.2)) coincides with WCS cobwebbing
   and converges to an alternating $2$-cycle
   $(p_v, q_v), (p_\phi, q_\phi)$ satisfying $q_v = \xi_U(p_v), p_v = \xi_L(q_v)$
   (Eq. (6.11) and its $\phi$-counterpart) that bounds the attracting domain of the
   coupled 2D map $(f, g)$.
   When the envelopes are strictly *increasing* instead of decreasing, this fails even inside
   $\mathcal{R}_1^+ = [7/10, 1] \times [1/5, \pi/3]$: take
   $$f(v, \phi) = \frac{1}{2} v - \frac{1}{10} \phi + \frac{9}{20}, \qquad
     g(v, \phi) = \frac{1}{2} \phi + \frac{11}{100}$$
   on $[7/10, 1] \times [1/5, 1/2] \subseteq \mathcal{R}_1^+$. Then $\xi_L(v) = \frac{1}{2} v +
   \frac{2}{5}$ and $\xi_U(v) = \frac{1}{2} v + \frac{43}{100}$ satisfy strict one-step inward
   trapping and both Eqs. (6.15) and (6.16) at every $k \ge 1$
   ($I_{kv} = [4/5 - \frac{1}{10 \cdot 2^k}, 43/50 + \frac{7}{50 \cdot 2^k}]$), yet:
   - the WCS limit $[p_v, q_v] = [4/5, 43/50]$ violates Eq. (6.11) since
     $\xi_U(4/5) = 83/100 \ne 43/50$ and $\xi_L(43/50) = 83/100 \ne 4/5$;
   - the generic second-iterate map $\xi_L \circ \xi_U$ converges globally to $41/50$ with
     $\xi_U(41/50) = 21/25$, producing $[41/50, 21/25]$, which *excludes* the true interior 2D
     fixed point $(107/125, 11/50) = (0.856, 0.22)$ of $(f, g)$ (as well as the slice fixed point
     $(43/50, 1/5)$).
   Remark 6.2 (line 961) notes the intended sufficient condition that
   $\xi_{U/L}^{(N)}$ and $\eta_{U/L}^{(N)}$ be monotonically decreasing (`AntitoneOn`).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2404_06291.errataPart1MapF_strict_inward_and_disjoint_extrema`,
   `Papers.arxiv_2404_06291.wcsLimit_errataPart1MapF_and_refute_pvqv`, and
   `Papers.arxiv_2404_06291.errataPart1_joint_disproof`
   in `Papers/arxiv-2404.06291/EnvelopeCobweb.lean`.
4. **Sharp amended theorem**:
   - Unconditional consequence of Eqs. (6.15)–(6.16) (strict step-wise inward
     endpoint contraction): `Papers.arxiv_2404_06291.wcsStep_strict_contract_of_disjoint_extrema`
     and `Papers.arxiv_2404_06291.wcsIter_strict_contract_of_disjoint_extrema` in
     `Papers/arxiv-2404.06291/EnvelopeCobweb.lean`.
   - Exact equivalence, $2$-cycle characterization, contraction uniqueness, and uniform 2D
     asymptotic attraction under `AntitoneOn`:
     `Papers.arxiv_2404_06291.wcsIter_succ_eq_of_antitoneOn`,
     `Papers.arxiv_2404_06291.wcsIter_add_two_fst_eq_altCobweb2nd`,
     `Papers.arxiv_2404_06291.wcsLimit_two_cycle_of_antitoneOn`,
     `Papers.arxiv_2404_06291.altCobweb2nd_unique_fixed_and_tendsto`, and
     `Papers.arxiv_2404_06291.wcsLimit_prod_two_cycle_and_attracting_of_antitoneOn` in
     `Papers/arxiv-2404.06291/EnvelopeCobweb.lean` (jointly instantiated on the VI polynomial map
     `(mapF1 (9 / 25), mapG1 (9 / 25))` inside `regionR1PlusFP` in
     `Papers.arxiv_2404_06291.wcsLimit_prod_two_cycle_and_attracting_d36` in
     `Papers/arxiv-2404.06291/GlobalBenchmarks.lean`).

---

### Note 2: Argument Typo $\xi_L^{(N)}(p_v)$ vs. $\xi_L^{(N)}(q_v)$ in Eq. (6.11)

1. **Source location**:
   `SIADS_computer_assisted_global_analysis.tex`, Section 6.3,
   Eq. (6.11), line 896.
2. **Mathematical counterexample**:
   Line 896 writes $v_{k+2} = p_v = f_1(q_v, \phi_0^{\max}) = f_1(f_1(p_v, \phi_0^{\min}),
   \phi_0^{\max}) = \xi_L^{(N)}(p_v)$, substituting $p_v$ instead of $q_v = \xi_U^{(N)}(p_v)$ as
   the argument of $\xi_L^{(N)}$. Whenever $p_v < q_v$, $\xi_L$ is strictly decreasing on
   $[p_v, q_v]$, and $p_v = \xi_L(q_v)$, strict antitonicity gives $p_v = \xi_L(q_v) < \xi_L(p_v)$,
   so $\xi_L(p_v) \ne p_v$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2404_06291.lt_and_ne_self_of_strictAntiOn_eq` in
   `Papers/arxiv-2404.06291/EnvelopeCobweb.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2404_06291.wcsLimit_two_cycle_of_antitoneOn` and
   `Papers.arxiv_2404_06291.wcsLimit_prod_two_cycle_and_attracting_of_antitoneOn` in
   `Papers/arxiv-2404.06291/EnvelopeCobweb.lean`, proving $q_v = \xi_U(p_v)$, $p_v = \xi_L(q_v)$,
   and $(\xi_L \circ \xi_U)(p_v) = p_v$.

---

### Note 3: Omitted Initial Inward-Trapping Hypothesis in Statement 1, Part 2

1. **Source location**:
   `SIADS_computer_assisted_global_analysis.tex`, Section 6.3,
   Statement 1 (Part 2, lines 956–958).
2. **Mathematical counterexample**:
   Part 2 states that if the $k$-th WCS iterate is stationary ($I_{kv}^{(N)} = I_{(k+1)v}^{(N)}$
   and $I_{k\phi}^{(N)} = I_{(k+1)\phi}^{(N)}$), then the stationary intervals determine the bounds
   of an attracting domain inside $\mathcal{R}_1^+$ for the coupled 2D map. Without the one-step
   inward-trapping hypothesis $I_1 \subseteq I_0$ from Section 6.2 Step 1 (Remark 6.1),
   stationarity at $k \ge 1$ does not trap 2D trajectories: for
   $f(v, \phi) = \phi$ and $g(v, \phi) = 2$ on $[0, 1] \times [0, 1]$, one has $I_{1v} = I_{2v} =
   [0, 1]$ and $I_{1\phi} = I_{2\phi} = [2, 2]$, yet for every initial state $p_0 \in [0, 1] \times
   [0, 1]$ and every $m \ge 2$, the $m$-th 2D iterate equals $(2, 2) \notin [0, 1] \times [2, 2]$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2404_06291.errataPart2_stationary_not_attracting` in
   `Papers/arxiv-2404.06291/EnvelopeCobweb.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2404_06291.wcsIter_eq_of_succ_eq`,
   `Papers.arxiv_2404_06291.wcsLimit_eq_wcsIter_of_succ_eq`, and
   `Papers.arxiv_2404_06291.wcsIter_prod_eq_and_mapsTo_of_succ_eq` in
   `Papers/arxiv-2404.06291/EnvelopeCobweb.lean`.

---

### Note 4: Phase-Endpoint Swap in Eq. (6.10) and Algebraic Typos in Supplementary Section III ($\alpha_0, \alpha_3$)

1. **Source location**:
   - `SIADS_computer_assisted_global_analysis.tex`, Section 6.3,
     Eq. (6.10) and lines 886–897.
   - `Supplements_computer_assisted_global_analysis.tex`, Section
     III, Supplement Eq. (S.9) (line 315), $\alpha_0$ (line 335), and $\alpha_3$
     (line 401).
2. **Mathematical counterexample**:
   - **Phase-endpoint order swap**: Eq. (6.9) ($v_{k+2} = \xi_L^{(N)}(\xi_U^{(N)}(v_k))$)
     and Eq. (6.11) ($p_v = f_1(f_1(p_v, \phi_0^{\min}), \phi_0^{\max})$) characterize
     the lower endpoint $p_v$ as the fixed point of $v \mapsto f_1(f_1(v, \phi_0^{\min}),
     \phi_0^{\max})$ because $\xi_U(v) = f_1(v, \phi_0^{\min})$ and $\xi_L(v) = f_1(v,
     \phi_0^{\max})$. However, Eq. (6.10) (main text line 886 and Supplement Eq. (S.9), line 315)
     writes $f_1(f_1(v_k, \phi_0^{\max}), \phi_0^{\min}) = \xi_U^{(N)}(\xi_L^{(N)}(v_k))$ and
     claims (line 891) that its stable root is $p_v$. On any non-degenerate $2$-cycle $p_v < q_v$
     where $v \mapsto f_1(f_1(v, \phi_0^{\max}), \phi_0^{\min})$ has a unique fixed point on the
     interval — including the concrete Case FP polynomial `mapF1 (35 / 100)` on
     $[73/100, 86/100] \times [32/100, 60/100] \subseteq \mathcal{R}_1^+$ — that unique root is
     $q_v$, so $f_1(f_1(p_v, \phi_0^{\max}), \phi_0^{\min}) \ne p_v$.
   - **Supplement $\alpha_0$ and $\alpha_3$ expansion errors**: In the printed expansion of
     $f_1(f_1(v_k, \phi_{\max}), \phi_{\min}) = \sum_{i=0}^9 \alpha_i v_k^i$, $\alpha_0$ (line 335)
     includes a spurious copy-pasted trailing term $+ 3 b_3^2 b_6 b_8 \phi_{\max}^6$ (duplicated
     from $\alpha_1$ on line 356; at $v_k = 0$, $f_1(0, \phi_{\max}) = b_0 + b_1 \phi_{\max} +
     b_3 \phi_{\max}^2$ does not depend on $b_6$), which is nonzero at $d = 35/100,
     \phi_{\max} = 1/2, \phi_{\min} = 1/5$; additionally, $\alpha_3$ (line 401) writes an undefined
     variable $p_1^3$ in place of $\phi_{\max}^3$ in $2 b_5 b_6 b_7 \phi_{\max}^3$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2404_06291.suppPrintedAlpha0_ne_mapF1_comp_zero` and
   `Papers.arxiv_2404_06291.mapF1_comp_swap_ne_of_two_cycle`
   in `Papers/arxiv-2404.06291/AuxiliaryGlobal.lean`, together with the concrete Case FP disproof
   `Papers.arxiv_2404_06291.wcsLimit_mapF1_caseFP_lt_and_swap_ne` in
   `Papers/arxiv-2404.06291/GlobalBenchmarks.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2404_06291.mapF1_comp_eq_sum_secondIterVelCoeff`,
   `Papers.arxiv_2404_06291.secondIterVelCoeff_zero_eq_mapF1_comp_zero`,
   `Papers.arxiv_2404_06291.altCobweb2nd_auxV_mapF1_eq_sum_secondIterVelCoeff` (matching
   $\xi_L \circ \xi_U$ with $(\phi_{\min}, \phi_{\max})$), and
   `Papers.arxiv_2404_06291.auxUpperV_comp_auxLowerV_mapF1_eq_sum_secondIterVelCoeff` (matching
   $\xi_U \circ \xi_L$ with $(\phi_{\max}, \phi_{\min})$) in
   `Papers/arxiv-2404.06291/AuxiliaryGlobal.lean`.

---

### Note 5: Non-Inclusion $\mathcal{R}_1 \not\subseteq \mathcal{R}_1^+$ in Section 6.2

1. **Source location**:
   `SIADS_computer_assisted_global_analysis.tex`, Section 6.2, line
   725 vs. the FP, PD, and CD definitions of $\mathcal{R}_1^+$ (lines 729–733) and
   `SIADS_Appendix.tex`, Appendix A.7, line 186.
2. **Mathematical counterexample**:
   Line 725 states $\mathcal{R}_1^+ \supseteq \mathcal{R}_1$, where $\mathcal{R}_1 = [63/100,
   94/100] \times [15/100, 45/100]$. However, the FP ($[7/10, 1] \times [1/5, \pi/3]$),
   PD ($[65/100, 1] \times [13/100, \pi/3]$), and CD ($[64/100, 1] \times
   [8/100, \pi/3]$) definitions of $\mathcal{R}_1^+$ all raise the lower velocity endpoint strictly
   above $63/100$ (and Case FP also raises the lower phase endpoint from $15/100$ to $1/5$), so
   $(63/100, 3/10) \in \mathcal{R}_1 \setminus \mathcal{R}_1^+$ in all three regimes.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2404_06291.mem_regionR1_and_notMem_regionR1PlusCD`,
   `Papers.arxiv_2404_06291.not_regionR1_subset_regionR1PlusCD`,
   `Papers.arxiv_2404_06291.not_regionR1_subset_regionR1PlusPD`,
   and `Papers.arxiv_2404_06291.not_regionR1_subset_regionR1PlusFP` in
   `Papers/arxiv-2404.06291/GlobalBenchmarks.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2404_06291.regionR1PlusFP_subset_regionR1PlusPD`,
   `Papers.arxiv_2404_06291.regionR1PlusPD_subset_regionR1PlusCD`, and the sharp enclosing
   rectangular hull `Papers.arxiv_2404_06291.regionR1_union_regionR1PlusFP_subset`
   ($\mathcal{R}_1 \cup \mathcal{R}_1^+ \subseteq [63/100, 1] \times [15/100, \pi/3]$) in
   `Papers/arxiv-2404.06291/GlobalBenchmarks.lean`.

## Source & Attribution

- **Title**: *Computer-Assisted Global Analysis for Vibro-Impact Dynamics: A Reduced Smooth Maps Approach*
- **Author(s)**: Lanjing Bao, Rachel Kuske, Daniil Yurchenko, Igor Belykh
- **Copyright**: Copyright © 2024 Lanjing Bao, Rachel Kuske, Daniil Yurchenko, Igor Belykh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06291 (`arXiv:2404.06291v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- **`Papers/arxiv-2404.06291/ImpactModel.lean`** (Sections 2–3, Supplement Section I):
  Dimensional capsule/ball Newton equations (`Papers.arxiv_2404_06291.IsCapsuleMotionOn`,
  `Papers.arxiv_2404_06291.IsBallMotionOn`), instantaneous restitution impact reset
  (`Papers.arxiv_2404_06291.capsuleImpactReset`),
  exact chain-rule non-dimensionalization (`Papers.arxiv_2404_06291.hasDerivAt_dimensionless_relative`,
  `Papers.arxiv_2404_06291.capsuleImpactReset_nondim_iff`), inter-impact ODE integration and IVP uniqueness on
  $[t_j, t_{j+1}]$ (`Papers.arxiv_2404_06291.hasDerivAt_interImpact_on_Icc`, `Papers.arxiv_2404_06291.eq_interImpact_on_Icc`),
  the four consecutive-impact relations ($P_{\mathrm{BB}}, P_{\mathrm{BT}}, P_{\mathrm{TB}},
  P_{\mathrm{TT}}$) and composed return relation $P_{\mathrm{BTB}}$, harmonic-forcing
  quadratic-equals-cosine rearrangements, $2\pi$-reduced impact phase (`Papers.arxiv_2404_06291.impactPhase`),
  diagonal fixed-point slope criteria on `Dynamics.logisticMap` (reused from
  `PaperLib.Dynamics.IntervalMap.TentLogistic`), and unconditional benchmark impact witnesses
  (`Papers.arxiv_2404_06291.exists_isBBImpactStep_vibroBench`, `Papers.arxiv_2404_06291.exists_isBTBReturnStep_vibroBench`).
- **`Papers/arxiv-2404.06291/CompositeMap.lean`** (Sections 4–5, Appendix A, Supplement Section II):
  Diagonal proximity filter and parameter-union monotonicity (`Papers.arxiv_2404_06291.diagonalFilter`,
  `Papers.arxiv_2404_06291.diagonalFilterUnion`), finite-sample $\mathrm{SSE}$, $\mathrm{SST}$, and $R^2$ metrics,
  all five exact rational polynomial approximations $(f_1, g_1), \dots, (f_5, g_5)$
  (`Papers.arxiv_2404_06291.mapF1`..`Papers.arxiv_2404_06291.mapG5`), separability vs. genuine bivariate coupling
  (`Papers.arxiv_2404_06291.IsSeparableMap`), pairwise disjointness of the six state-space regions
  (`Papers.arxiv_2404_06291.pairwiseDisjoint_stateRegions`), the cascading composite return map
  `Papers.arxiv_2404_06291.compositeMap`, and cobweb projection-overlap navigation theorems.
- **`Papers/arxiv-2404.06291/EnvelopeCobweb.lean`** (Section 6 general theory & Statement 1 formalization notes):
  1D upper and lower envelope maps (`Papers.arxiv_2404_06291.auxUpperV`, `Papers.arxiv_2404_06291.auxLowerV`,
  `Papers.arxiv_2404_06291.auxUpperPhi`, `Papers.arxiv_2404_06291.auxLowerPhi`), compact attainment, sandwich bounds, domain
  contraction, Heine–Cantor joint-to-envelope continuity, WCS interval cobwebbing
  (`Papers.arxiv_2404_06291.wcsStep`, `Papers.arxiv_2404_06291.wcsIter`, `Papers.arxiv_2404_06291.wcsLimit`), forward invariance and uniform
  asymptotic 2D trajectory attraction (`Papers.arxiv_2404_06291.mapsTo_Icc_prod_wcsLimit`,
  `Papers.arxiv_2404_06291.exists_forall_mem_Ioo_prod_wcsLimit`), and amended Statement 1 Parts 1–2 together with
  compiling counterexamples for Formalization notes 1–3.
- **`Papers/arxiv-2404.06291/AuxiliaryGlobal.lean`** (Section 6 multi-update hierarchy, auxiliary
  composite map, & Supplement Section III):
  Iterated outer-update contracting box sequence (`Papers.arxiv_2404_06291.auxLimitBox`, `Papers.arxiv_2404_06291.auxUpdateBox`)
  with forward invariance, monotone width decrease, and uniform global asymptotic attraction at
  every update $N \ge 1$ (`Papers.arxiv_2404_06291.exists_forall_mem_Ioo_prod_auxUpdateBox`), the full auxiliary
  composite map (`Papers.arxiv_2404_06291.auxCompositeMap`) and its conservative sandwich over
  `Papers.arxiv_2404_06291.compositeMap`, and the exact closed-form degree-9 second-iterate polynomial
  (`Papers.arxiv_2404_06291.secondIterVelCoeff`, `Papers.arxiv_2404_06291.mapF1_comp_eq_sum_secondIterVelCoeff`) together with
  Note 4 disproofs.
- **`Papers/arxiv-2404.06291/GlobalBenchmarks.lean`** (Section 6.2–6.3 benchmarks & Appendix A.5):
  Expanded candidate domains $\mathcal{R}_1^+$ (`Papers.arxiv_2404_06291.regionR1PlusFP`,
  `Papers.arxiv_2404_06291.regionR1PlusPD`, `Papers.arxiv_2404_06291.regionR1PlusCD`) and Note 5 analysis, repelling
  fixed-point instability of `Papers.arxiv_2404_06291.mapF4` in $\mathcal{R}_4$
  (`Papers.arxiv_2404_06291.existsUnique_fixedPt_mapF4_and_one_lt_abs_deriv`), and unconditional Case FP
  ($d = 35/100$) and joint-antitone ($d = 9/25$) global attraction theorems on `(mapF1, mapG1)`
  inside $\mathcal{R}_1^+$.
