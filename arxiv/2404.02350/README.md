# Thermodynamic Formulation of Vacuum Energy Density (`arXiv:2404.02350v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies in `CCDefined.tex` (`arXiv:2404.02350v1`) are resolved to sharp true statements across the main formalization modules and formally witnessed under standard Lean axioms in `Papers/arxiv_2404_02350/ErrataCounterexamples.lean`.

### Section IV.A: Naive Momentum Cutoff

1. **Eq. `rhoWein`, $D = 2$ (`CCDefined.tex:743`)**: Dropping the subleading $O(1)$ constant $s m^2 / (8 \pi)$ leaves a non-zero $k_c \to \infty$ limit; `Papers.arxiv_2404_02350.naiveCutoffRadial_one_isBigO` proves the sharp $O(k_c^{-2})$ expansion with $+ s m^2 / (8 \pi)$, and `Papers.arxiv_2404_02350.erratum_rhoWein_twoD` refutes convergence to $0$ without it.
2. **Eq. `rhoWein`, $D = 3$ (`CCDefined.tex:745`)**: Dropping the linear divergence $s m^2 k_c / (8 \pi)$ leaves an unbounded remainder as $k_c \to \infty$; `Papers.arxiv_2404_02350.naiveCutoffRadial_two_isBigO` retains it with $O(k_c^{-1})$ remainder, and `Papers.arxiv_2404_02350.erratum_rhoWein_threeD` proves unboundedness without it.
3. **Eq. `rhoWein`, $D = 4$ (`CCDefined.tex:747`)**: Dropping the quadratic divergence $s m^2 k_c^2 / (16 \pi^2)$ (and $O(1)$ constant $s m^4 / (128 \pi^2)$) leaves an unbounded remainder as $k_c \to \infty$; `Papers.arxiv_2404_02350.naiveCutoffRadial_three_isBigO` gives the sharp $O(k_c^{-2})$ expansion, and `Papers.arxiv_2404_02350.erratum_rhoWein_fourD` proves unboundedness without the $k_c^2$ term.

### Section IV.B: Thermal Channel Rescaling, Bessel Asymptotics, and Regularization

4. **Eq. `Free2` rescaling (`CCDefined.tex:770-774`)**: The prose specifies $\mathbf{k} \mapsto 2 \pi \mathbf{k} / \beta$, which introduces an extra factor $(2 \pi)^{-d}$ relative to the printed formula `Free2` (corresponding instead to $\mathbf{k} \mapsto \mathbf{k} / \beta$). `Papers.arxiv_2404_02350.freeEnergyThermal_eq_radial` formalizes the exact identity using $\mathbf{k} \mapsto \mathbf{k} / \beta$, while `Papers.arxiv_2404_02350.erratum_freeEnergyThermal_rescaling` proves the $(2 \pi)^{-d}$ discrepancy under the literal $2 \pi \mathbf{k} / \beta$ substitution.
5. **Eq. `Koasym` remainder (`CCDefined.tex:827`)**: The printed remainder for $K_0(n r) + \log(n r / 2) + \gamma_E$ is written as $O(r^2)$, whereas the subleading series contains $(n r)^2 \log(n r) / 4$. `Papers.arxiv_2404_02350.besselK_zero_small_isBigO` establishes the true $O(r)$ remainder (via `Papers.arxiv_2404_02350.expIntegralE1_sub_besselK_zero_le`), and `Papers.arxiv_2404_02350.erratum_besselK_zero_not_isBigO_sq` refutes an $O(r^2)$ remainder for every $n \ge 1$.
6. **Eq. `sumn4` for fermions (`CCDefined.tex:845`)**: For $s = -1$, zeta regularization of $\sum_{n=1}^\infty (-1)^{n+1} \log n$ is assigned $-s \zeta'(0) = -\frac{1}{2} \log(2 \pi)$, whereas analytic continuation via Dirichlet $\eta$ gives $-\eta'(0) = \frac{1}{2} \log(2 / \pi)$ (differing by $-\log 2$). Witnessed in `Papers.arxiv_2404_02350.erratum_sumn4_fermion`.
7. **Eq. `cofr`, $D = 2$ bosons (`CCDefined.tex:851`)**: For $s = 1$, $c_2(1, r)$ contains the linear term $-3 r / \pi$ (which cancels the $D = 2$ thermal zero-mode non-analyticity, as noted in Footnote 1 regarding Mussardo's formula). Proved in `Papers.arxiv_2404_02350.cBessel_two_boson_eq` and `Papers.arxiv_2404_02350.cBessel_two_boson_isBigO`; omission of $-3 r / \pi$ at $O(r^4)$ is shown not to hold as stated by `Papers.arxiv_2404_02350.erratum_cofr_boson_missing_linear`.
8. **Eq. `cofr`, $D = 2$ fermions (`CCDefined.tex:851`)**: Because of the Dirichlet $\eta$ derivative shift (`sumn4`), the $s = -1$ logarithm in $D = 2$ is $\log(\pi / r)$ rather than $\log(4 \pi / r)$. Proved in `Papers.arxiv_2404_02350.cBessel_two_fermion_isBigO` and witnessed by `Papers.arxiv_2404_02350.erratum_cofr_fermion_log`.
9. **Eq. `rhovac2D`, $D = 2$ fermions (`CCDefined.tex:857`)**: Consequently, for $s = -1$, $\rho_{\mathrm{vac}}$ carries $\log(\pi / r)$ rather than $\log(4 \pi / r)$. Proved in `Papers.arxiv_2404_02350.rhovac_two_fermion_eq` and witnessed by `Papers.arxiv_2404_02350.erratum_rhovac2D_fermion`.
10. **Eq. `sumn2` (`CCDefined.tex:895`)**: At $s = -1$, the expression assigns $\log(1 - s) \doteq 1 / 4$, whereas $\log(1 - (-1)) = \log 2 \ne 1 / 4$. Witnessed by `Papers.arxiv_2404_02350.erratum_sumn2_log_two`.
11. **Eq. `3D2`, $D = 3$ bosons (`CCDefined.tex:900`)**: For $s = 1$, the polylogarithm expansion produces a logarithmic quadratic term $(r^2 / (2 \zeta(3))) \log r$ and quadratic coefficient $-r^2 / (4 \zeta(3))$ rather than $+r^2 / (8 \zeta(3))$ (a discrepancy of $-3 r^2 / (8 \zeta(3))$). Proved in `Papers.arxiv_2404_02350.cBessel_three_boson_isBigO` and refuted without those terms by `Papers.arxiv_2404_02350.erratum_3D2_boson`.
12. **Eq. `3D2`, $D = 3$ fermions (`CCDefined.tex:900`)**: For $s = -1$, the quadratic term is $-(\log 2) r^2 / (2 \zeta(3))$ rather than $-r^2 / (8 \zeta(3))$ (inherited from eq. `sumn2`). Proved in `Papers.arxiv_2404_02350.cBessel_three_fermion_isBigO` and refuted by `Papers.arxiv_2404_02350.erratum_3D2_fermion`.
13. **Eq. `c4D2`, $D = 4$ bosons (`CCDefined.tex:933`)**: Integrating the $D = 2$ linear term $-3 r / \pi$ via $\partial_r c_4 \propto -r c_2$ generates a cubic term $+15 r^3 / (2 \pi^3)$ for $s = 1$. Proved in `Papers.arxiv_2404_02350.cBessel_four_boson_isBigO` and refuted without the cubic term by `Papers.arxiv_2404_02350.erratum_c4D2_boson_missing_cubic`.
14. **Eq. `c4D2`, $D = 4$ fermions (`CCDefined.tex:933`)**: For $s = -1$, integrating the $D = 2$ fermionic logarithm gives $\log(\pi / r)$ rather than $\log(4 \pi / r)$. Proved in `Papers.arxiv_2404_02350.cBessel_four_fermion_isBigO` and witnessed by `Papers.arxiv_2404_02350.erratum_c4D2_fermion_log`.
15. **Eq. `rhovac4D`, $D = 4$ fermions (`CCDefined.tex:939`)**: Consequently, for $s = -1$, $\rho_{\mathrm{vac}}$ carries $\log(\pi / r)$ rather than $\log(4 \pi / r)$. Proved in `Papers.arxiv_2404_02350.rhovac_four_fermion_eq` and witnessed by `Papers.arxiv_2404_02350.erratum_rhovac4D_fermion`.

### Section IV.C: Spatially Compactified Modularity

16. **Eq. `D2Boson3` coefficient (`CCDefined.tex:1023`)**: Because $\zeta(-1) = -1/12$, $( \pi / \beta^2 ) (2 \zeta(-1)) = -\pi / (6 \beta^2)$ rather than $-\pi / (12 \beta^2)$. Used in `Papers.arxiv_2404_02350.spcTwoBoson_zetaReg_eq` and witnessed by `Papers.arxiv_2404_02350.erratum_D2Boson3_coeff`.
17. **Eq. `D2Boson4` sign (`CCDefined.tex:1031`)**: The integral expression prints an overall minus sign before the continuum integral (`- 2π / β^2 ∫_0^{N_c} ...`), whereas `D2Boson5` (`CCDefined.tex:1036`) and the subtraction $\mathcal{F}_{\mathrm{sum}} - \mathcal{F}_{\mathrm{int}}$ use the positive integral. Witnessed by `Papers.arxiv_2404_02350.erratum_D2Boson4_sign`.
18. **Eq. `fermion1` Hurwitz pole shift (`CCDefined.tex:1066`)**: Analytic continuation of $2 \zeta(s, 1/2) = 2 (2^s - 1) \zeta(s)$ shifts the $s = 1$ pole by $+4 \log 2$ relative to $2 \zeta(1)$, producing the fermionic $\log(\pi / r)$ argument upon cutoff cancellation. Proved in `Papers.arxiv_2404_02350.hurwitzZeta_half_one_eq` and `Papers.arxiv_2404_02350.tendsto_sum_inv_nat_add_half_sub_log`, and witnessed by `Papers.arxiv_2404_02350.erratum_fermion1_hurwitz`.
19. **Eq. `4Dc` zero mode (`CCDefined.tex:1089`)**: In expanding eq. `4Db` for small $r$, the $n = 0$ Matsubara mode contributes $-r^2 / (4 \pi \beta^4)$ to $\partial_r \mathcal{F}_{\mathrm{sum}}$ (integrating to $-r^3 / (12 \pi \beta^4)$ in $\mathcal{F}_{\mathrm{sum}}(r)$, matching the $c_4(1, r)$ cubic term $+15 r^3 / (2 \pi^3)$). Accounted for in `Papers.arxiv_2404_02350.spcFourBoson_matching_eq` and witnessed by `Papers.arxiv_2404_02350.erratum_4Dc_zero_mode`.

### Sections V.C–VI: Affine Toda Weak-Coupling Expansion and Lattice QCD Text

20. **Eq. `shGasym` signs (`CCDefined.tex:1390`)**: For $N = 1$ (sinh-Gordon), the printed small-$b$ expansion has reversed signs on the $O(1)$, $O(b^2)$, $O(b^4)$, and $O(b^6)$ terms in parentheses. `Papers.arxiv_2404_02350.rhovacToda_one_taylor` proves the sharp $O(b^8)$ expansion with $+1 / (8 \pi) + \pi b^2 / 48 - \pi b^4 / 48 + (60 + 7 \pi^2) \pi b^6 / 2880$, while `Papers.arxiv_2404_02350.erratum_shGasym_signs` and `Papers.arxiv_2404_02350.erratum_shGasym_signs_quartic` refute the printed signs.
21. **Section VI prose vs. eq. `cQCDfit` (`CCDefined.tex:1475` vs. `CCDefined.tex:1472`)**: The prose states $c_{\mathrm{uv}} \approx 41.72$ when referring to the constant term $42.72$ of eq. `cQCDfit`. Formalized with $42.72$ in `Papers.arxiv_2404_02350.cQCDFit` and witnessed by `Papers.arxiv_2404_02350.erratum_cQCDfit_prose_mismatch`.

## Source & Attribution

- **Title**: *Thermodynamic formulation of vacuum energy density in flat spacetime and potential implications for the cosmological constant*
- **Author(s)**: André LeClair
- **Copyright**: Copyright © 2024 André LeClair (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02350 (`arXiv:2404.02350v1`); JHEP 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This package formalizes all mathematical definitions, constructions, identities, asymptotic expansions, and theorems across Sections II–VI of `CCDefined.tex` (`arXiv:2404.02350v1`, compiled through `\end{document}`), inside `namespace Papers.arxiv_2404_02350`:

- **Axioms**: Every declaration across all 13 modules is proved with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conjecture axioms.
- **Discrepancies & repairs**: Minor typographical, sign, and regularization-detail discrepancies present in `arXiv:2404.02350v1` (`CCDefined.tex`) are amended to their sharp true statements in the corresponding mathematical modules and accompanied by explicit counterexample/discrepancy theorems in `Papers/arxiv_2404_02350/ErrataCounterexamples.lean` and detailed in `## Formalization Notes`.
- **Figures and narrative sections**:
  - `LRchannel.pdf` (cylinder geometry in $D = d + 1$ dimensions) is modeled via `EuclideanSpace ℝ (Fin d)` transverse momentum and thermal/spatially compactified circle period $\beta$.
  - `SGoscillations.pdf`, `Todavac.pdf`, `QCD.pdf`, and `cOfrQCD.pdf` depict numerical curves for `rhovacSineGordon`, `rhovacToda` ($N = 1$), and the Bazavov et al. lattice QCD data / polynomial fit; the formalization captures all analytical equations and bounds (`cuvQCD`, `cQCDFit`, `rhovacQCD`, `rhovacQCD_neg`, `rhovacQCD_bounds`).
  - Qualitative cosmological remarks in Section II, Conclusions, and Acknowledgements contain no additional theorem statements beyond the formalized identities and thermodynamic equations.

## Module Architecture

| Module | Sections / Topics Covered |
|:--- |:--- |
| `Papers/arxiv_2404_02350.lean` | Top-level module re-exporting the full formalization |
| `Papers/arxiv_2404_02350/Thermodynamics.lean` | Sections II–III: $\rho_\Lambda$, thermodynamic $\rho, p, S$, $\chi(z)$, scaling function $c(r)$, c-theorem, Properties 2–4, SUSY / fractional SUSY, CAR matrix witness, Einstein shift, $\Omega_d$ |
| `Papers/arxiv_2404_02350/NaiveCutoff.lean` | Section IV.A: naive momentum cutoff integral, Pfaff/Gauss $_2F_1$ formula, sharp large-$k_c$ asymptotics in $D = 2, 3, 4$, and $D = 3$ finite-term sign comparison |
| `Papers/arxiv_2404_02350/ThermalChannel.lean` | Section IV.B (general $D$): thermal free energy, radial reduction, $c_D(s, r)$ modified Bessel series, UV limit $c_{\mathrm{uv}}$, dimensional recursion, and monotonicity $c'(r) < 0$ |
| `Papers/arxiv_2404_02350/ThermalChannelThreeD.lean` | Section IV.B ($D = 3$): polylogarithm formula, sharp $O(r^4)$ bosonic and fermionic asymptotics, $\rho_{\mathrm{vac}} = s m^3 / (12 \pi)$, Bose-Fermi and cutoff sign flips, $\eta$ identities |
| `Papers/arxiv_2404_02350/HeatKernel.lean` | Section IV.B: Schwinger heat-kernel representation, $K_0$ vs. $E_1$ bounds, and $\zeta(0), \zeta'(0), \eta(0), \eta'(0)$ analytic continuation formulas |
| `Papers/arxiv_2404_02350/SchlomilchTwoD.lean` | Section IV.B: Poisson theta summation, exact all-$r$ Schlömilch series for $K_0$, and the $D = 2$ fermionic-to-bosonic reflection relation |
| `Papers/arxiv_2404_02350/ThermalAsymptotics.lean` | Section IV.B ($D = 2, 4$): exact $D = 2$ series, sharp $O(r^4)$ and $O(r^6)$ small-$r$ asymptotics, $\rho_{\mathrm{vac}}$ in $D = 2, 4$, and $k_c \mapsto 2 / \beta$ Remark comparisons |
| `Papers/arxiv_2404_02350/HeatKernelModularity.lean` | Section IV.C: all-$D$ heat-kernel modularity via $\chi(z) = \chi(1 - z)$ and complete $D = 2$ bosonic SpC modularity convergence |
| `Papers/arxiv_2404_02350/Modularity.lean` | Section IV.C: Hurwitz zeta duplication, complete $D = 2$ fermionic SpC modularity convergence, and single-mode $D = 4$ bosonic reduction |
| `Papers/arxiv_2404_02350/ModularityFourD.lean` | Section IV.C: full $D = 4$ bosonic SpC mode sum, continuum integral asymptotics, all-$r$ convergence to `freeEnergyThermal 3 1 m β`, and small-$r$ modularity matching |
| `Papers/arxiv_2404_02350/Integrable2D.lean` | Sections V.A–B, VI: diagonal TBA exact formula, sine-Gordon/Thirring coupling, reflectionless formulas, $O(\hat{\beta}^8)$ expansion, SUSY zeros and resonance poles, and 4D lattice QCD fit and bounds |
| `Papers/arxiv_2404_02350/AffineToda.lean` | Section V.C: Euclidean $A_N$ root system and Cartan matrix, Toda potential and mass eigenmodes, $S_{11}$, TBA $\rho_{\mathrm{vac}}$, $b \mapsto b^{-1}$ duality, phase-transition extremum at $b = 1$, semiclassical match, and sharp $N = 1$ sinh-Gordon $O(b^8)$ expansion |
| `Papers/arxiv_2404_02350/ErrataCounterexamples.lean` | Standard-Lean-axioms counterexample and discrepancy witnesses for the `CCDefined.tex` items listed in `## Formalization Notes` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2404_02350
lake exe axioms --module Papers.arxiv_2404_02350
```
