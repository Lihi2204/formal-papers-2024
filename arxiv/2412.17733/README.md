# Periodic Traveling Waves in Dimer Fermi–Pasta–Ulam–Tsingou Lattices Without Symmetry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Timothy E. Faver, Hermen Jan Hupkes, and J. Douglas Wright, *Small-Amplitude Periodic Traveling Waves in Dimer Fermi--Pasta--Ulam--Tsingou Lattices Without Symmetry* (`arXiv:2412.17733v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `position.tex` of Timothy E. Faver, Hermen Jan Hupkes, and J. Douglas Wright, *Small-Amplitude Periodic Traveling Waves in Dimer Fermi--Pasta--Ulam--Tsingou Lattices Without Symmetry* (`arXiv:2412.17733v1`). Under the standing hypotheses of the paper, the following five statements or hypotheses in `arXiv:2412.17733v1` require correction; each entry cites the compiled location, provides a compiling counterexample in Lean 4 under all standing assumptions, and points to the proved amended form.

### 1. Missing absolute value in the critical-frequency bounds (`thm: eigenvalues` (iii))

- **Compiled location**: `position.tex:472–477`, Theorem `\ref{thm: eigenvalues}` (iii), `\eqref{eqn: omegac-ineq}`:
  $$\frac{\sqrt{\tilde{\lambda}_+(\pi/2)}}{c} \le \omega_c \le \frac{\sqrt{(1+\kappa)(1+w)}}{c}.$$
- **Note**: Part (ii) only assumes $|c| > c_{\star}$ and establishes $\omega_c > 0$. When $c < -c_{\star}$ is negative, both printed bounds in `\eqref{eqn: omegac-ineq}` are negative while $\omega_c > 0$, so the upper inequality fails.
- **Counterexample (`ErrataCounterexamples.lean`)**: `exists_criticalFreq_counterexample_neg_speed` and `criticalFreq_neg_speed_violates_printed_bounds` exhibit the admissible dimer parameters $\kappa = 2$, $w = 1$, $c = -2 < -c_{\star}$, where a positive critical frequency $\omega_c > 0$ exists while $\mathrm{printedOmegaUpper}\; 2\; 1\; (-2) < 0 < \omega_c$.
- **Formalization**: Replacing $c$ by $|c|$ in both denominators gives the true bounds valid for all $\kappa, w > 0$ and $c \neq 0$, proved in `criticalFreq_abs_bounds` (`ErrataCounterexamples.lean`) as well as `criticalFreq_ge` and `criticalFreq_le` (`LinearAnalysis.lean`).

### 2. formula for the eigenfunction normalization `\Nu_c` (`cor: eigenfunctions`)

- **Compiled location**: `position.tex:492–534`, Corollary `\ref{cor: eigenfunctions}`, `\eqref{eqn: Nu-c}`:
  $$\Nu_c := \sqrt{2}\left(\big[(1-\kappa)^2 + 4\kappa\cos(\omega_c)\big]^2 + \left[\frac{(1+\kappa)(1-w)+\tilde{\rho}(\omega_c)}{2}\right]^2\right)^{1/2}.$$
- **Note**: Three algebraic errors occur inside `\eqref{eqn: Nu-c}` relative to the stated eigenvectors $\nub_1^c, \nub_2^c$ in `\eqref{eqn: nub1}`–`\eqref{eqn: nub2}`: (a) $\cos(\omega_c)$ appears in place of $\cos^2(\omega_c)$ in $|e^{i\omega_c} + \kappa e^{-i\omega_c}|^2 = (1-\kappa)^2 + 4\kappa\cos^2(\omega_c)$; (b) the second bracket has $+\tilde{\rho}(\omega_c)$ instead of $-\tilde{\rho}(\omega_c)$ (since $1 + \kappa - c^2\omega_c^2 = 1 + \kappa - \tilde{\lambda}_+(\omega_c) = \frac{(1+\kappa)(1-w) - \tilde{\rho}(\omega_c)}{2}$); and (c) the outer power is written without squaring inside the first term vs. the Euclidean norm of $\mu_c$. Because of (a) and (b), `\eqref{eqn: Nu-c}` can vanish identically even for admissible mass dimers.
- **Counterexample (`ErrataCounterexamples.lean`)**: `printedNu_counterexample` verifies that at the admissible mass-dimer parameters $\kappa = 1$, $w = 2 > 1$, $c = 4/\pi > c_{\star} = 2/\sqrt{3}$, the critical frequency is $\omega_c = \pi/2$, where `printedNu 1 2 (π / 2) = 0` and the printed vectors `printedNu1` and `printedNu2` collapse to $0$ (norm $0 \neq 1$).
- **Formalization**: Setting $\Nu_c := \sqrt{2}\,|\mu_c|_2 = \sqrt{2}\,\big((1-\kappa)^2 + 4\kappa\cos^2(\omega_c) + (1+\kappa-c^2\omega_c^2)^2\big)^{1/2}$ guarantees $\Nu_c > 0$ unconditionally for all $\kappa, w > 0$, $\kappa > 1 \lor w > 1$, $|c| > c_{\star}$ (`repairedNu_pos` in `ErrataCounterexamples.lean`, `Nu_c_pos` in `LinearAnalysisProofs.lean`) and yields unit $L_{\per}^2(\R^2)$ norm and exact orthonormality (`repairedNu1_norm_sq`, `repairedNu2_norm_sq`, `orthonormal_nubBasis`).

### 3. Symmetry-adapted eigenfunctions: mass-dimer parity, `\Scal \nub_-^c = \nub_-^c`, and signed transversality (`lem: nub-pm` and §5.3.1)

- **Compiled locations**:
  - `position.tex:2166–2167` (§5.3.1): claims $\Scal_{\Mb}\nub_1^c = \nub_1^c$ and $\Scal_{\Mb}\nub_2^c = \nub_2^c$ for $\kappa = 1$, $\Scal_{\Mb}\phib = -R\phib$, placing the mass dimer in Case 1 of Lemma `\ref{lem: nub-pm}`.
  - `position.tex:1874`, Lemma `\ref{lem: nub-pm}` (i): claims $\Scal\nub_+^c = \nub_+^c$ and $\Scal\nub_-^c = \nub_-^c$.
  - `position.tex:1882`, Lemma `\ref{lem: nub-pm}` (iii): claims $\inf_{|c| > c_{\star}} \ip{\L_c'[\omega_c]\nub_+^c}{\nub_+^c} > 0$ (without absolute value).
- **Discrepancies**:
  1. When $\kappa = 1$, $\nub_1^c(x) = \frac{2\cos(x)}{\Nu_c}(2\cos\omega_c, 2-c^2\omega_c^2)^\top$ is even in $x$, so $R\nub_1^c = \nub_1^c$ and hence $\Scal_{\Mb}\nub_1^c = -\nub_1^c$, whereas $\nub_2^c(x)$ is odd in $x$, so $\Scal_{\Mb}\nub_2^c = +\nub_2^c$. Thus the mass dimer belongs to Case 2 of `lem: nub-pm` ($\nub_+^c = \nub_2^c$, $\nub_-^c = \nub_1^c$), not Case 1.
  2. In all three cases of `lem: nub-pm` (using the paper's own calculation at `position.tex:1985, 2003`), $\nub_-^c$ is **antisymmetric**: $\Scal\nub_-^c = -\nub_-^c$, not $\Scal\nub_-^c = \nub_-^c$.
  3. Under the paper's inner product and sign convention for $\L_c[\omega]$, $\ip{\L_c'[\omega_c]\nub_+^c}{\nub_+^c} = \ip{\L_c'[\omega_c]\nub_1^c}{\nub_1^c} < 0$ is strictly negative for all $|c| > c_{\star}$.
- **Counterexample (`ErrataCounterexamples.lean`)**: `exists_massDimer_criticalFreq` and `massDimer_errata_counterexample` exhibit the genuine smooth polynomial mass dimer $V_1 = V_2 = r^2/2 + r^3/3$, $\kappa = 1$, $m = 1/2$, $c = 2 > c_{\star}$, proving `S_M ν₁^c = -ν₁^c ≠ ν₁^c`, `S_M ν₂^c = ν₂^c`, and `⟪L_c'[ω_c] ν₂^c, ν₂^c⟫ < 0`.
- **Adjusted formulations (`ErrataCounterexamples.lean`, `LinearAnalysisProofs.lean`, `Symmetry.lean`, `ConcreteSymmetries.lean`)**:
  - `repaired_nub_minus_parity` and `lem_nub_pm_sym` establish $\Scal\nub_+^c = \nub_+^c$ and $\Scal\nub_-^c = -\nub_-^c$;
  - `massDimerSym_nub1` and `massDimerSym_nub2` prove $\Scal_{\Mb}\nub_1^c = -\nub_1^c$ and $\Scal_{\Mb}\nub_2^c = \nub_2^c$;
  - `inner_linLPrime_nub1_self_lt_zero`, `sInf_abs_inner_linLPrime_nub1_pos`, and `lem_nub_pm_transv` prove $\ip{\L_c'[\omega_c]\nub_+^c}{\nub_+^c} < 0$ and $\inf_{|c|>c_\star} |\ip{\L_c'[\omega_c]\nub_+^c}{\nub_+^c}| > 0$.

### 4. Mutual inconsistency of abstract quantitative symmetry hypothesis `\ref{hypo: miracle}` (`thm: quant` (viii))

- **Compiled location**: `position.tex:2427–2444`, Theorem `\ref{thm: quant}` Hypothesis (viii) (`\ref{hypo: miracle}`): requires $\ip{\Phib_\ep(\phib,\omega)}{\T_\ep\phib} = 0$ together with $\T_\ep \nub^\ep = \mub_1^\ep$, $\T_\ep \mub_1^\ep = \pm \tau_\ep \mub_2^\ep$, and $\T_\ep \mub_2^\ep = \mp \tau_\ep \mub_1^\ep$ ($\tau_\ep \neq 0$) whenever $\mub_2^\ep \neq 0$.
- **Note**: Substituting $\phib = t\nub^\ep$ ($t \neq 0$) into $\ip{\Phib_\ep(\phib,\omega)}{\T_\ep\phib} = 0$, dividing by $t$, letting $t \to 0$, and differentiating in $\omega$ at $\omega_\ep$ forces $\ip{D_{\phib\omega}^2\Phib_\ep(0,\omega_\ep)\nub^\ep}{\T_\ep\nub^\ep} = 0$. Combining this with $\T_\ep\nub^\ep = \mub_1^\ep$ directly contradicts uniform transversality (iv), $\inf_\ep |\ip{D_{\phib\omega}^2\Phib_\ep(0,\omega_\ep)\nub^\ep}{\mub_1^\ep}| > 0$. Moreover, in the FPUT dimer application (`lem: deriv ortho`), the operator $\T_\ep = \partial_x$ satisfies $\partial_x\nub_1^c = -\nub_2^c$ (`mub_2`), not $\nub_1^c$ (`mub_1`). (Relatedly, `position.tex:2693` writes $\nub_2^\ep := \nub_1^{\cep}$ in place of $\nub_2^{\cep}$.)
- **Counterexample (`ErrataCounterexamples.lean`)**: `thmQuant_hyp_viii_inconsistent` proves `False` for any spaces and maps satisfying (i), (ii), (iv), and the printed (viii); `dimerFPUT_violates_printed_hyp_viii` confirms $\partial_x\nub_1^c = -\nub_2^c \neq \nub_1^c$ on the dimer eigenfunctions.
- **Adjusted formulation (`Quantitative.lean`, `QuantitativeBifurcationTheorems.lean`, `QuantitativeSemilinear.lean`)**: The amended Hypothesis (viii) requires $\T_\ep\nub^\ep = \sigma\tau_\ep \mub_2^\ep$, $\T_\ep\mub_1^\ep = \sigma\tau_\ep \mub_2^\ep$, and $\T_\ep\mub_2^\ep = -\sigma\tau_\ep \mub_1^\ep$ ($\sigma \in \{1,-1\}$, $\tau_\ep \neq 0$), along with skew-symmetry against $\mub_1^\ep, \mub_2^\ep$. This yields $\ip{D_{\phib\omega}^2\Phib_\ep(0,\omega_\ep)\nub^\ep}{\mub_2^\ep} = 0$ (`inner_quantLinDeriv_mu2_eq_zero`) rather than contradicting (iv), and cancels the second cokernel equation (`quant_fixedPoint_solves_Phib`).

### 5. Missing hypotheses for an $r$-independent amplitude threshold $a_{\star} > 0$ in `thm: quant`

- **Compiled location**: `position.tex:2333–2459`, Theorem `\ref{thm: quant}` and Step 6 (`position.tex:2624–2673`).
- **Note**: Hypotheses (i)–(viii) of Theorem `\ref{thm: quant}` allow the coercivity constants $C_r$ in (v) and the mapping/Lipschitz constants in (vii) to depend arbitrarily on $r \ge 0$. In Step 6, the proof bootstraps the base $X^\rho$ branch via `(v)` and `(vi)` using only the base $r$-level equation; however, for a general nonlinear operator whose $X^{r+\rho} \times X^{r+\rho} \to X^r$ constants grow unboundedly with $r$, the resulting amplitude radius shrinking step-by-step with $r$ can shrink to $0$ as $r \to \infty$, so no single $a_{\star} > 0$ suffices uniformly for all $r \ge 0$.
- **Counterexample (`ErrataQuantitative.lean`)**: `quantPhi` on the Hilbert scale `{CircleRealSobolev r}_{r ≥ 0}` ($\rho = 2$, $1$-dimensional kernel $\mub_2 = 0$) satisfies every hypothesis `(i)`–`(viii)` of `thm: quant` for all $r \ge 0$ (`quantPhi_satisfies_thmQuant_hypotheses`) and admits a genuine $H^2$ solution branch for $|a| < 1/4$ (`quantPhi_exists_H2_branch`), yet `thmQuant_no_uniform_amplitude_bound` proves that for every $a_{\star} > 0$ there exist $a \in (0, a_{\star})$ and $r \ge 2$ such that no solution of the bifurcating form lies in `CircleRealSobolev r`.
- **Adjusted formulations (`QuantitativeBifurcationTheorems.lean`, `QuantitativeSemilinear.lean`, `QuantitativeDimerFput.lean`)**:
  1. Retaining the exact stated hypotheses `(i)`–`(viii)` up to level $n$ yields an $n$-dependent threshold $a_n > 0$ (`thm_quant_per_r`).
  2. Assuming an additional zero-derivative-loss factored elliptic/semilinear decomposition $L_{\mathrm{step}}(k, \varepsilon, \omega) u = G_k(\varepsilon, u, \xi, a)$ in which each $G_k$ acts continuously on $X^{\mathrm{scaleLevel}\,k\,\rho}$ with uniform-in-$\varepsilon$ step bootstrapping yields a genuine $r$-independent threshold $a_{\star} > 0$ for all $r \ge 0$ (`thm_quant_semilinear`), which is verified for the dimer FPUT operator `Phib` via `FactoredBootstrap.lean` in `thm_quant_dimer_fput`.

## Source & Attribution

- **Title**: *Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou lattices*
- **Author(s)**: Timothy E. Faver, Hermen Jan Hupkes, J. Douglas Wright
- **Copyright**: Copyright © 2024 Timothy E. Faver, Hermen Jan Hupkes, J. Douglas Wright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17733 (`arXiv:2412.17733v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2412.17733v1` (`position.tex`, lines 1–3713) are formalized in `Papers/arxiv_2412_17733/`, including all **four proofs** of `thm: main`:
  1. **Proof 1 (Lyapunov–Schmidt + gradient formulation, §3)**: `thm_main_via_lyapunovSchmidt` (`LyapunovSchmidt.lean`).
  2. **Proof 2 (Lyapunov center / augmented dissipation parameter, §4)**: `thm_main_via_lyapunovCenter` (`LyapunovCenter.lean`).
  3. **Proof 3 (Symmetric bifurcation, §5)**: `thm_main_via_symmetry` (`SymmetricBifurcation.lean`), instantiated concretely on mass dimers (`massDimerSym`) and spring dimers (`springDimerSym`) in `ConcreteSymmetries.lean` and `LongWave.lean`.
  4. **Proof 4 (Abstract quantitative Hilbert-scale bifurcation, §6.1–6.2)**: `thm_quant_semilinear` (`QuantitativeSemilinear.lean`), `thm_quant_dimer_fput` (`QuantitativeDimerFput.lean`), `thm_main_via_quantitative`, and the §6.2 long-wave family `thm_long_wave_solutions` (`LongWave.lean`).
- **Formalization notes**: Five mathematical discrepancies in `arXiv:2412.17733v1` are documented with compiling counterexamples and proved adjusted formulations in `## Formalization Notes` (`ErrataCounterexamples.lean`, `ErrataQuantitative.lean`): (1) missing `|c|` in `\eqref{eqn: omegac-ineq}`, (2) vanishing printed formula `\eqref{eqn: Nu-c}` for `\Nu_c`, (3) mass-dimer parity of `ν₁^c, ν₂^c`, antisymmetry `S ν_-^c = -ν_-^c`, and strict negativity `⟨L_c'[ω_c] ν_+^c, ν_+^c⟩ < 0` in `lem: nub-pm`, (4) inconsistency of `thm: quant` Hypothesis `(viii)` with transversality `(iv)`, and (5) necessity of semilinear factored zero-derivative-loss bootstrapping for an `r`-independent amplitude bound `a_⋆ > 0` in `thm: quant`.

## Module Map

| Module | Coverage in `arXiv:2412.17733v1` | Key Declarations |
|:--- |:--- |:--- |
| `SobolevPair.lean` | App. A (`app: per sob space`, `app: shift operator calculus`) | `SobolevPair`, `pairInclusion`, `pairDeriv`, `pairSecondDeriv`, `pairShift`, `pairReflect`, `pairConstMode`, `pairRealMode` |
| `LinearAnalysis.lean` | §2, App. B.1–B.2 (`thm: eigenvalues`, `cor: eigenfunctions`) | `speedOfSound`, `eigvalPlus`, `eigvalMinus`, `criticalFreq`, `linD`, `linL`, `linLPrime`, `Nu_c`, `nub0`, `nub1`, `nub2`, `nub0_orthonormal_nub1_nub2` |
| `LinearAnalysisProofs.lean` | §2, §4, App. B.1–B.2 (`cor: eigenfunctions`, `cor: transversality`, `lem: other transverse`) | `Nu_c_pos`, `ker_linL_eq_span`, `ker_adjoint_linL_eq_span`, `inner_linLPrime_nub1_self_lt_zero`, `sInf_abs_inner_linLPrime_nub1_pos`, `inner_linLPrime_nub1_nub2_eq_zero` |
| `FunctionSpaces.lean` | §2 (`cor: coercive`), §3.2 (`lem: Pi partial commute`), App. B.3 | `coercive_estimate`, `linL_bootstrapping`, `XScale`, `YSpace`, `XSpace`, `ZcSpace`, `projPi`, `XcInfty`, `YcInfty`, `linLEquiv` |
| `GradientFormulation.lean` | §1 (`eqn: eqn of motion`, `eqn: position tw system`), §3.1 (`thm: G`) | `IsDimerLatticeSolution`, `IsPositionTravelingWave`, `travelingWaveAnsatz`, `DeltaPlus`, `DeltaMinus`, `Phib`, `PhibFDerivFst` |
| `GradientProperties.lean` | §3.1 (`thm: G`, `cor: shift`, `cor: trans invar`), §3.2 (`lem: Phib regularity`), §4 (`lem: deriv ortho`) | `kineticEnergyT`, `potentialEnergyP`, `actionFunctionalG`, `hasFDerivAt_actionFunctionalG_fst`, `Phib_pairShift`, `Phib_add_smul_nub0`, `inner_Phib_nub0_eq_zero`, `contDiff_Phib`, `firstIntegralJ`, `inner_Phib_pairDeriv_eq_zero_via_firstIntegral` |
| `LyapunovSchmidt.lean` | §3.3 (`lem: Psib`), §3.4 (Proof 1 of `thm: main`), §3.5 (`lem: soln structure 1`, `2`) | `FcInfty`, `Psib`, `lem_Psib`, `Hc`, `Ω_c`, `thm_main_via_lyapunovSchmidt`, `lem_soln_structure_1`, `lem_soln_structure_2` |
| `LyapunovCenterReduction.lean` | §4 (`sec: LC`, App. B.5.2) | `gamma_eq_zero_of_dissipative_via_firstIntegral`, `FcInftyLC`, `PsibLC`, `Fc0LC`, `HcLC`, `Ω_cLC`, `Γ_c_eq_zero_eventually` |
| `LyapunovCenter.lean` | §4 (`sec: LC`, Proof 2 of `thm: main`) | `thm_main_via_lyapunovCenter` |
| `Symmetry.lean` | §5.1–5.2 (`defn: S`, `lem: Scal`, repaired `lem: nub-pm`, `Y_S`, `X_S`) | `DimerSymmetry`, `lem_Scal_phib`, `lem_Scal_linL`, `lem_Scal_linLPrime`, `lem_Scal_nub_iff`, `nubPlus`, `nubMinus`, `lem_nub_pm_sym`, `lem_nub_pm_orthonormal`, `lem_nub_pm_transv`, `YSym`, `XSym`, `Phib_mem_YSym`, `inner_Phib_nubMinus_eq_zero` |
| `ConcreteSymmetries.lean` | §5.3 & App. B.6 (`lem: R`, `S_M`, `S_K`, `lem: sd`, `lem: sd nub sym`) | `lem_R`, `flipOp`, `massDimerSym`, `massDimerSym_nub1`, `massDimerSym_nub2`, `springDimerSym`, `springDimerSym_pairShift`, `lem_sd_nub_sym` |
| `SymmetricBifurcation.lean` | §5.2 (Proof 3 of `thm: main`) | `FcSym`, `dFcSym`, `HSym`, `thm_main_via_symmetry` |
| `Quantitative.lean` | §6.1 (`lem: abstract fp`, `thm: quant` Steps 1–5) | `abstract_fixed_point`, `abstract_fixed_point_lip`, `HilbertScale`, `taylor_expansion_Phib`, `exists_quantLinEquiv`, `quantLinInv`, `inner_quantLinDeriv_mu2_eq_zero`, `quant_fixedPoint_solves_Phib` |
| `QuantitativeBifurcation.lean` | §6.1 (`thm: quant` uniform remainder & fixed-point bounds) | `norm_quantRemainderR_le`, `norm_quantMapPsi_le`, `abs_quantMapXi_le` |
| `QuantitativeBifurcationTheorems.lean` | §6.1 (base & finite-regularity `thm: quant`) | `scaleLevel`, `codLevel`, `thm_quant_base`, `thm_quant_per_r` |
| `NonlinearSplit.lean` | §6.2 & App. A.5 (factored nonlinearity split & estimates) | `forceNonlinear`, `forceFactored`, `norm_forceNonlinear_le`, `norm_forceFactored_sub_le` |
| `PhibHessian.lean` | §6.2 (`Phib` Hessian norm/Lipschitz bounds on `H²`) | `norm_nub1_le`, `PhibSecondFDeriv`, `norm_PhibSecondFDeriv_le`, `norm_PhibSecondFDeriv_sub_le` |
| `EllipticBootstrap.lean` | §2 & §3.4 (high-low elliptic bounds & `C^∞` bootstrap) | `linL_high_low_bound`, `phib_bootstrap_nat`, `phib_solution_smooth_travelingWave` |
| `FactoredBootstrap.lean` | §6.2 (zero-derivative-loss elliptic lift & Sobolev trace) | `sourceG`, `G_lvl`, `exists_norm_factored_lift_le`, `norm_evalSobolevPair_deriv_le` |
| `QuantitativeSemilinear.lean` | §6.1–6.2 (repaired uniform-in-`r` `thm: quant`) | `thm_quant_semilinear` |
| `QuantitativeDimerFput.lean` | §6.2 (specialization of `thm: quant` to dimer FPUT) | `thm_quant_dimer_fput` |
| `LongWave.lean` | §6.2 (`sec: app of abstract quant`), Proof 4 of `thm: main`, concrete lattices | `c_eps`, `thm_long_wave_family`, `thm_long_wave_solutions`, `thm_main_via_quantitative`, `generalDimer_instantiates_all`, `massDimer_instantiates_symmetry`, `springDimer_instantiates_symmetry` |
| `ErrataCounterexamples.lean` | Counterexamples & repairs for formalization notes (1)–(4) | `criticalFreq_neg_speed_violates_printed_bounds`, `printedNu_counterexample`, `massDimer_errata_counterexample`, `thmQuant_hyp_viii_inconsistent`, `dimerFPUT_violates_printed_hyp_viii` |
| `ErrataQuantitative.lean` | Counterexample for formalization note (5) | `quantPhi_satisfies_thmQuant_hypotheses`, `quantPhi_exists_H2_branch`, `thmQuant_no_uniform_amplitude_bound` |

## Upstream Reusable Infrastructure

Paper-independent analytical foundations created alongside this formalization live in:

- `PaperLib.Analysis.FixedPoint.ParametricContraction`: uniform parametric contraction mapping theorem with amplitude bounds and parameter Lipschitz estimates on normed spaces.
- `PaperLib.Analysis.Sobolev.CircleReal.{Basic,Operators,NemytskiiNat,NemytskiiBoot,NemytskiiRegularity,Nemytskii}`: real-valued periodic Sobolev Hilbert scale `CircleRealSobolev s` (`s ∈ ℝ`), Fourier multipliers, derivatives, shifts, reflections, Sobolev embeddings, and smooth Nemytskii composition operators with regularity bootstrapping and Fréchet calculus.

## Verification

Build, lint, module-system compliance, and verification (under standard Lean axioms) for the entire paper are scoped to the umbrella module:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2412_17733'
lake exe axioms --module 'Papers.arxiv_2412_17733'
```
