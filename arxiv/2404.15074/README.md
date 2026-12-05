# Outage Probability Analysis of Wireless Paths with Faulty Reconfigurable Intelligent Surfaces

Lean 4 formalization of Mounir Bensalem and Admela Jukan, *"Outage Probability Analysis of Wireless
Paths with Faulty Reconfigurable Intelligent Surfaces"*, `arXiv:2404.15074v1` (2024).

## Formalization Notes

The notes below record two statement discrepancies identified during the formalization of
Mounir Bensalem and Admela Jukan, *"Outage Probability Analysis of Wireless Paths with Faulty
Reconfigurable Intelligent Surfaces"*, `arXiv:2404.15074v1` (2024). Equation numbers follow the
compiled LaTeX counters of `outage24.tex` (where the unlabelled display for the received signal
$y_{U(R_{k,j})}$ in Section III is Eq. (1)).

---

### 1. Off-Diagonal Index Set $\Xi$ in Eqs. (7) and (9)

- **Source location**: `outage24.tex` (`arXiv:2404.15074v1`),
  Section III.B, Eq. (7) (expanded path SNR) and Eq. (9) (definition of $\Xi$).
- **Description of discrepancy**:
  Equation (7) expands the squared modulus of the triple sum in Eq. (5),
  $$\left|\sum_{l=1}^{M'}\sum_{s=1}^{M'}\sum_{m=1}^{M'} \zeta_{l,s,m,U}^{k,j}\right|^2
    = \sum_{l=1}^{M'}\sum_{s=1}^{M'}\sum_{m=1}^{M'} \left|\zeta_{l,s,m,U}^{k,j}\right|^2
      + 2 \sum_{(l,s,m,l',s',m') \in \Xi}^{M'} \eta_{l,s,m,l',s',m',U}^{k,j},$$
  where $\eta_{l,s,m,l',s',m',U}^{k,j} = \mathrm{Re}\big(\zeta_{l,s,m,U}^{k,j}
  \overline{\zeta_{l',s',m',U}^{k,j}}\big)$. For this identity to hold, $\Xi$ must choose exactly
  one representative from each unordered pair of distinct index triples
  $(l,s,m) \neq (l',s',m')$ in $\{1,\dots,M'\}^3$, such as the strict lexicographic order
  $(l < l') \lor (l = l' \land s < s') \lor (l = l' \land s = s' \land m < m')$, which has
  cardinality $\binom{(M')^3}{2}$. In Eq. (9), the printed conditions for $\Xi$
  compare indices across mismatched positions ($m < l'$, $l < s$, $m' \le s'$):
  $$\Xi = \begin{cases}
    (l \neq l') \cap (s \neq s') \cap (m \neq m') \\
    m < l' \\
    (m = l') \cap (l < s) \cap (m' \le s') \\
    (m \le l') \cap (l \le s) \cap (m' > s').
  \end{cases}$$
  For $M' = 2$, $\binom{2^3}{2} = 28$, whereas the union of the four printed conditions in Eq. (9)
  has cardinality $32$ (including diagonal tuples with $(l,s,m) = (l',s',m')$) and the intersection
  of the first condition with the union of the remaining three ordering branches has cardinality
  $4$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2404_15074.counterexample_finalsnr2_printedXi` in
  `Papers/arxiv_2404_15074/SystemModel.lean` verifies on a two-element RIS block ($M' = 2$) with
  valid unit correlation matrix $a_{l,s} = 1$ (`IsCorrelationMatrix a`), positive distances
  $d_{UR} = d_{RB} = 1$, path-loss exponent $\delta = 2$, zero phases $\Psi = \theta = \Phi = 0$,
  unit channel gains $g_{UR} = g_{RB} = 1$, and $P = \nu = N_0 = 1$ that Eq. (5) evaluates to $64$,
  whereas the right-hand side of Eq. (7) evaluates to $72 \neq 64$ under `printedXiUnion 2` and to
  $16 \neq 64$ under `printedXiInter 2`.
- **Formalized statement**:
  `Papers.arxiv_2404_15074.pathSNR_eq_finalsnr2_lex` and
  `Papers.arxiv_2404_15074.pathSNR_eq_finalsnr2_offDiag` in
  `Papers/arxiv_2404_15074/SystemModel.lean` establish Eq. (7) using the strict lexicographic
  half-off-diagonal index set `xiLexFinset M'` (with factor $2$) and the full off-diagonal index
  set `xiOffDiagFinset M'` (with factor $1$) for all $M' \in \mathbb{N}$.

---

### 2. Normalization and Exponent Sign in the Proof of Proposition 2 (Eqs. (16), (17), and (24)–(26))

- **Source location**: `outage24.tex` (`arXiv:2404.15074v1`),
  Section IV.A, Eq. (16) (joint correlated-exponential PDF), Eq. (17) (closed-form outage
  probability), Eq. (24) (expanded marginalization integral for the instantaneous CSI PDF; note
  that `outage24.tex` assigns the same duplicate LaTeX label to both Eq. (18) and Eq. (24)),
  Eq. (25) (displayed instantaneous CSI PDF), and Eq. (26) (displayed instantaneous CSI CDF).
- **Description of discrepancy**:
  In the derivation of the instantaneous CSI density and CDF of the selected RIS block in the proof
  of Proposition 2:
  1. Equation (16) writes the argument of $I_0$ in the bivariate correlated-exponential density as
     $\frac{2\sqrt{\lambda_U^2 x y}}{(1-\rho_1^2)\lambda_U}$ (with $\lambda_U^2$ under the radical
     in place of the power correlation parameter $\rho_1^2$).
  2. When multiplying the conditional density Eq. (20) (carrying exponent
     $-\frac{x + \rho_1^2 y}{(1-\rho_1^2)\lambda_U}$) by the order-statistic density Eq. (23)
     (carrying exponent $-\frac{(s+1)y}{\lambda_U}$), the combined coefficient of
     $-\frac{y}{(1-\rho_1^2)\lambda_U}$ is $\rho_1^2 + (s+1)(1-\rho_1^2) = s - s\rho_1^2 + 1$,
     whereas Eq. (24) writes $s + s\rho_1^2 + 1$.
  3. When applying Gradshteyn & Ryzhik Eq. (6.643.4),
     $\int_0^\infty e^{-\alpha y} I_0(2\beta\sqrt{y})\,dy = \frac{1}{\alpha} e^{+\beta^2/\alpha}$,
     to Eq. (24) with $\alpha = \frac{s + s\rho_1^2 + 1}{(1-\rho_1^2)\lambda_U}$ and
     $\beta = \frac{\sqrt{x}}{1-\rho_1^2}$, the combined exponent of $x$ is
     $-\frac{x}{(1-\rho_1^2)\lambda_U} + \frac{\beta^2}{\alpha} =
     -\frac{(s + s\rho_1^2 + 1 - \lambda_U^2)x}{(s + s\rho_1^2 + 1)(1-\rho_1^2)\lambda_U}$
     (`integral_displayed_pdf11_eq`), whereas Eq. (25) writes $+\lambda_U^2$ in
     place of $-\lambda_U^2$ in the numerator. Consequently, the displayed function
     $f_{|g_{UR_{k,j}}|^2}$ in Eq. (25) does not integrate to $1$ on $(0, \infty)$: its total
     integral (the $x \to \infty$ limit of Eq. (26)) is
     $NJ(1-\rho_1^2) \sum_{s=0}^{NJ-1} \frac{(-1)^s \binom{NJ-1}{s}}{\lambda_U^2 + s + s\rho_1^2 + 1}$.
     All subsequent integration steps from Eq. (25) to Eq. (26) and from Eqs. (25)–(26) via
     Gradshteyn & Ryzhik Eq. (3.324.1) to Eq. (17) hold identically as written.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2404_15074.counterexample_displayedInstantPDF_not_normalized` in
  `Papers/arxiv_2404_15074/OutageAnalysis.lean` proves that for $N = 1, J = 1, \lambda_U = 1 > 0$,
  and $\rho_1 = 0 \in (-1, 1)$, the displayed density `displayedInstantPDF 1 1 0` of Eq. (25)
  integrates over $(0, \infty)$ to $\frac{1}{2} \neq 1$.
- **Formalized statement**:
  `Papers/arxiv_2404_15074/OutageAnalysis.lean` formalizes both:
  1. the exact integral derivation for the paper's displayed expressions
     (`integral_displayedInstantPDF_eq_displayedInstantCDF` and
     `prop_two_displayed_outage_eq_integral`), proving that integrating the displayed density
     Eq. (25) and CDF Eq. (26) in Eq. (12) yields the paper's displayed
     closed-form outage formula Eq. (17); and
  2. the repaired normalized derivation from the bivariate correlated-exponential conditional
     density `repairedCondPDF` (with $\rho_1$ inside $I_0$), proving that marginalizing against
     `outdatedMaxPDF` via Gradshteyn & Ryzhik Eq. (6.643.4) yields `repairedInstantPDF`
     (`integral_repairedCondPDF_mul_outdatedMaxPDF`), which integrates to $1$ on $(0, \infty)$
     (`integral_repairedInstantPDF_Ioi_eq_one`), has CDF `repairedInstantCDF`
     (`integral_repairedInstantPDF_eq_repairedInstantCDF`), and integrates via Gradshteyn & Ryzhik
     Eq. (3.324.1) to the repaired closed-form outage expression `repairedOutageProb`
     (`prop_two_repaired_outage_eq_integral`).

## Source & Attribution

- **Title**: *Outage Probability Analysis of Wireless Paths with Faulty Reconfigurable Intelligent Surfaces*
- **Author(s)**: Mounir Bensalem, Admela Jukan
- **Copyright**: Copyright © 2024 Mounir Bensalem, Admela Jukan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.15074 (`arXiv:2404.15074v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, propositions, equations, integral identities, and analytical
reliability properties in Sections III, IV, and V of `arXiv:2404.15074v1` are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the namespace
`Papers.arxiv_2404_15074`. No external axiom declarations are used; in particular, both Bessel
integral identities from Gradshteyn & Ryzhik cited in Section IV.A — Eq. (6.643.4) for the Laplace
transform of $I_0(2\beta\sqrt{y})$ and Eq. (3.324.1) for the integral representation of
$\sqrt{\beta/\gamma}\,K_1(\sqrt{\beta\gamma})$ — are proved under standard Lean axioms.

Two statement discrepancies in the compiled preprint (the printed off-diagonal index set $\Xi$ in
Eq. (9) of Section III.B and the exponent normalization in Eqs. (16), (24), and (25) of
Section IV.A) are documented in `## Formalization Notes` together with compiling
counterexamples and amended theorems. For Proposition 2, both the exact integral derivation for the
paper's displayed formulas (`prop_two_displayed_outage_eq_integral`) and the repaired normalized
derivation (`prop_two_repaired_outage_eq_integral`) are formalized.

## Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section III preamble & III.A | `Papers/arxiv_2404_15074/SystemModel.lean` | RIS block partitioning (`elementsPerBlock`), correlation matrix structure (`IsCorrelationMatrix`), entrywise square-root and diagonal phase matrices (`corrSqrtMatrix`, `phaseDiagMatrix`), received signal and matrix bilinear equivalence (`receivedSignal`, `receivedSignal_eq_matrixBilinear`, Eq. (1)), per-element LoS channels (`channelUR`, `channelRB`, Eq. (2)), and effective channel derivation (`effectiveChannel`, `effectiveChannel_eq_sum_channelURIS`, Eq. (3)). |
| Section III.B | `Papers/arxiv_2404_15074/SystemModel.lean` | Single-link SNR (`linkSNR`, `linkSNR_channelUR`, Eq. (4)), scaled power-to-noise ratio $\Omega$ (`snrScale`, Eq. (6)), phase-weighted summands $\zeta_{l,s,m,U}^{k,j}$ (`zetaTerm`, `normSq_zetaTerm`, Eq. (6)), cross-correlation cosine terms $\eta_{l,s,m,l',s',m',U}^{k,j}$ (`etaTerm`, `re_zetaTerm_mul_conj_eq_etaTerm`, Eq. (8)), end-to-end path SNR factorization (`pathSNR`, `pathSNR_eq_finalsnr`, Eq. (5)), repaired quadratic expansion (`pathSNR_eq_finalsnr2_offDiag`, `pathSNR_eq_finalsnr2_lex`, Eq. (7)), and $M'=2$ counterexample for the printed $\Xi$ of Eq. (9) (`counterexample_finalsnr2_printedXi`). |
| Section III.C & III.D | `Papers/arxiv_2404_15074/SystemModel.lean` | Product Bernoulli element-failure model on `setBer(Set.Iio M', p)`, operational indicator $1_{k,j}^e$ (`elementIndicator`), failure count $Q$ (`failedElementCount`), Proposition 1 (`prop_one_element_failure_pmf`, `prop_one_binomial_pmf`, `sum_elementFailurePMF_eq_one`, Eq. (10)), and optimal RIS block selection (`exists_argMax_risBlock`, `argMax_linkSNR_iff_argMax_gainSq`, Eq. (11)). |
| Section IV.A (Proposition 2) | `Papers/arxiv_2404_15074/OutageAnalysis.lean` | Target SNR threshold $\gamma_T = 2^{2r} - 1$ (`snrThreshold`), path parameter $\Upsilon_{U,k,j}$ (`upsilonParam`, `pathSNR_eq_gains_mul_upsilonParam`, Eq. (13)), outage integral (`outageIntegral`, Eq. (12)), single-link and order-statistic outdated CSI distributions (`expLinkPDF`, `expLinkCDF`, `outdatedMaxPDF`, `outdatedMaxCDF`, `integral_outdatedMaxPDF_eq_outdatedMaxCDF`, `hasDerivAt_outdatedMaxCDF`, Eqs. (14)–(15) and (21)–(23)), Gradshteyn & Ryzhik Eqs. (6.643.4) and (3.324.1) (`integral_exp_mul_besselI_zero`, `integral_exp_inv_add_linear_eq_besselK_one`), displayed and repaired instantaneous CSI distributions (`displayedInstantPDF`, `displayedInstantCDF`, `repairedInstantPDF`, `repairedInstantCDF`, `integral_repairedCondPDF_mul_outdatedMaxPDF`, `integral_repairedInstantPDF_Ioi_eq_one`, Eqs. (16), (18)–(20), and (24)–(26)), and Proposition 2 (`prop_two_displayed_outage_eq_integral`, `prop_two_repaired_outage_eq_integral`, Eq. (17)). |
| Section IV.B & Section V | `Papers/arxiv_2404_15074/OutageAnalysis.lean` | Active-element gain parameter $\Upsilon_{U,k,j}^{(q)}$ (`upsilonParamActive`), law-of-total-probability outage formula under binomial element failures (`totalOutageProb`, `totalDisplayedOutageProb`, `totalRepairedOutageProb`, `totalOutageProb_eq_integral_binomial`, Eq. (27)), boundary laws at $p \in \{0, 1\}$, monotonicity in threshold and effective path gain (`outageIntegral_mono_threshold`, `outageIntegral_anti_upsilon`), and joint non-vacuity verification on the Section V benchmark configuration (`sectionFiveBenchmark_nonvacuous`). |
| Umbrella | `Papers/arxiv_2404_15074.lean` | Re-exports `Papers.arxiv_2404_15074.SystemModel` and `Papers.arxiv_2404_15074.OutageAnalysis`. |
