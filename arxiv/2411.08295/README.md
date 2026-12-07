# Formalization of `arXiv:2411.08295`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Improving the Convergence of Markov Chains via Permutations and Projections*
- **Author(s)**: Michael C. H. Choi, Max Hird, Youjia Wang
- **Copyright**: Copyright © 2025 Michael C. H. Choi, Max Hird, Youjia Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08295v3 (`arXiv:2411.08295v3`); DOI: https://doi.org/10.1002/rsa.70016; Random Structures & Algorithms
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, propositions, theorems,
corollaries, remarks, and analytical examples in `main_May2025_black.tex`
(Sections 2–8), proved strictly inside `namespace Papers.arxiv_2411_08295` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` Markov-chain and information-theoretic carriers, under
standard Lean axioms only, with Proposition 8.3's logarithmic mixing-time cutoff bound
explicitly parameterized by `ProbabilityTheory.DubailGeneralPermutedMixtureCutoffHypothesis`
(Dubail 2024b, unrefereed preprint, `arXiv:2402.03415`).

- **Section 8.1 (`prop:cutoff` / `[D24]` vs `[D24b]` audit)**: All unconditional properties of the
  Diaconis–Holmes–Neal walk `dhnWalk` (symmetry, row support $\le 2$, entry lower bound $1/2$,
  stochasticity, uniform reversibility and stationarity, irreducibility, primitivity, constant row
  entropy $\ln 2$, and `InformationTheory.markovEntropyRate` $= \ln 2$) are proved unconditionally.
  Proposition 8.3's citation of `[D24, Theorem 1.1]` (`arXiv:2401.03937`, the reversible
  conjugate mixture) is formally refuted under standard Lean axioms
  (`not_isReversibleMeasure_permutedMixture_dhnWalk_fin4`,
  `permutedMixture_dhnWalk_ne_reversiblePermutedMixture_fin4`, and
  `not_reversiblePermutedMixture_dhnWalk_cutoff_at_log_two`), while the non-reversible mixture
  $\overline{P}(Q_\sigma) = \frac{1}{2}(P + Q_\sigma P^* Q_\sigma)$ falls under Dubail's general
  non-reversible preprint (`[D24b]`, `arXiv:2402.03415`, cited in `main_May2025_black.tex:75, 120`).
  In `DiaconisHolmesNealEntropy.lean`, `DiaconisHolmesNealTree.lean`, and
  `DiaconisHolmesNealCutoff.lean`, we prove unconditionally under standard Lean axioms that the
  time-normalized average Shannon entropy rate of $\overline{\mathrm{dhnWalk}_n}(Q_\sigma)^t$
  is asymptotically at least $\ln 2$ (`asymptoticPermutedMixtureEntropyLowerBound_dhnWalk`,
  established via the universal-cover $L^2$ collision lower bound `ucEntropy_ge` at rate
  $\ln(256/121) > \ln 2$ and adaptive permutation-query decision trees), and deduce Proposition 8.3
  (`dhnWalk_permutedMixture_cutoff`) from `ProbabilityTheory.DubailGeneralPermutedMixtureCutoffHypothesis`.
- **Numerical experiments & heuristics**: Section 9 (`sec:numerical`, Ising, Edwards–Anderson,
  and Blume–Capel simulations) and the experimental protocol in Appendix `subsec:protocol` are
  empirical simulation studies rather than mathematical theorems and are not formalized.
- **Source discrepancies and boundary notes**: Several discrepancies in the source manuscript
  (including the literal PSD lower bound in Proposition 3.7, the pairwise-commuting remark in
  Section 4, the distinct-moduli remark in Section 5.3, the $J = 1$ boundary case of the
  Section 7 bimodal example, and the Section 8.1 `[D24]` vs `[D24b]` citation/kernel/rate
  discrepancy in Proposition 8.3) are formally witnessed; see `## Formalization Notes` below.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `ProbabilityTheory.DubailGeneralPermutedMixtureCutoffHypothesis` (`PaperLib.Probability.MarkovChain.PermutedMixtureCutoff`) — B. Dubail, *Cutoff for mixtures of permuted Markov chains: general case* (2024, unrefereed preprint, `arXiv:2402.03415`, cited as `[D24b]` in `main_May2025_black.tex:75, 120`). Used by: `Papers.arxiv_2411_08295.dhnWalk_permutedMixture_cutoff`.

## Formalization Notes

All line references below refer to `main_May2025_black.tex`
(`arXiv:2411.08295`). Every item below is a minor, locally repairable discrepancy; all
downstream results hold and are formally proved in `Papers/arxiv_2411_08295/`.

1. **Proposition 3.7 — PSD lower bound on worst-case asymptotic variance**
   (`prop:asympvarspeedup`, `main_May2025_black.tex:529-532`, proof at `:1754-1759`).
   - *Source claim*: For positive-semidefinite $P \in \mathcal{L}(\pi)$ and $\alpha \in (0, 1)$,
     $\max\{\alpha, 1 - \alpha\} V(P) \le V(\overline{P}_\alpha(Q)) \le V(P)$.
   - *Note*: The proof substitutes $\lambda_2(\overline{P}_\alpha(Q)) \ge \max\{\alpha, 1-\alpha\}\lambda_2(P)$
     into $V(M) = (1 + \lambda_2(M)) / (1 - \lambda_2(M))$ and asserts the inequality
     $a \cdot \frac{1 + c}{1 - c} \le \frac{1 + ac}{1 - ac}$ for $a = \max\{\alpha, 1-\alpha\} \in (0, 1)$
     and $c = \lambda_2(P) \in [0, 1)$, which reverses when $c$ is close to $1$ (e.g., $a = 1/2$, $c = 4/5$).
   - *Counterexample*: `Papers.arxiv_2411_08295.not_psd_worstAsympVar_linear_lower_bound`
     constructs a $4$-state primitive, reversible, positive-semidefinite chain $P$ with uniform
     stationary distribution, an isometric involution $Q$ swapping states $1 \leftrightarrow 2$, and
     $\alpha = 1/2$, where $V(P) = 9$ and $\frac{1}{2} V(P) = \frac{9}{2} > \frac{7}{3} = V(\overline{P}_{1/2}(Q))$.
   - *Sharp repair*: `Papers.arxiv_2411_08295.psd_worstAsympVar_lower_bound_repaired` proves
     the exact lower bound implied by $\lambda_2(\overline{P}_\alpha(Q)) \ge \max\{\alpha, 1-\alpha\}\lambda_2(P)$:
     $$\frac{1 + \max\{\alpha, 1-\alpha\}\lambda_2(P)}{1 - \max\{\alpha, 1-\alpha\}\lambda_2(P)} \le V(\overline{P}_\alpha(Q)) \le V(P).$$

2. **Proof of Proposition 3.7 — intermediate trace display for average-case asymptotic variance**
   (`main_May2025_black.tex:1771`).
   - *Source display*: $\overline{v}(P) = \frac{2}{|\mathcal{X}| - 1} \mathrm{Tr}(Z(P)) - 1$.
   - *Note*: Because the stationary eigenvalue $1$ contributes $1$ to $\mathrm{Tr}(Z(P))$,
     the exact identity is $\overline{v}(P) = \frac{2}{|\mathcal{X}| - 1}(\mathrm{Tr}(Z(P)) - 1) - 1$.
     The statement of Proposition 3.7 itself ($\overline{v}(\overline{P}_\alpha(Q)) \le \overline{v}(P)$)
     is unaffected and is proved in `Papers.arxiv_2411_08295.avgAsympVar_piQMix_le`.

3. **Section 4 — pairwise-commuting involutions remark**
   (`main_May2025_black.tex:774-785`).
   - *Source claim*: For pairwise commuting $Q_0, \dots, Q_{m-1} \in \mathcal{I}(\pi) \cap \mathcal{L}$
     with product $\mathbf{Q} := \prod_{i=0}^{m-1} Q_i$, the text asserts $\mathcal{E} = \mathcal{L}(\pi, \mathbf{Q})$
     and $R_\infty = \overline{P}(\mathbf{Q}) = \frac{1}{2}(P + \mathbf{Q} P \mathbf{Q}) = R_m$.
   - *Note*: While $\mathbf{Q}^2 = I$, $\mathbf{Q}^* = \mathbf{Q}$, and $R_n = R_m = R_\infty$
     for all $n \ge m$ hold (`Papers.arxiv_2411_08295.commuting_prod_isIsometricInvolution`,
     `Papers.arxiv_2411_08295.altProjSeq_eq_of_commute`), the equalities $\mathcal{E} = \mathcal{L}(\pi, \mathbf{Q})$
     and $R_\infty = \overline{P}(\mathbf{Q})$ fail for $m \ge 2$: $R_m$ averages over the $2^m$-element
     abelian group generated by $\{Q_i\}$, whereas $\overline{P}(\mathbf{Q})$ averages only over $\{I, \mathbf{Q}\}$.
   - *Counterexample*: `Papers.arxiv_2411_08295.not_commuting_commonPiQSelfAdjoint_eq_prod`
     exhibits commuting transpositions $Q_0 = (0\;1)$ and $Q_1 = (2\;3)$ on $4$ states with uniform
     $\pi$ where $\mathcal{E} \neq \mathcal{L}(\pi, Q_0 Q_1)$ and $R_\infty \neq \overline{P}(Q_0 Q_1)$.

4. **Section 4.2 — index typo in convergence-rate formula**
   (`main_May2025_black.tex:849,852`).
   - *Source text*: Defines $\alpha_i$ for $i \in \{0, 1, \dots, r - 2\}$ and
     $\alpha := \sqrt{1 - \prod_{i=0}^{r-2}(1 - \alpha_i^2)}$ where $r$ is an undefined symbol
     standing for the number of subspaces $m$.
   - *Repair*: Formalized with $m - 2$ (indices `Fin (m - 1)`) in
     `Papers.arxiv_2411_08295.altProjAngleCosine`, `Papers.arxiv_2411_08295.altProjRate`, and
     `Papers.arxiv_2411_08295.weightedFrobeniusNormSq_altProjSeq_cycle_le`.

5. **Section 5.3 — distinct eigenvalue moduli remark after Corollary 5.2**
   (`main_May2025_black.tex:955`).
   - *Source text*: Asserts that for $P \in \mathcal{L}(\pi)$, if $|\lambda_i(P)| \neq |\lambda_j(P)|$
     for all $i \neq j$, then $P$ and $-P$ have no common eigenvalue, so $\overline{P}(Q) \neq \Pi$.
   - *Note*: If $0$ is a simple eigenvalue of $P$ (for instance $P = \Pi$ on $2$ states,
     whose eigenvalues are $\{1, 0\}$ with distinct moduli), then $0 \in \lambda(P) \cap \lambda(-P)$
     and $\overline{P}(Q) = \Pi$. The deduction holds whenever $P$ has no opposite eigenvalues (in
     particular, when $P$ is nonsingular and its eigenvalues have pairwise distinct moduli).
   - *Formalized statements*: `Papers.arxiv_2411_08295.not_permutedMixture_ne_stationaryProj_of_distinct_abs`,
     `Papers.arxiv_2411_08295.permutedMixture_ne_stationaryProj_of_no_neg_root`, and
     `Papers.arxiv_2411_08295.permutedMixture_ne_stationaryProj_of_nonsingular_distinct_abs`.

6. **Section 7 — $J = 1$ boundary case of the discrete bimodal example**
   (`main_May2025_black.tex:1210-1244`).
   - *Source text*: States the bimodal example for $J \in \mathbb{N}$ with $H(x) = -|x|$ for
     $x < J - 1$, $H(J - 1) = -J$, and $H(J) = -J - 1$, claiming $h(P_\beta) = J = H(0) - H(-J)$.
   - *Note*: When $J = 1$, $J - 1 = 0$, so the boundary override sets $H(0) = -1$ rather
     than $0$, eliminating the central energy barrier and giving $h(P_\beta) = 0 \neq 1$.
   - *Counterexample & repair*: `Papers.arxiv_2411_08295.bimodal_criticalHeight_one` proves
     $h(P_\beta) = 0$ for $J = 1$, while `bimodal_criticalHeight_eq`,
     `bimodal_projected_criticalHeight_eq_zero`, `bimodal_projected_relaxation_log_limit`,
     `bimodal_mh_relaxation_log_limit`, `bimodal_projected_relaxation_le_four_mul_sq`, and
     `bimodal_projected_relaxation_le_cubic` establish all claims of Propositions 7.2 and 7.3 for
     every $J \ge 2$.

7. **Section 8.1 — `[D24]` vs `[D24b]` citation, kernel mismatch, and $\ln 2$ rate discrepancy in Proposition 8.3**
   (`main_May2025_black.tex:1330-1339`).
   - *Source claim*: Asserts that for the nearest-neighbor Diaconis–Holmes–Neal walk $P$ on
     $\{0, \dots, n-1\}$ and the permuted mixture $\overline{P}(Q) := \frac{1}{2}(P + Q P^* Q)$
     ($Q$ uniformly random), the mixing time satisfies
     $t_{\mathrm{mix}}(\overline{P}(Q), \varepsilon) \le \frac{\ln n}{\ln 2} + C(\varepsilon)\sqrt{\ln n}$
     with high probability, citing B. Dubail (`[D24, Theorem 1.1]`, `arXiv:2401.03937`).
   - *Note*: Two obstacles prevent `[D24, Theorem 1.1]` from establishing this bound:
     (i) `[D24, Theorem 1.1]` concerns the **reversible** conjugated mixture
     $\widetilde{P}(\sigma) := \frac{1}{2}(P + Q_\sigma P Q_\sigma^{-1})$, whereas
     $\overline{P}(Q_\sigma) = \frac{1}{2}(P + Q_\sigma P Q_\sigma)$ is generally **not**
     $\mathrm{unif}$-reversible and differs from $\widetilde{P}(\sigma)$ already at $n = 4$;
     (ii) even on the reversible kernel $\widetilde{P}_n(\sigma)$, the ball volume bound
     $|B_r(0)| \le 2 \cdot 3^r$ and radial drift bound $\frac{1}{2}$ keep the total-variation
     distance strictly above $\varepsilon$ for **every** permutation $\sigma$ and every step
     $t \le \frac{\ln(n + 2)}{\ln 2} + C\sqrt{\ln(n + 2)}$ for all large $n$ (since
     $\frac{\ln 3}{2 \ln 2} < 1$).
     Instead, the non-reversible mixture $\overline{P}(Q_\sigma)$ falls under Dubail's companion
     unrefereed preprint `[D24b]` (`arXiv:2402.03415`, cited in `main_May2025_black.tex:75, 120`),
     whose asymptotic path-entropy lower bound $\ge \ln 2$ we prove unconditionally from first
     principles.
   - *Formalized statements*: All unconditional properties of `dhnWalk n` (`dhnWalk_symm`,
     `dhnWalk_row_support_card_le_two`, `dhnWalk_entry_ge_half`, `isStochasticMatrix_dhnWalk`,
     `isReversibleMeasure_dhnWalk`, `isStationaryMeasure_dhnWalk`, `isIrreducible_dhnWalk`,
     `isPrimitive_dhnWalk`, `dhnWalk_row_entropy_eq_log_two`, `markovEntropyRate_dhnWalk_eq_log_two`),
     the three standard-axiom refutations of `[D24]`
     (`Papers.arxiv_2411_08295.not_isReversibleMeasure_permutedMixture_dhnWalk_fin4`,
     `Papers.arxiv_2411_08295.permutedMixture_dhnWalk_ne_reversiblePermutedMixture_fin4`, and
     `Papers.arxiv_2411_08295.not_reversiblePermutedMixture_dhnWalk_cutoff_at_log_two`), the
     unconditional universal-cover and finite-chain path-entropy rate lower bounds
     (`Papers.arxiv_2411_08295.ucEntropy_ge` and
     `Papers.arxiv_2411_08295.asymptoticPermutedMixtureEntropyLowerBound_dhnWalk`), and
     Proposition 8.3 (`Papers.arxiv_2411_08295.dhnWalk_permutedMixture_cutoff`, parameterized by
     `ProbabilityTheory.DubailGeneralPermutedMixtureCutoffHypothesis`).

## Module Map

| Module | Sections / Results |
| :--- | :--- |
| `Papers/arxiv_2411_08295.lean` | Root umbrella re-exporting all modules below |
| `Papers/arxiv_2411_08295/Defs.lean` | Sec. 2 defs (`FullSupportProbDist`, `IsIsometricInvolution`, `IsPiQSelfAdjoint`, `IsEquiProbInvolution`, `weightedKLDiv`, `leftDeformedKLDiv`, `rightDeformedKLDiv`), Prop. 2.1 (`prop:characterizIpi`), Sec. 2.1 Frobenius projection & Prop. 2.4 (`prop:projectFrob`), Def. 3.1 (`klDobrushinCoeff`), Eq. (9) (`piQMix`), Eq. (15) (`altProjSeq`, `commonPiQSelfAdjoint`) |
| `Papers/arxiv_2411_08295/DeformedKL.lean` | Prop. 2.2 (`prop:deformKLprop`), Prop. 2.3 (`prop:basic`), Rem. 2.1 ($f$-divergences), $c_{KL}$ properties, Prop. 3.1 (`prop:deformKLorigKL`), Prop. 3.2 (`prop:converge`), Prop. 3.3 (`prop:converge2`), Rem. 3.1, Cor. 3.1 (`cor:optimal1/2`) |
| `Papers/arxiv_2411_08295/SpectralComparison.lean` | Sec. 3.2 spectral parameters (`rightRelaxationTime`, `minEigenvalue`, `avgHittingTime`), Prop. 3.4 (`prop:similar`), Prop. 3.5 (`prop:spectralspeedup`), Cor. 3.2 (`cor:optimal1/22`) |
| `Papers/arxiv_2411_08295/AsymptoticVariance.lean` | Sec. 3.3 asymptotic variances (`fundamentalMat`, `asympVar`, `worstAsympVar`, `avgAsympVar`), Prop. 3.6 (`prop:compareasympv`), Prop. 3.7 (`prop:asympvarspeedup`) + counterexample `not_psd_worstAsympVar_linear_lower_bound` & sharp repair `psd_worstAsympVar_lower_bound_repaired` |
| `Papers/arxiv_2411_08295/AlternatingProjections.lean` | Sec. 4 alternating projections, `weightedTVDist` & Markov Pinsker inequality, Prop. 4.1 (`prop:alterprojlimit`), Prop. 4.2 (`prop:usefuldecomp`), Thm. 4.1 (`thm:alterprojmain`) |
| `Papers/arxiv_2411_08295/AlternatingProjectionRate.lean` | Sec. 4 remarks & pairwise-commuting $Q_i$ (plus counterexample `not_commuting_commonPiQSelfAdjoint_eq_prod`), Sec. 4.1 recursive simulation, Sec. 4.2 Friedrichs angle cosine & Deutsch convergence-rate Corollary |
| `Papers/arxiv_2411_08295/MaxSpeedLimit.lean` | Sec. 5.1 three-point example, Cor. 5.1 (`cor:necessaryofRnPi`), Cor. 5.2 via Sylvester's equation, Thm. 5.1 (`thm:characterizeRinfty`), Prop. 5.1 (`prop:spectralgaplow`), lazy-mixture tuning |
| `Papers/arxiv_2411_08295/TuningStrategies.lean` | Sec. 6 tuning strategies for $Q$: Sec. 6.1 single-step and $l$-step KL/Frobenius ELBO equivalences, Sec. 6.2 adaptive equi-energy swap `adaptiveSwapPerm`, Sec. 6.4 symmetrized Hamiltonian `symmetrizedHamiltonian` and Gibbs distribution `symmetrizedGibbsDist` |
| `Papers/arxiv_2411_08295/MetropolisMH.lean` | Sec. 6.2 Gibbs distribution `gibbsDist`, Sec. 7 MH kernel `mhMatrix`, critical height `criticalHeight`, Holley–Stroock spectral-gap bounds, Prop. 7.1 (`prop:criticalh`) |
| `Papers/arxiv_2411_08295/BimodalExample.lean` | Sec. 7 discrete bimodal example (`bimodalH`, `bimodalProposal`, `bimodalSwap`), $J = 1$ boundary theorem `bimodal_criticalHeight_one`, Prop. 7.2 & Prop. 7.3 (`bimodal_projected_relaxation_le_cubic`) |
| `Papers/arxiv_2411_08295/GeneralPermutations.lean` | Sec. 8 general permutations on uniform samplers, Prop. 8.1 (`prop:convergegeneral`), Prop. 8.2 (`prop:converge2general`), Cor. 8.1 (`cor:optimal1/2general`), ELBO tuning |
| `Papers/arxiv_2411_08295/DiaconisHolmesNeal.lean` | Sec. 8.1 Diaconis–Holmes–Neal walk `dhnWalk`, unconditional walk properties (`markovEntropyRate_dhnWalk_eq_log_two`), and `[D24]` refutations (`not_isReversibleMeasure_permutedMixture_dhnWalk_fin4`, `permutedMixture_dhnWalk_ne_reversiblePermutedMixture_fin4`, `not_reversiblePermutedMixture_dhnWalk_cutoff_at_log_two`) |
| `Papers/arxiv_2411_08295/DiaconisHolmesNealEntropy.lean` | Sec. 8.1 primitivity of `dhnWalk`, $t$-step word representation `pow_permutedMixture_dhnWalk_apply_eq`, and universal-cover $L^2$ collision entropy lower bound `ucEntropy_ge` |
| `Papers/arxiv_2411_08295/DiaconisHolmesNealTree.lean` | Sec. 8.1 adaptive permutation-query decision trees (`QueryTree`, `card_bad_perm_le`, `buildLayerLoop_valid`, `evalTree_buildLayerLoop_true`) |
| `Papers/arxiv_2411_08295/DiaconisHolmesNealCutoff.lean` | Sec. 8.1 unconditional asymptotic path entropy rate lower bound `asymptoticPermutedMixtureEntropyLowerBound_dhnWalk` and Proposition 8.3 (`dhnWalk_permutedMixture_cutoff`, parameterized by `DubailGeneralPermutedMixtureCutoffHypothesis`) |

## Supporting Reusable Library Module

- `PaperLib/Probability/MarkovChain/PermutedMixtureCutoff.lean`: `ProbabilityTheory.strictMixingTime`, `ProbabilityTheory.permutedMixture`, `ProbabilityTheory.reversiblePermutedMixture` (with stochasticity, reversibility, stationarity, involution agreement, and `exists_not_isReversibleMeasure_permutedMixture`), `InformationTheory.markovEntropyRate_eq_of_const_row` (extending `InformationTheory.markovEntropyRate` from `PaperLib/InformationTheory/Entropy/Tsallis.lean`), `ProbabilityTheory.asymptoticPermutedMixtureEntropyLowerBound`, and `ProbabilityTheory.DubailGeneralPermutedMixtureCutoffHypothesis`.

## Statement Correspondence

| Source Item (`main_May2025_black.tex`) | Lean Declaration(s) (`Papers.arxiv_2411_08295`) |
| :--- | :--- |
| Prop. 2.1 (`prop:characterizIpi`, L154) | `isIsometricInvolution_and_stochastic_iff_permMatrix` |
| Def. 2.1 (L176) | `leftDeformedKLDiv`, `rightDeformedKLDiv` |
| Prop. 2.2 (`prop:deformKLprop`, L193) | `leftDeformedKLDiv_eq_zero_iff`, `rightDeformedKLDiv_eq_zero_iff`, `leftDeformedKLDiv_eq_rightDeformedKLDiv_weightedAdjoint` |
| Prop. 2.3 (`prop:basic`, L221) | `leftDeformedKLDiv_pythagorean`, `rightDeformedKLDiv_pythagorean` |
| Rem. 2.1 (L228) | `weightedFDiv`, `weightedFDiv_nonneg`, `weightedFDiv_mul_log_eq_weightedKLDiv` |
| Prop. 2.4 (`prop:projectFrob`, L288) | `frobProj_pythagorean`, `frobProj_unique_minimizer` |
| Def. 3.1 (`def:KLDobrushin`, L307) | `klDobrushinCoeff` |
| Prop. 3.1 (`prop:deformKLorigKL`, L322) | `weightedKLDiv_eq_rightDeformedKLDiv`, `weightedKLDiv_eq_leftDeformedKLDiv` |
| Prop. 3.2 (`prop:converge`, L335) | `weightedKLDiv_stationaryProj_eq_all`, `klDobrushinCoeff_eq_all`, `trace_permutedMixture_eq` |
| Prop. 3.3 (`prop:converge2`, L357) | `weightedKLDiv_permutedMixture_stationaryProj_pythagorean`, `klDobrushinCoeff_permutedMixture_le` |
| Rem. 3.1 (L370) | `weightedKLDiv_permutedMixture_eq_half_PQ_add_QPstar` |
| Cor. 3.1 (`cor:optimal1/2`, L390) | `isLeast_weightedKLDiv_piQMix`, `isLeast_klDobrushinCoeff_piQMix` |
| Prop. 3.4 (`prop:similar`, L421) | `charpoly_conj_eq`, `secondEigenvalue_conj_eq`, `secondEigenvalueAbs_conj_eq`, `minEigenvalue_conj_eq`, `spectralGap_conj_eq`, `rightRelaxationTime_conj_eq`, `kemenyConstant_conj_eq`, `avgHittingTime_conj_eq` |
| Prop. 3.5 (`prop:spectralspeedup`, L432) | `secondEigenvalue_piQMix_le`, `secondEigenvalue_piQMix_eq_iff`, `minEigenvalue_le_minEigenvalue_piQMix`, `minEigenvalue_piQMix_eq_iff`, `secondEigenvalueAbs_piQMix_le`, `max_mul_secondEigenvalue_le_piQMix`, `max_mul_secondEigenvalueAbs_le_piQMix` |
| Cor. 3.2 (`cor:optimal1/22`, L457) | `isLeast_secondEigenvalueAbs_piQMix`, `isLeast_secondEigenvalue_piQMix` |
| Prop. 3.6 (`prop:compareasympv`, L504) | `asympVar_piQMix_le`, `asympVar_piQMix_le_of_eig`, `isLeast_asympVar_piQMix` |
| Prop. 3.7 (`prop:asympvarspeedup`, L521) | `worstAsympVar_piQMix_le`, `worstAsympVar_piQMix_eq_iff`, `psd_worstAsympVar_lower_bound_repaired`, `avgAsympVar_piQMix_le`, `isLeast_worstAsympVar_piQMix`, `isLeast_avgAsympVar_piQMix`, `not_psd_worstAsympVar_linear_lower_bound` |
| Prop. 4.1 (`prop:alterprojlimit`, L616) | `tendsto_weightedKLDiv_altProjSeq`, `tendsto_klDobrushinCoeff_altProjSeq`, `tendsto_secondEigenvalueAbs_altProjSeq`, `tendsto_worstAsympVar_altProjSeq`, `tendsto_avgAsympVar_altProjSeq` |
| Prop. 4.2 (`prop:usefuldecomp`, L640) | `weightedKLDiv_altProjSeq_decomp`, `weightedFrobeniusNormSq_altProjSeq_decomp`, `altProjLimit_altProjSeq`, `trace_altProjSeq` |
| Thm. 4.1 (`thm:alterprojmain`, L694) | `tendsto_altProjSeq_altProjLimit`, `tendsto_weightedTVDist_altProjSeq_altProjLimit`, `altProjLimit_mem_reversible_and_common`, `trace_altProjLimit`, `altProjLimit_isUniqueKLMinimizer` |
| Sec. 4.2 Cor. (L855) | `weightedFrobeniusNormSq_altProjSeq_cycle_le` |
| Sec. 5.1 Example (L871) | `threePointP`, `threePointQ`, `permutedMixture_threePointP_eq_stationaryProj`, `half_mul_add_mul_threePoint_eq_stationaryProj` |
| Cor. 5.1 (`cor:necessaryofRnPi`, L927) | `trace_eq_one_of_altProjSeq_eq_stationaryProj`, `trace_eq_one_of_altProjLimit_eq_stationaryProj` |
| Cor. 5.2 (L949) | `exists_common_eigenvalue_of_permutedMixture_eq_stationaryProj`, `not_permutedMixture_ne_stationaryProj_of_distinct_abs`, `permutedMixture_ne_stationaryProj_of_nonsingular_distinct_abs` |
| Thm. 5.1 (`thm:characterizeRinfty`, L964) | `altProjLimit_transpositionQ_eq`, `altProjLimit_transpositionQ_eq_stationaryProj_iff` |
| Prop. 5.1 (`prop:spectralgaplow`, L1022) | `weightedFrobeniusNormSq_sub_stationaryProj_le_sub_one_iff`, `half_le_spectralGap_altProjLimit_transpositionQ`, `half_le_spectralGap_altProjLimit_transpositionQ_of_frob` |
| Sec. 6.1 ELBO (L1088) | `argmin_weightedKLDiv_permutedMixture_eq_argmax_isometricInvolution`, `argmin_weightedKLDiv_permutedMixture_eq_argmax_equiProbInvolution`, `argmin_weightedFrobeniusNormSq_permutedMixture_eq_argmax_isometricInvolution`, `argmin_weightedFrobeniusNormSq_permutedMixture_eq_argmax_equiProbInvolution`, `argmin_weightedKLDiv_altProjSeq_eq_argmax_sum`, `argmin_weightedFrobeniusNormSq_altProjSeq_eq_argmax_sum` |
| Sec. 6.2 & 6.4 (`subsec:tuneQsingle`, L1117–1146) | `gibbsDist`, `adaptiveSwapPerm`, `isEquiProbInvolution_adaptiveSwapPerm`, `symmetrizedHamiltonian`, `symmetrizedGibbsDist`, `isEquiProbInvolution_symmetrizedGibbsDist_neg` |
| Prop. 7.1 (`prop:criticalh`, L1188) | `criticalHeight_conj_eq`, `criticalHeight_piQMix_le`, `isLeast_criticalHeight_piQMix` |
| Prop. 7.2 (L1226) | `bimodal_projected_relaxation_log_limit`, `bimodal_mh_relaxation_log_limit` |
| Prop. 7.3 (L1239) | `bimodal_projected_relaxation_le_four_mul_sq`, `bimodal_projected_relaxation_le_cubic` |
| Prop. 8.1 (`prop:convergegeneral`, L1264) | `weightedKLDiv_stationaryProj_uniformDist_eq_all`, `klDobrushinCoeff_uniformDist_eq_all` |
| Prop. 8.2 (`prop:converge2general`, L1281) | `weightedKLDiv_permutedMixture_stationaryProj_pythagorean_uniformDist`, `klDobrushinCoeff_permutedMixture_le_uniformDist` |
| Cor. 8.1 (`cor:optimal1/2general`, L1300) | `isLeast_weightedKLDiv_generalPermMix_uniformDist` |
| Prop. 8.3 (L1330) | `dhnWalk_permutedMixture_cutoff` (parameterized by `DubailGeneralPermutedMixtureCutoffHypothesis`), with unconditional entropy bound `asymptoticPermutedMixtureEntropyLowerBound_dhnWalk` and `[D24]` refutations `not_isReversibleMeasure_permutedMixture_dhnWalk_fin4`, `permutedMixture_dhnWalk_ne_reversiblePermutedMixture_fin4`, `not_reversiblePermutedMixture_dhnWalk_cutoff_at_log_two` |

## Build

```bash
lake build
```
