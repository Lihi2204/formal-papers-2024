# Rank lower bounds on non-local quantum computation (`arXiv:2402.18647`)

Lean 4 formalization of Vahid R. Asadi, Eric Culf, and Alex May,
*Rank lower bounds on non-local quantum computation* (`arXiv:2402.18647`, CC BY 4.0).

All definitions, lemmas, theorems, concrete function bounds, and Appendix A $\Omega(1)$ bounds
from `main.tex` are formalized without `sorry` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero
megatheorems. As documented in [Formalization Notes](#formalization-notes), an intermediate
full-rank remark in Section 4 concerning $\neg\mathrm{GT}$ and $\neg\mathrm{LT}$ (`main.tex:936–940`)
has exact minimum zero-pattern rank $2^n - 1$ rather than $2^n$ (proved formally alongside public
disproofs), while every headline lower bound—including $FR_1(\mathrm{GT}_n) \ge n/4$,
$FR_1(\mathrm{LT}_n) \ge n/4$, $pc\overline{\mathrm{CDS}}(\mathrm{GT}_n) \ge n/4$, and
$pc\overline{\mathrm{CDS}}(\mathrm{LT}_n) \ge n/4$—is proved unconditionally for all $n \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Rank lower bounds on non-local quantum computation*
- **Author(s)**: Vahid R. Asadi, Eric Culf, Alex May
- **Copyright**: Copyright © 2024 Vahid R. Asadi, Eric Culf, Alex May (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18647 (`arXiv:2402.18647`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2402_18647` and are exported via
`Papers/arxiv_2402_18647.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2402_18647.QuantumChannels` | Finite-dimensional CPTP maps (`QuantumChannel`), trace-norm API, Jordan decomposition, Stinespring dilation, complementary channels, minimal Choi-spectral Kraus representations. |
| `Papers.arxiv_2402_18647.DiamondNorm` | Diamond-norm distance (`diamondNormDiff`), data processing, Schmidt rank & decomposition (`schmidtRank`), real-weighted Hermitian tensor decompositions. |
| `Papers.arxiv_2402_18647.StinespringContinuity` | Von Neumann minimax (via Hahn–Banach separation) and Kretschmann–Schlingemann–Werner continuity of Stinespring dilations and complementary channels. |
| `Papers.arxiv_2402_18647.EntropyContinuity` | Winter's tight conditional entropy continuity (Theorem 1), quantum mutual information, data processing, monogamy $I(R:M) + I(R:M') \le 2 S(R)$, and Appendix A bound $I(Q:AR) \le I(Q:A) + 2 S(R)$. |
| `Papers.arxiv_2402_18647.NLQC` | One-round NLQC protocol carrier (`NLQCProtocol`), Definition 2 (`IsFRoutingCorrect`, `IsFRoutingDiamondCorrect`), entanglement cost infima (`fRoutingCostZero`, `fRoutingCostOne`, `fRoutingCostPerfect`), mid-protocol state factoring. |
| `Papers.arxiv_2402_18647.FRoutingTeleportation` | Explicit $(0, 0)$-diamond-correct teleportation $f$-routing protocol (`teleportFRoutingProtocol`) proving non-vacuity of $f$-routing cost infima. |
| `Papers.arxiv_2402_18647.FRouting` | Lemma 3, Definition 4, Lemma 5, Lemma 6, Equations `eq:rankbound` & `eq:rankboundnegation`, and Appendix A $\Omega(1)$ entanglement lower bounds (`appendix:trivialbounds`). |
| `Papers.arxiv_2402_18647.FBB84Defs` | Definition 7 (`IsFBB84Correct`), Hadamard-input symmetry (`fBB84Cost_not`), and explicit $0$-correct teleportation $f$-BB84 protocol (`teleportFBB84Protocol`). |
| `Papers.arxiv_2402_18647.FBB84` | Definition 8 (`fBB84StructureFn`), Lemma 9, Lemma 10, and Equation `eq:fBB84bound` plus its negation dual. |
| `Papers.arxiv_2402_18647.CDSDefs` | Definition 11 (`CDSProtocol`), explicit $(0, 0)$ one-time-pad CDS protocol, Definition 12 (`CDQSProtocol`), and Theorem 13 (`thm_cds_to_cdqs`). |
| `Papers.arxiv_2402_18647.CDS` | Theorem 14 (`thm_cdqs_and_fRouting`) and Section 3.3 CDS randomness lower bounds (`ppCDSRandomness`, `pcCDSRandomness`). |
| `Papers.arxiv_2402_18647.ConcreteFunctions` | Section 4 functions (`EQ`, `NEQ`, `GT`, `LT`, `DISJ` including Footnote 3, `INT`), exact zero-pattern ranks, public disproofs for $\neg\mathrm{GT}$/$\neg\mathrm{LT}$, full $n/4$ lower bounds, `table:FRbounds` $\Omega(1)$ bounds, and $n = 2$ non-vacuity witnesses. |

### Upstream Dependencies Reused

- **Mathlib**: matrix spectrum and functional calculus (`CFC.sqrt`), real binary entropy (`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`), geometric Hahn–Banach separation (`Mathlib.Analysis.LocallyConvex.Separation`), Lagrange interpolation and calculus.
- **TauCeti**: strong subadditivity of von Neumann entropy (`TauCeti.Analysis.Matrix.StrongSubadditivity`).
- **Cslib**: discrete probability mass functions (`Cslib.Probability.PMF`, `PMF.uniformOfFintype`).
- **CslibFrontier**: matrix rank factorization (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank`), quantum density matrices, partial traces, fidelity/trace-distance inequalities, Bell states, POVMs, Holevo/relative-entropy data processing, purification overlap, and Pauli twirling (`CslibFrontier.Foundations.Quantum.{DensityMatrix,Bell,Bipartite,PauliTwirl,POVM.Density}`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2402_18647` |
| :--- | :--- |
| Preliminaries: fidelity, Fuchs–van de Graaf, entropy, QMI (`main.tex:363–388`) | `Cslib.Quantum.rootFidelity`, `Cslib.Quantum.traceDistance`, `Cslib.Quantum.vonNeumannEntropy`, `rootFidelity_pureState_right`, `binaryEntropyBits`, `conditionalEntropy`, `quantumMutualInfo`, `quantumMutualInfo_eq_zero_iff`, `quantumMutualInfo_idTensor_le` |
| Theorem 1 (`eq:condentropycont`, `main.tex:390–399`) | `conditionalEntropy_continuity` |
| Definition 2 (`def:qubitfrouting`, `main.tex:530–551`) | `NLQCProtocol`, `IsFRoutingCorrect`, `IsFRoutingDiamondCorrect`, `fRoutingCost`, `fRoutingCostZero`, `fRoutingCostOne`, `fRoutingCostPerfect`, `teleportFRoutingProtocol`, `exists_fRoutingCorrect_zero_zero` |
| Lemma 3 (`lemma:f=0tensorproduct`, `main.tex:554–604`) | `midStateBob_eq_prod_of_perfect_alice`, `midStateBob_ne_prod_of_bob_recovery`, `midStateBob_ne_prod_of_bob_recovery_winter`, `midStateBob_eq_prod_iff` |
| Definition 4 (`def:structurefunction`, `main.tex:608–613`) | `fRoutingStructureFn`, `fRoutingStructureFnOne`, `MatchesZeroPattern`, `minZeroPatternRank` |
| Lemma 5 (`main.tex:616–621`) | `fRoutingStructureFn_eq_zero_iff` |
| Lemma 6 (`main.tex:625–661`) | `fRoutingStructureFn_eq_sum_prod`, `rank_fRoutingStructureFn_le`, `rank_fRoutingStructureFnOne_le` |
| Equations `eq:rankbound` & `eq:rankboundnegation` (`main.tex:665–674`) | `entanglementCost_ge_quarter_log_rank_zero`, `entanglementCost_ge_quarter_log_rank_one`, `fRoutingCostZero_ge_quarter_log_rank`, `fRoutingCostOne_ge_quarter_log_rank` |
| Definition 7 (`def:qubitfbb84`, `main.tex:680–695`) | `hadamard2`, `bb84Proj`, `IsFBB84Correct`, `fBB84Cost`, `fBB84CostPerfect`, `fBB84Cost_not`, `teleportFBB84Protocol`, `exists_fBB84Correct_zero` |
| Definition 8 (`main.tex:699–711`) | `postMeasAlice`, `postMeasBob`, `fBB84StructureFn` |
| Lemma 9 (`main.tex:713–745`) | `fBB84StructureFn_eq_zero_iff` |
| Lemma 10 (`main.tex:747–779`) | `fBB84StructureFn_eq_sum_prod`, `rank_fBB84StructureFn_le` |
| Equation `eq:fBB84bound` (`main.tex:782–785`) | `entanglementCost_ge_quarter_log_rank_fBB84`, `fBB84CostPerfect_ge_quarter_log_rank`, `fBB84CostPerfect_ge_quarter_log_rank_neg` |
| Definition 11 (`def:CDS`, `main.tex:796–817`) | `CDSProtocol`, `IsCDSCorrect`, `IsCDSSecure`, `cdsRandomness`, `ppCDSRandomness`, `pcCDSRandomness`, `otpCDSProtocol`, `exists_cds_zero_zero` |
| Definition 12 (`def:CDQS`, `main.tex:821–838`) | `CDQSProtocol`, `IsCDQSCorrect`, `IsCDQSSecure` |
| Theorem 13 (`thm:CDStoCDQS`, `main.tex:843–845`) | `cdsToCDQS`, `cds_to_cdqs_correct_sharp`, `cds_to_cdqs_correct`, `cds_to_cdqs_secure`, `thm_cds_to_cdqs` |
| Theorem 14 (`thm:CDQSandfRouting`, `main.tex:849–852`) | `fRoutingToCDQS`, `fRouting_to_cdqs`, `cdqsToFRouting`, `cdqs_to_fRouting`, `cdqsToFRouting_entanglementCost_le`, `cdqsToFRouting_msgCard_eq`, `cdqsToFRouting_msgQubits_le`, `thm_cdqs_and_fRouting` |
| Section 3.3 CDS randomness bounds (`main.tex:856–863`) | `ppCDSRandomness_ge_fRoutingCostZero`, `pcCDSRandomness_ge_fRoutingCostOne`, `ppCDSRandomness_ge_quarter_log_rank`, `pcCDSRandomness_ge_quarter_log_rank` |
| Section 4: `EQ` & `NEQ` (`main.tex:904–917`) | `eqFn`, `neqFn`, `minZeroPatternRank_eqFn`, `minZeroPatternRank_not_neqFn`, `fRoutingCostZero_eqFn_ge`, `fBB84CostPerfect_eqFn_ge`, `ppCDSRandomness_eqFn_ge`, `fRoutingCostOne_neqFn_ge`, `fBB84CostPerfect_neqFn_ge`, `pcCDSRandomness_neqFn_ge` |
| Section 4: `GT` & `LT` (`main.tex:926–940`) | `gtFn`, `ltFn`, `minZeroPatternRank_gtFn`, `minZeroPatternRank_ltFn`, `not_gtFn_rank_ne_two_pow`, `minZeroPatternRank_not_gtFn`, `not_ltFn_rank_ne_two_pow`, `minZeroPatternRank_not_ltFn`, `fRoutingCostZero_gtFn_ge`, `fBB84CostPerfect_gtFn_ge`, `ppCDSRandomness_gtFn_ge`, `fRoutingCostOne_gtFn_ge`, `pcCDSRandomness_gtFn_ge`, `fRoutingCostZero_ltFn_ge`, `fBB84CostPerfect_ltFn_ge`, `ppCDSRandomness_ltFn_ge`, `fRoutingCostOne_ltFn_ge`, `pcCDSRandomness_ltFn_ge` |
| Section 4: `DISJ` (incl. Footnote 3) & `INT` (`main.tex:948–956`) | `disjFn`, `intFn`, `minZeroPatternRank_disjFn`, `minZeroPatternRank_not_intFn`, `fRoutingCostZero_disjFn_ge`, `fBB84CostPerfect_disjFn_ge`, `ppCDSRandomness_disjFn_ge`, `fRoutingCostOne_intFn_ge`, `fBB84CostPerfect_intFn_ge`, `pcCDSRandomness_intFn_ge` |
| Appendix A (`appendix:trivialbounds`, `main.tex:981–1010`) & `table:FRbounds` $\Omega(1)$ entries (`main.tex:878–895`) | `fRouting_robust_entropy_lower_bound`, `fRouting_perfect_entropy_lower_bound`, `fRouting_one_sided_schmidtRank_ge_two`, `fRoutingCostOne_eqFn_ge_one`, `fRoutingCostZero_neqFn_ge_one`, `fRoutingCostOne_disjFn_ge_one`, `fRoutingCostZero_intFn_ge_one` |
| Joint-hypothesis non-vacuity witnesses ($n = 2$) | `nonvacuity_fRouting_eq2`, `nonvacuity_fBB84_disj2`, `nonvacuity_cds_cdqs_gt2` |

## Formalization Notes

1. **Rank of $\neg\mathrm{GT}_n$ and $\neg\mathrm{LT}_n$ in Section 4 (`main.tex:936–940`, `arXiv:2402.18647`):**
   The text remarks that the negation of $\mathrm{GT}_n$ (`x ≥ y`) is also full rank ($2^n$), and
   similarly for $\mathrm{LT}_n$ (`x ≤ y`). However, every real matrix $g$ matching the zero
   pattern of $\neg\mathrm{GT}_n$ vanishes identically on the last row ($x = 1\dots 1$, since
   $1\dots 1 \ge y$ for all $y$), and every real matrix matching $\neg\mathrm{LT}_n$ vanishes on the
   first row ($x = 0\dots 0$, since $0\dots 0 \le y$ for all $y$). Consequently, every such matrix
   has rank at most $2^n - 1 < 2^n$, and the exact minimum zero-pattern rank is $2^n - 1$ for all
   $n \in \mathbb{N}$; this is proved unconditionally under standard Lean axioms in
   `Papers.arxiv_2402_18647.not_gtFn_rank_ne_two_pow`,
   `Papers.arxiv_2402_18647.not_ltFn_rank_ne_two_pow`,
   `Papers.arxiv_2402_18647.minZeroPatternRank_not_gtFn`, and
   `Papers.arxiv_2402_18647.minZeroPatternRank_not_ltFn`.
   Importantly, the claimed lower bounds $FR_1(\mathrm{GT}_n) \ge n/4$, $FR_1(\mathrm{LT}_n) \ge n/4$,
   $pc\overline{\mathrm{CDS}}(\mathrm{GT}_n) \ge n/4$, and $pc\overline{\mathrm{CDS}}(\mathrm{LT}_n) \ge n/4$
   all still hold unconditionally for every $n \in \mathbb{N}$
   (`fRoutingCostOne_gtFn_ge`, `fRoutingCostOne_ltFn_ge`, `pcCDSRandomness_gtFn_ge`,
   `pcCDSRandomness_ltFn_ge`): for $n \ge 2$, any integer $d_E$ satisfies $d_E^4 \bmod 4 \in \{0, 1\}$
   whereas $(2^n - 1) \bmod 4 = 3$, so $2^n - 1 \le d_E^4$ forces $2^n \le d_E^4$
   (`two_pow_le_pow_four_of_sub_one_le`); and for $n = 1$, Appendix A
   (`fRouting_one_sided_schmidtRank_ge_two`) yields $d_E \ge 2$, giving entanglement cost $\ge 1 \ge 1/4$.

2. **Definition 7 (`def:qubitfbb84`, `main.tex:691`, `arXiv:2402.18647`):**
   Equation (19) prints $\operatorname{tr}(\Pi^{f(x,y),b}_R \otimes \Lambda^{x,y,b}_M \otimes \Lambda^{x,y,b}_M \rho_{RMM'}) \ge 1 - \epsilon$,
   omitting the sum over outcomes $b \in \{0, 1\}$ and repeating the register subscript $M$ in place of $M'$.
   Following the accompanying prose ("Alice and Bob succeed when they both obtain the same outcome as
   the referee"), `Papers.arxiv_2402_18647.IsFBB84Correct` formalizes the intended probability
   $\sum_{b \in \{0,1\}} \operatorname{tr}((\Pi^{f(x,y),b}_R \otimes \Lambda^{x,y,b}_M \otimes \Lambda^{x,y,b}_{M'}) \rho_{RMM'}) \ge 1 - \epsilon$.

3. **Minor typographical slips in the proof of Lemma 3 (`lemma:f=0tensorproduct`, `main.tex:560, 595, 600, 603`, `arXiv:2402.18647`):**
   In the printed proof, line 560 writes $\mathcal{D}^{x,y}_{M'\to Q} \circ \operatorname{tr}_M$
   where Alice's recovery channel $\mathcal{D}^{x,y}_{M\to Q} \circ \operatorname{tr}_{M'}$ is intended;
   line 595 reverses the sign in $S(R|Q)_{\Psi^+} - S(R|Q)_\sigma$; line 600 prints `$+$` instead of
   `$-$` before $(1+\mu) h(\mu/(1+\mu))$; and line 603 writes $\epsilon_1 > \epsilon_1^*$ where
   $\epsilon_1 < \epsilon_1^*$ is meant. The statement of Lemma 3 holds faithfully under both Winter's
   entropic threshold (`midStateBob_ne_prod_of_bob_recovery_winter`) and the sharp fidelity threshold
   $\epsilon_1 < 1 - 1/|Q|$ (`midStateBob_ne_prod_of_bob_recovery`, `midStateBob_eq_prod_iff`).

4. **Norm and error-parameter conventions in Section 3.3 (`main.tex:804–863`, `arXiv:2402.18647`):**
   Matching Definitions 11–12 and Theorems 13–14 verbatim, classical $\ell^1$ distance and quantum
   diamond-norm distance are defined without the $1/2$ factor ($\|P - Q\|_1 = \sum_m |P(m) - Q(m)|$,
   $\|\Phi - \Psi\|_\diamond = \sup_\rho \|(\mathrm{id} \otimes (\Phi - \Psi))(\rho)\|_1$).
   Using `cds_to_cdqs_correct_sharp` ($2\epsilon$-correctness in un-halved diamond norm) and
   `isFRoutingCorrect_half_of_diamond`, `ppCDSRandomness_ge_fRoutingCostZero` holds for all
   $0 \le \epsilon \le 1/20$, `pcCDSRandomness_ge_fRoutingCostOne` holds for all $0 \le \delta \le 1/400$,
   `ppCDSRandomness_ge_quarter_log_rank` holds for all $0 \le \epsilon < 1/2$, and
   `pcCDSRandomness_ge_quarter_log_rank` holds for all $0 \le \delta < 1/4$.
