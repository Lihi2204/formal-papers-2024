# Li-Yorke Chaotic Weighted Composition Operators (`arXiv:2407.19091`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nilson C. Bernardes and Fernanda M. Vasconcellos, *"Li-Yorke Chaotic Weighted Composition Operators"* (`arXiv:2407.19091`; RACSAM 119 (2025), no. 1, Paper No. 13, 22 pp).

All declarations live inside `namespace Papers.arxiv_2407_19091` and build cleanly with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems. Every compiled theorem, proposition, lemma, corollary, example, and mathematical remark in `main.tex` is formalized in full on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Li-Yorke Chaotic Weighted Composition Operators*
- **Author(s)**: Nilson C. Bernardes, Fernanda M. Vasconcellos
- **Copyright**: Copyright © 2024 Nilson C. Bernardes, Fernanda M. Vasconcellos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19091 (`arXiv:2407.19091v2`); RACSAM 119 (2025), no.1, Paper No. 13, 22 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv_2407_19091.lean` — Top-level entry point re-exporting all six paper modules.
- `Papers/arxiv_2407_19091/C0WeightedComp.lean` — Section 2 weighted and unweighted composition operators on $C_0(X, \mathbb{K})$ (`ZeroAtInftyContinuousMap X 𝕜`), including multiplier boundedness, `Condition1`, `mainLYCX`, `not_isLiYorkeChaotic_compC0Op`, and the liminf/closure refinement (`mainLYCX_iff_liminf_closure`).
- `Papers/arxiv_2407_19091/C0Shifts.lean` — Section 2 shift corollaries `corLYCX1` ($c_0(\mathbb{N})$), `corLYCX2` ($c_0(\mathbb{Z})$, nonzero weights), `remarkLYCX` (without nonzero weight assumptions), and separation witnesses.
- `Papers/arxiv_2407_19091/LpWeightedComp.lean` — Section 3 semifinite multiplier characterization, non-semifinite counterexample, bimeasurability, `LpBoundednessCondition`, `weightedCompLpOp`, `lemmaC`, `mainLY`, `mainLY_iff_liminf`, `compLpOp`, `corLY1`, `remarkLY2`, and non-vacuity witnesses on $L^p(\mu)$.
- `Papers/arxiv_2407_19091/LpShifts.lean` — Section 3 shift corollaries `corLY2` ($\ell^p(\mathbb{N})$), `corLY3` ($\ell^p(\mathbb{Z})$, nonzero weights), `remarkLY3` (without nonzero weight assumptions), and separation witnesses.
- `Papers/arxiv_2407_19091/FrechetShiftChaos.lean` — Section 4 Fréchet-space trichotomy (`trichotomy_exclusive`, `trichotomy_disj`), Parts (A)–(B), remark on generically Li-Yorke chaotic operators, `uwbs`, `bwbs`, `bwbsThm`, unweighted shift examples on $c_0$, $\ell^p$, $\ell^2(\mathbb{Z})$, and $\mathbb{K}^\mathbb{N}/\mathbb{K}^\mathbb{Z}$, and the densely Li-Yorke chaotic non-hypercyclic shift on weighted $\ell^p(\mathbb{Z}, \nu)$.
- `Papers/arxiv_2407_19091/KotheShiftChaos.lean` — Section 4 matrix-entry characterizations `kotheLYT1` and `kotheLYT2` on Köthe sequence spaces $\lambda_p(A, \mathbb{N})$ and $\lambda_p(A, \mathbb{Z})$ ($p \in \{0\} \cup [1, \infty)$), dense Li-Yorke chaos equivalents, specialization to `constOneMatrix` (`example1_*`), and the rapidly decreasing sequence space $s(\mathbb{Z})$ counterexample (`example2_rapidlyDecreasing_liYorke_not_hypercyclic`).
- Reusable prerequisite library leaf: `PaperLib/Dynamics/LinearDynamics/Chaos/LiYorke.lean` (metrics/Fréchet spaces/linear dynamics definitions and characterizations of Li-Yorke chaos, irregular/semi-irregular vectors, dense and generic Li-Yorke chaos).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| §1 Linear Li-Yorke definitions & irregular vector equivalence (lines 164–182) | `Dynamics.IsLiYorkePair`, `Dynamics.IsLiYorkeChaotic`, `Dynamics.IsSemiIrregularVector`, `Dynamics.IsIrregularVector`, `Dynamics.isLiYorkeChaotic_iff_exists_isIrregularVector` (in `PaperLib.Dynamics.LinearDynamics.Chaos.LiYorke`) |
| §2 Multiplier characterization (\eqref{wf1}, lines 234–238) & \eqref{Condition1} / $C_{w,f}$ / $C_f$ (lines 239–268) | `isContinuousMul_c0_iff`, `Condition1`, `weightedComp_c0_iff`, `weightedCompC0Op`, `isProperMap_iff_continuous_and_condition1_const_one`, `compC0Op`, `c0_weight_properties` |
| §2 Theorem `MainLYCX` (lines 273–331) | `mainLYCX`, `mainLYCX_ennreal`, `exists_liYorkeChaotic_weightedCompC0Op`, `exists_not_liYorkeChaotic_weightedCompC0Op` |
| §2 Unweighted composition corollary (lines 333–335) | `not_isLiYorkeChaotic_compC0Op` |
| §2 Remark on `(A')` and `(C)` (lines 337–363) | `mainLYCX_iff_liminf_closure` |
| §2 Corollary `CorLYCX1` & \eqref{EqLYCX1} (lines 365–385) | `c0UniShiftOp`, `corLYCX1`, `corLYCX1_ennreal`, `exists_isLiYorkeChaotic_c0UniShiftOp`, `exists_not_isLiYorkeChaotic_c0UniShiftOp` |
| §2 Corollary `CorLYCX2` (lines 389–422) | `c0BiShiftOp`, `corLYCX2`, `corLYCX2_real`, `exists_isLiYorkeChaotic_c0BiShiftOp_caseI`, `exists_not_isLiYorkeChaotic_c0BiShiftOp` |
| §2 Remark `RemarkLYCX` (lines 426–494) | `betaNeg`, `betaPos`, `remarkLYCX`, `exists_isLiYorkeChaotic_c0BiShiftOp_caseII`, `exists_zero_weight_corLYCX2_conditions_not_liYorkeChaotic` |
| §3 Semifinite multiplier proposition (lines 513–542) | `memLp_mul_iff_memLp_top` |
| §3 Non-semifinite remark (lines 544–553) | `nonSemifiniteWeight`, `memLp_mul_of_infinite_measure_singletons`, `non_semifinite_wf2_counterexample` |
| §3 Boundedness, `LemmaC` & Theorem `MainLY` (lines 555–659) | `IsBimeasurable`, `LpBoundednessCondition`, `weightedCompLpOp`, `exists_weightedCompLpOp_iff`, `lemmaC`, `mainLY`, `exists_liYorkeChaotic_weightedCompLpOp`, `exists_not_liYorkeChaotic_weightedCompLpOp` |
| §3 Remark `RemarkLY1` (lines 661–676) | `mainLY_iff_liminf` |
| §3 Corollary `CorLY1` (lines 680–689) | `compLpOp`, `corLY1` |
| §3 Remark `RemarkLY2` (lines 691–696) | `remarkLY2` |
| §3 Corollary `CorLY2` & \eqref{EqLY4} (lines 698–718) | `lpUniShiftOp`, `corLY2`, `corLY2_ennreal`, `exists_isLiYorkeChaotic_lpUniShiftOp`, `exists_not_isLiYorkeChaotic_lpUniShiftOp` |
| §3 Corollary `CorLY3` (lines 722–755) | `lpBiShiftOp`, `corLY3`, `corLY3_real`, `exists_isLiYorkeChaotic_lpBiShiftOp`, `exists_not_isLiYorkeChaotic_lpBiShiftOp` |
| §3 Remark `RemarkLY3` (lines 759–830) | `remarkLY3`, `exists_zero_weight_corLY3_conditions_not_liYorkeChaotic` |
| §4 Theorem `Trichotomy` (lines 869–914) | `trichotomy_exclusive`, `trichotomy_disj`, `isLiYorkeChaotic_of_not_isClosed_nullOrbitSet`, `isDenselyLiYorkeChaotic_of_dense_not_isClosed_nullOrbitSet` |
| §4 Remark on converses of (A)–(B) (lines 916–919) | `isClosed_nullOrbitSet_of_isGenericallyLiYorkeChaotic` |
| §4 Corollary `UWBS` & unweighted remarks (lines 921–945) | `paperUniShift`, `uwbs`, `uwbs_isLiYorkeChaotic_iff`, `uwbs_isDenselyLiYorkeChaotic_iff`, `unweighted_uwbs_c0_not_liYorke`, `unweighted_uwbs_lp_not_liYorke`, `unweighted_uwbs_pi_denselyLiYorke` |
| §4 Corollary `BWBS` & $\ell^2(\mathbb{Z})$ remark (lines 947–986) | `paperBiShift`, `bwbs`, `unweighted_l2_neither` |
| §4 Theorem `BWBSThm` & $\ell^p(\mathbb{Z},\nu)$ example (lines 988–1053) | `bwbsThm`, `bwbsThm_isDenselyLiYorkeChaotic_iff`, `unweighted_bwbs_lp_neither`, `unweighted_bwbs_c0_not_liYorke`, `unweighted_bwbs_pi_denselyLiYorke`, `nuWeight`, `weightedLp_liYorke_not_hypercyclic` |
| §4 Theorem `Kothe-LY-T1` (lines 1097–1106) | `kotheLYT1`, `kotheLYT1_isDenselyLiYorkeChaotic_iff` |
| §4 Theorem `Kothe-LY-T2` (lines 1110–1247) | `kotheLYT2`, `kotheLYT2_isDenselyLiYorkeChaotic_iff` |
| §4 Example 1 ($c_0$ and $\ell^p$ via Köthe spaces, lines 1257–1267) | `example1_c0UniShiftOp`, `example1_c0BiShiftOp`, `example1_lpUniShiftOp`, `example1_lpBiShiftOp` |
| §4 Example 2 ($s(\mathbb{Z})$, lines 1269–1305) | `example2Weight`, `example2_bwDefined`, `example2_rapidlyDecreasing_liYorke_not_hypercyclic` |

## Indexing and Mathematical Conventions

- **Unilateral indices (`ℕ` vs. `1`-based $\mathbb{N}$)**: Lean's `ℕ = {0, 1, ...}` indexes the 1-based canonical basis $(e_1, e_2, \dots)$, with shift formula $(B_w x)_j = w_j x_{j+1}$.
- **Extended-real norms & unbounded suprema**: Subset supremum norms on $C_0(X)$ and block-product suprema in $c_0$, $\ell^p$, and $\lambda_p(A, J)$ use `ℝ≥0∞` (with `⊤` denoting $\infty$ and `0` on empty sets) or `¬ BddAbove (Set.range ...)` to avoid totalized-default artifacts.
