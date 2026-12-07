# Economic Lot-Sizing with Piecewise Linear Production Costs (`arXiv:2403.16314`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kleitos Papadopoulos, *"A Novel exact algorithm for economic
lot-sizing with piecewise linear production costs"* (`arXiv:2403.16314`), proving exact optimality
and unconditional `O(T^{m+2})` time complexity of Algorithm 1 under standard Lean axioms.

## Source & Attribution

- **Title**: *A Novel exact algorithm for economic lot-sizing with piecewise linear production costs*
- **Author(s)**: Kleitos Papadopoulos
- **Copyright**: Copyright © 2024 Kleitos Papadopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16314 (`arXiv:2403.16314v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope, Indexing & Cost Model

All declarations live in `namespace Papers.arxiv_2403_16314` and are exported by
[Papers/arxiv_2403_16314.lean](Papers/arxiv_2403_16314/).

- **Zero-indexed conventions**: Planning periods `1, ..., T` in the paper are represented by
  `Fin T` (`0, ..., T - 1`). Sub-horizons use half-open integer intervals `[u, v)` (`0 ≤ u ≤ v ≤ T`)
  with cumulative demand `cumDemand d u v = ∑ k ∈ Finset.Ico u v, d k`. Stationary breakpoints are
  `0 = B 0 < B 1 < ... < B m` with uncapacitated top interval `(B m, +∞)` (`B.upper (Fin.last m) = ⊤`).
  Extended costs take values in `WithTop ℝ`.
- **Complexity model**: All algorithmic routines run in `Cslib.Algorithms.Lean.TimeM ℕ`
  (reusing `Cslib.Algorithms.Lean.TimeM` and `Cslib.Algorithms.Lean.MergeSort.MergeSort` from
  `CSLib`), charging explicit integer ticks for comparisons, arithmetic, deque operations,
  rebalancing, and merges. Every complexity theorem (`lemma3_sorting`, `sweepFixedT_time_le`,
  `algorithm1_time_le`, `algorithm1_time_isBigO`) is proved unconditionally for all `T, m : ℕ`
  and all instances, with explicit polynomial constants as well as `Asymptotics.IsBigO` forms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2403_16314/Defs.lean) | Breakpoints, `ELSPCInstance`, `ELSPLInstance`, feasibility, regeneration/fractional periods, arrangement vectors (`ArrVec`, `PiK`, `PiLe`, `hatPiPrime`, `tildePiPrime`), stars-and-bars bounds |
| [Swoveland.lean](Papers/arxiv_2403_16314/Swoveland.lean) | Existence of optimal schedules (`exists_isOptimalSchedule`), **Lemma 1** (`swoveland_lemma`), and formalization-note counterexamples |
| [DynamicProgram.lean](Papers/arxiv_2403_16314/DynamicProgram.lean) | Section 4 DP tables (`fBar`, `fHat`, `phi`, `psi`, `Psi`) and optimality of `DP₁` (`Psi_zero_eq_optimal`) |
| [Dominance.lean](Papers/arxiv_2403_16314/Dominance.lean) | Section 5 functions (`hatI`, `tildeI`, `F_func`, `G_func`, `VSet`, `varphiPos`), **Lemma 2** (`ou_dominance`), Eq. (18) (`varphiPos_eq_min_VSet`), Appendix B decomposition (`Psi_eq_min_cases`), and counterexamples |
| [VectorSorting.lean](Papers/arxiv_2403_16314/VectorSorting.lean) | Deterministic enumerators (`enumPiK`, `enumPiLe`, `enumZeroCoord`), shift-and-merge sorting (`sortAllHat`, `sortAllTilde`, `sortAllVectors`), and **Lemma 3** (`lemma3_sorting`, `lemma3_sorting_isBigO`) |
| [MonotoneDeque.lean](Papers/arxiv_2403_16314/MonotoneDeque.lean) | Purely functional `O(1)`-amortized balanced deques (`BalDeque`) and monotone minimum queues (`MonoDequeInv`, `pushBackMono`, `popFrontLe`, `minValMono`) in `TimeM ℕ` |
| [MonotoneRebordering.lean](Papers/arxiv_2403_16314/MonotoneRebordering.lean) | Section 5.1 bucket structures (`BucketState`, `FullBucketInv`) and monotonic rebordering sweep (`sweepFixedT`, `sweepFixedT_correct`, `sweepFixedT_time_le`, `sweepFixedT_time_le_pow`) |
| [Algorithm.lean](Papers/arxiv_2403_16314/Algorithm.lean) | Step 1 DP tables (`computeFBarTable`, `computeFHatTable`), Step 3 loop (`computeMu`, `computeGTable`, `alg3Loop`), **Algorithm 1** (`algorithm1`), **Theorem 4** (`algorithm1_correct`, `algorithm1_solves_elspl`, `algorithm1_time_le`, `algorithm1_time_isBigO`), and joint non-vacuity witness (`elspl_joint_nonvacuity_witness`) |

## Correspondence with Source Paper (`main.tex`)

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2403_16314.*`) | Notes |
| :--- | :--- | :--- |
| ELS-PL / ELS-PC program (1)–(4) (`main.tex:155-166`) | `ELSPCInstance`, `ELSPLInstance`, `FeasibleSchedule`, `totalCost`, `IsOptimalSchedule` | Half-open `[0, T)` indexing; `I_0 = I_T = 0` |
| Regeneration, breakpoint & fractional periods (`main.tex:211-217`) | `IsRegenPoint`, `ConsecutiveRegen`, `IsProductionPeriod`, `IsBreakpointPeriod`, `IsFractionalPeriod`, `HasAtMostOneFractionalBetweenRegen` | Direct 1:1 definitions |
| **Lemma 1** (Swoveland 1975, `main.tex:219-221`) | `exists_isOptimalSchedule`, `swoveland_lemma` | Sharp repair under `0 ≤ ∑ d_j`, `IsLowerSemicontAtBreakpoints`, uncapacitated top piece; see Formalization Notes |
| `DP₁`, Eq. (5) & optimality (`main.tex:223-237`) | `Psi`, `Psi_top`, `Psi_step`, `Psi_zero_eq_optimal` | Proves `Ψ_0` equals exact optimal cost of (1)–(4) |
| Arrangement vectors `Π_k`, `ν`, `ω`, `Π̂'_t`, `Π̃'_t` (`main.tex:243-264, 361-362`) | `ArrVec`, `nu`, `omega`, `PiK`, `PiLe`, `hatPiPrime`, `tildePiPrime`, `card_PiK`, `card_PiLe` | Stars-and-bars identities and polynomial bounds |
| Forward/backward DP Eqs. (6)–(10) (`main.tex:271-303`) | `fBar`, `fBar_self`, `fBar_succ`, `fHat`, `fHat_self`, `fHat_step`, `computeFBarTable`, `computeFHatTable` | Exact DP semantics + bottom-up `O((m+1) T^{m+2})` computation |
| Sub-problem Eqs. (11)–(12) (`main.tex:310-320`) | `phi`, `psi`, `psi_eq_inf` | Linked to sub-horizon schedules via `fBar_le_subCost` / `exists_schedule_eq_fBar` |
| Eqs. (13)–(17) & `V_{u,t}^ℓ(n)` (`main.tex:335-408`) | `varphiVec`, `varphiPos`, `hatI`, `tildeI`, `F_func`, `G_func`, `VSet`, `mem_VSet_border_iff` | Includes `borderOffset_eq_tildeI_sub` linking `VSet` to `Ĩ_t` |
| **Lemma 2** (Ou 2017, `main.tex:419-421`) | `ou_dominance`, `phi_add_Psi_eq_add_G` | Exact dominance on each `VSet` bucket |
| **Lemma 3** (`main.tex:437-452`) | `sortAllHat`, `sortAllTilde`, `sortAllVectors`, `lemma3_sorting`, `lemma3_sorting_isBigO` | Shift-and-merge built on `Cslib`'s `MergeSort` (`≤ (6m+12)(T+1)^{m+2}`) |
| Section 5.1 monotonic rebordering & Eq. (18) (`main.tex:467-544`) | `BalDeque`, `MonoDequeInv`, `BucketState`, `FullBucketInv`, `varphiPos_eq_min_VSet`, `sweepFixedT`, `sweepFixedT_correct`, `sweepFixedT_time_le`, `sweepFixedT_time_le_pow` | Repaired Eq. (18) ranges over all `m + 1` pieces `ℓ ∈ Fin (m + 1)`; see Formalization Notes |
| **Theorem 4** & **Algorithm 1** (`main.tex:546-592`) | `algorithm1`, `algorithm1_correct`, `algorithm1_solves_elspl`, `algorithm1_time_le`, `algorithm1_time_isBigO` | Exact optimality + `≤ (134m+157)(T+1)^{m+2}` (`O(T^{m+2})`) |
| Appendix B boundary cases (`main.tex:614-629`) | `caseB1`, `caseB2`, `caseB3`, `Mu`, `Psi_last`, `Psi_eq_min_cases`, `computeMu` | Repaired Appendix B Eq. 3 uses `Π_{v - (u + 1)}`; see Formalization Notes |
| Non-degenerate joint non-vacuity witness | `elspl_joint_nonvacuity_witness` | Concrete `T = 3, m = 2` instance with strictly positive demands and cost |

## Formalization Notes

During formalization of `arXiv:2403.16314`, three concrete statement-level discrepancies were
identified in the compiled source (`main.tex`). Each is backed by
a compiling counterexample theorem under standard Lean axioms and repaired sharply so that all
downstream results hold unconditionally:

1. **Lemma 1 (Swoveland's Lemma, `main.tex:219-221`) — right lower semicontinuity and uncapacitated top interval**:
   - The paper defines `P_j(x)` on half-open intervals `(B_{ℓ-1}, B_ℓ]` (`main.tex:158`) and also
     mentions `P_j(x) = +∞` for `x > B_{m+1}` (`main.tex:260`), without explicitly stating right
     lower semicontinuity at breakpoints or taking `B_{m+1} = +∞` (or including `B_{m+1}` among
     breakpoint periods in `main.tex:215-217`).
   - Without right lower semicontinuity (`IsLowerSemicontAtBreakpoints`), an optimal schedule can
     exist while failing Swoveland's property: on `counterexampleNoLscInstance` (`T = 2, m = 2`,
     `B = (0, 1, 2)`, strictly positive demands `d = (1, 2)`, zero inventory costs, and strictly
     positive setup/unit costs `s = (10, 1, 10)`, `p = (1, 1, 1)` violating right lower
     semicontinuity at `B_1 = 1`), an optimal schedule exists (`X = (3/2, 3/2)` with cost `5`), yet
     every optimal schedule has two fractional periods between consecutive regeneration points `0`
     and `2`, as verified by `Papers.arxiv_2403_16314.lemma1_counterexample_no_lsc` in
     [Swoveland.lean](Papers/arxiv_2403_16314/Swoveland.lean).
   - With a finite upper production cap `B_{m+1}` excluded from `{B_0, ..., B_m}`, feasible
     schedules can be forced to produce strictly fractionally in multiple periods between
     consecutive regeneration points: for `T = 2, m = 1`, `B = (0, 2)`, cap `X_j ≤ 5`, and
     `d = (4, 6)`, the unique feasible schedule `X = (5, 5)` has `ConsecutiveRegen d X 0 2` with
     both periods `0` and `1` fractional relative to `{0, 2}`, as verified by
     `Papers.arxiv_2403_16314.lemma1_counterexample_finite_cap` in
     [Swoveland.lean](Papers/arxiv_2403_16314/Swoveland.lean).
   - Under `0 ≤ ∑ j, inst.demand j`, `inst.IsLowerSemicontAtBreakpoints`, and uncapacitated top
     interval `(B_m, +∞)`, both optimal existence (`exists_isOptimalSchedule`) and Swoveland's
     property (`swoveland_lemma`) hold in full generality.

2. **Appendix B, third equation (`main.tex:628`) — index shift `Π_{v - u - 1}` vs. `Π_{v - u}`**:
   - For the boundary case `t = u < v`, periods `u + 1, ..., v` contain `v - u` breakpoint periods
     (in 0-indexed half-open `[u, v)` with `u + 1 < v`, periods `u + 1, ..., v - 1` have length
     `v - (u + 1)`). The literal subscript `Π_{v - u - 1}` in `main.tex:628` (0-indexed
     `Π_{v - u - 2}`) is off by one and can miss the true optimal schedule when `v = u + 2`,
     yielding cost `12` instead of the optimal `Ψ_0 = 2`, as verified by
     `Papers.arxiv_2403_16314.appendixB_eq3_counterexample` in [Dominance.lean](Papers/arxiv_2403_16314/Dominance.lean).
   - Repairing the index to `Π_{v - (u + 1)}` (`caseB3`) restores exact equality
     `Psi_eq_min_cases` (`Ψ_u = min M_u (interiorMin u)`).

3. **Eq. (18) and Section 5.1 (`main.tex:480, 527`) — omitted top piece `ℓ = m + 1`**:
   - While `P_j` and `G_{t, ℓ}` are defined over `ℓ ∈ {1, ..., m + 1}` (`main.tex:158, 380, 511`),
     Eq. (18) (`main.tex:527`) and the rebordering discussion (`main.tex:480, 521`) restrict the
     index to `i = 1, ..., m`, omitting the top piece `m + 1` (interval `(B_m, +∞)`). When the
     unique optimal fractional quantity satisfies `X_t > B_m`, restricting to `1, ..., m` produces
     empty buckets (infimum `⊤`), as verified by
     `Papers.arxiv_2403_16314.eq18_omitted_top_piece_counterexample` in
     [Dominance.lean](Papers/arxiv_2403_16314/Dominance.lean).
   - Extending Eq. (18) and the bucket structures in [MonotoneRebordering.lean](Papers/arxiv_2403_16314/MonotoneRebordering.lean)
     to all `m + 1` pieces (`Fin (m + 1)`) restores exactness (`varphiPos_eq_min_VSet`,
     `sweepFixedT_correct`, `algorithm1_correct`) while preserving the `O(T^{m+2})` complexity.

Minor notational clarifications adopted quietly across the formalization: `I_N = 0` in constraint
(3) (`main.tex:164`) stands for `I_T = 0`; the standing nonnegative-demand assumption `d_j ≥ 0` is
made explicit in `Psi_eq_min_cases`, `algorithm1_correct`, and `algorithm1_solves_elspl`; the
sign/offset conventions for `Ĩ_t(n)` (`main.tex:370` vs. `452, 488`) are unified via
`tildeI` and `borderOffset_eq_tildeI_sub`; and `D(u, T)` in Step 3.2.1 (`main.tex:568`) refers
to `D(u', T)` for `u' = t - ν(n)`.
