# Pediatric Vaccine Tender Scheduling in Low- and Middle-Income Countries (`arXiv:2403.07755v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Nicholas Uhorchak, Ruben A. Proano, Sandra Eksioglu, Fatih Cengil, and Burak Eksioglu, *"Pediatric vaccine tender scheduling in low- and middle-income countries"* (`arXiv:2403.07755v1`, `IISE_Short_paper_19FEB24.tex`). Both discrepancies satisfy all standing assumptions of the manuscript and are accompanied by verified Lean counterexamples and repaired constraint definitions in [`FeasibilityAndErrata.lean`](Papers/arxiv_2403_07755/FeasibilityAndErrata.lean).

---

### 1. Unfiltered Horizon-Coverage Sum (`Section 2`, line 115)

#### Source Statement
In Section 2 (`IISE_Short_paper_19FEB24.tex`, line 115), the manuscript states the tender-coverage constraint for each antigen $a \in \mathcal{A}$ and planning period $l \in \mathcal{T}$ as:
$$\sum_{t = \max\{1, l - 4\}}^{l} \sum_{\tau \in \mathcal{T}_t'} F_{at\tau} \ge 1, \qquad \forall a \in \mathcal{A},\; l \in \mathcal{T}.$$

#### Note
The inner summation over $\tau \in \mathcal{T}_t' = \{t, t + 1, \dots, \min\{t + 4, |\mathcal{T}|\}\}$ omits the lower bound $\tau \ge l$. As a result, any tender starting at period $t \in [\max\{1, l - 4\}, l]$ and ending at period $\tau < l$ has already expired before period $l$, yet its indicator $F_{at\tau} = 1$ continues to contribute to the sum in period $l$ (and in subsequent periods up to $\min\{t + 4, |\mathcal{T}|\}$).

Consequently, a schedule can satisfy `\label{eq:1ab-newa}` and every other manuscript constraint while leaving periods uncovered by any active tender—and because fewer active tenders incur lower tender initiation and production setup costs, such uncovered schedules can achieve a strictly lower objective value than any schedule covering every period.

#### Verified Lean Counterexamples & Repair
- **2-period counterexample**: On the single-antigen, single-vaccine, single-producer network (`unitSupplyNetwork`, `unitParams 2 5`), the schedule `shortTenderSchedule2` initiates a single 1-year tender $[1, 1]$ ($F_{a,1,1} = 1$, $F_{a,2,2} = 0$). It satisfies every manuscript MINLP constraint (`shortTenderSchedule2_feasible`), yet has no active tender covering period $l = 2$ (`not_hasActiveTenderAt_shortTenderSchedule2`, `not_isRepairedMINLPFeasible_shortTenderSchedule2`).
- **10-period strict suboptimality counterexample**: Over a 10-period horizon (`unitParams 10 (1 / 5)`), `shortTenderSchedule10` schedules only two 1-year tenders $[1, 1]$ and $[6, 6]$, satisfying all manuscript constraints (`shortTenderSchedule10_feasible`) while leaving periods $2, 3, 4, 5, 7, 8, 9, 10$ uncovered (`not_hasActiveTenderAt_shortTenderSchedule10`) and achieving a strictly smaller objective value than the active-covering schedule `repairedTenderSchedule10` (`shortTenderSchedule10_strictly_better_than_repaired`).
- **Formalization**: Restrict the inner sum to tenders still active in period $l$, i.e., $\tau \in \mathcal{T}_t'$ with $\tau \ge l$:
  $$\sum_{t = \max\{1, l - 4\}}^{l} \sum_{\substack{\tau \in \mathcal{T}_t' \\ \tau \ge l}} F_{at\tau} \ge 1.$$
  This repaired constraint is formalized as `MeetsActiveHorizonCoverage` (and shown equivalent to `∀ l ∈ horizonSet params.horizon, HasActiveTenderAt params sched a l` in `meetsActiveHorizonCoverage_iff_forall_hasActiveTenderAt`).

---

### 2. Aggregate vs. Per-Period Tender Supply (`Section 2`, line 113)

#### Source Statement
In Section 2 (`IISE_Short_paper_19FEB24.tex`, line 113), the manuscript links tender duration to producer activity via the multi-period aggregate inequality:
$$(\tau - t + 1) F_{at\tau} \le \sum_{p \in \mathcal{P}_a} \sum_{l = t}^{\tau} Y_{pl}, \qquad \forall a \in \mathcal{A},\; t \in \mathcal{T},\; \tau \in \mathcal{T}_t'.$$

#### Note
The prose in Section 2 states that *"if a tender takes place between years $t$ through $\tau$, at least one producer should supply vaccines during this period."* When $|\mathcal{P}_a| \le 1$, the aggregate inequality is equivalent to requiring $\sum_{p \in \mathcal{P}_a} Y_{pl} \ge F_{at\tau}$ in every period $l \in \{t, \dots, \tau\}$ (`meetsStrictTenderSupply_of_card_le_one`). However, whenever $|\mathcal{P}_a| \ge 2$, multiple producers operating simultaneously during a subset of periods can compensate for periods in which no producer operates at all.

#### Verified Lean Counterexample & Repair
- **2-producer counterexample**: On the 1-antigen, 1-vaccine, 2-producer network (`twoProducerNetwork`, `twoProducerParams`), `twoProducerSchedule` schedules a 2-period tender $[1, 2]$ ($F_{a,1,2} = 1$) in which both producers operate in period 1 ($Y_{p_1, 1} = Y_{p_2, 1} = 1$) and both shut down in period 2 ($Y_{p_1, 2} = Y_{p_2, 2} = 0$). Because $(2 - 1 + 1) \cdot 1 = 2 \le (1 + 0) + (1 + 0) = 2$, `twoProducerSchedule` satisfies `\label{eq:tender}` and all repaired MINLP constraints (`twoProducerSupplyGap_witness`), even though zero producers operate during period $l = 2$.
- **Formalization**: Enforce per-period producer activity for every period $l \in \{t, \dots, \tau\}$:
  $$F_{at\tau} \le \sum_{p \in \mathcal{P}_a} Y_{pl}, \qquad \forall a \in \mathcal{A},\; t \in \mathcal{T},\; \tau \in \mathcal{T}_t',\; l \in \{t, \dots, \tau\},$$
  formalized as `MeetsStrictTenderSupply`, which implies `MeetsTenderSupply` (`MeetsStrictTenderSupply.toMeetsTenderSupply`) and coincides with `MeetsTenderSupply` whenever $|\mathcal{P}_a| \le 1$.

## Source & Attribution

- **Title**: *Pediatric vaccine tender scheduling in low- and middle-income countries*
- **Author(s)**: Nicholas Uhorchak, Ruben A. Proano, Sandra Eksioglu, Fatih Cengil, Burak Eksioglu
- **Copyright**: Copyright © 2024 Nicholas Uhorchak, Ruben A. Proano, Sandra Eksioglu, Fatih Cengil, Burak Eksioglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.07755 (`arXiv:2403.07755v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of `arXiv:2403.07755v1` (`IISE_Short_paper_19FEB24.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - **Section 2 (MINLP Model & McCormick Linearization)**: Full multi-period mixed-integer nonlinear programming (MINLP) model (`\label{obj}` and `\label{eq:tender}`–`\label{eq:binary}`), McCormick envelope linearization (`\label{McCormick_1}`–`\label{McCormick_6}`), exact feasibility preservation, objective preservation, and global optimality equivalence between the non-convex MINLP and its McCormick MILP reformulation.
  - **Structural Properties & Formulation Formalization notes**: Active tender coverage characterization, same-start tender overlap bounds, portfolio commitment linking, capacity extension monotonicity and upper bounds, prefix flow conservation for vaccine inventories and unvaccinated children, producer ROI revenue bounds, and formal Lean counterexamples and repairs for two constraint discrepancies in Section 2 (`\label{eq:1ab-newa}` and `\label{eq:tender}`).
  - **Sections 3–4 (Qualitative Properties, Sensitivity & Pediatric Benchmark)**: Tender-merging optimality showing why consecutive short tenders with combined span at most 5 periods are strictly suboptimal under positive tender setup costs, Euclidean schedule cosine similarity (`0 ≤ cos ≤ 1`, self-similarity `1`, symmetry), monotone non-increasing unvaccinated children and exact penalty threshold `β > β*` under the unvaccinated-child penalty `β`, and a full 30-year, 12-antigen, 6-vaccine (`MMR`, `Penta`, `Hexa`, `Rota`, `HPVVax`, `PCVVax`), 3-producer benchmark network.
- **Empirical data scope**: Proprietary UNICEF and Linksbridge Vaccine Almanac empirical inputs used in the paper's external MIP solver experiments are not included in the preprint source; they are modeled analytically via parametric schedules and the explicit 30-year 12-antigen pediatric benchmark instance.

## Module Structure

| Module | Contents | Lines |
|:--- |:--- |:---: |
| [`Papers/arxiv_2403_07755.lean`](Papers/arxiv_2403_07755/) | Top-level paper module re-exporting all submodules | — |
| [`Model.lean`](Papers/arxiv_2403_07755/Model.lean) | Supply network, parameters, MINLP & McCormick MILP constraints, objectives, repaired predicates | 971 |
| [`McCormickLinearization.lean`](Papers/arxiv_2403_07755/McCormickLinearization.lean) | Binary-product McCormick envelope proofs and MINLP–MILP global optimality equivalence | 1,197 |
| [`FeasibilityAndErrata.lean`](Papers/arxiv_2403_07755/FeasibilityAndErrata.lean) | Structural feasibility theorems and verified counterexamples/repairs for `\label{eq:1ab-newa}` and `\label{eq:tender}` | 1,482 |
| [`PediatricCaseAndSensitivity.lean`](Papers/arxiv_2403_07755/PediatricCaseAndSensitivity.lean) | Tender merging, cosine similarity, `β`-sensitivity, and 30-year 12-antigen benchmark | 1,474 |

## Source Correspondence

| Source Location (`arXiv:2403.07755v1`) | Mathematical Statement / Object | Lean Declaration | Module | Status | Axioms | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 2, Tables 1–3 | Supply network $(\mathcal{V}, \mathcal{A}, \mathcal{P})$, parameters, MINLP decision variables | `SupplyNetwork`, `TenderParameters`, `TenderSchedule`, `IsAdmissibleParameters` | `Model.lean` | Formalized | Standard | Explicit admissibility predicates guard nonnegativity and discount bounds |
| Sec. 2, Eq.,– | MINLP objective and constraints | `totalObjective`, `IsMINLPFeasible`, `IsRepairedMINLPFeasible`, `IsRepairedMINLPOptimal` | `Model.lean` | Formalized | Standard | Both manuscript and repaired feasibility predicates provided |
| Sec. 2, Eq.– | McCormick envelope linearization of $W_{pt\tau} \sum_{l=t}^{\tau} X_{vpl}$ | `McCormickSchedule`, `McCormickBounds`, `canonicalMcCormickBounds`, `IsRepairedMILPFeasible` | `McCormickLinearization.lean` | Formalized | Standard | Tight relaxation for binary $W_{pt\tau} \in \{0,1\}$ |
| Sec. 2, Eq.– | MINLP–MILP feasibility, objective, and global optimality equivalence | `IsRepairedMINLPFeasible.toMILP`, `IsRepairedMILPFeasible.toMINLP`, `isRepairedMINLPOptimal_iff_isRepairedMILPOptimal_toMILP` | `McCormickLinearization.lean` | Proved | Standard | Also proved for original `IsMINLPFeasible` / `IsMILPFeasible` |
| Sec. 2, Eq. | Unfiltered horizon coverage discrepancy and active coverage repair | `shortTenderSchedule2`, `shortTenderSchedule10_strictly_better_than_repaired`, `HasActiveTenderAt` | `FeasibilityAndErrata.lean` | Proved (Note 1) | Standard | See `## Formalization Notes` |
| Sec. 2, Eq. | Aggregate vs. per-period tender supply discrepancy and strict repair | `twoProducerSupplyGap_witness`, `meetsStrictTenderSupply_of_card_le_one` | `FeasibilityAndErrata.lean` | Proved (Note 2) | Standard | Coincides when $\lvert \mathcal{P}_a \rvert \le 1$; see `## Formalization Notes` |
| Sec. 2, Eq.– | Overlap cardinality, portfolio linking, capacity & flow conservation, ROI | `meetsNoSameStartOverlap_iff_sum_le_one`, `sum_inventoryBalance_prefix`, `sum_unvaxBalance_prefix` | `FeasibilityAndErrata.lean` | Proved | Standard | Structural properties of feasible schedules |
| Sec. 4, Fig. `fig:both2` | Maximal 5-year tender duration via merging consecutive short tenders | `mergeTenders`, `totalObjective_mergeTenders_lt`, `not_adjacent_short_tenders_of_isRepairedMINLPOptimal` | `PediatricCaseAndSensitivity.lean` | Proved | Standard | Strict cost reduction $\delta^{m+1} g_{m+1}$ when $g_{m+1} > 0$ |
| Sec. 4, Para. 2 | Euclidean schedule vector cosine similarity | `scheduleCosineSimilarity`, `scheduleCosineSimilarity_nonneg`, `scheduleCosineSimilarity_le_one`, `scheduleCosineSimilarity_self` | `PediatricCaseAndSensitivity.lean` | Proved | Standard | Formalizes the binary schedule similarity metric |
| Sec. 4, Fig. `fig:both1` | Penalty $\beta$ monotonicity and threshold vanishing of unvaccinated children | `discountedUnvax_antitone_of_optimal`, `adjustedObjective_mono_of_optimal`, `discountedUnvax_eq_zero_of_penalty_gt` | `PediatricCaseAndSensitivity.lean` | Proved | Standard | Establishes exact threshold $\beta > \beta^*$ for zero shortages |
| Sec. 3, Table `tab:vaccines_antigens` & Sec. 4 | 12-antigen, 6-vaccine, 3-producer 30-year pediatric benchmark | `PediatricAntigen`, `PediatricVaccine`, `pediatricSupplyNetwork`, `pediatricCombinationSchedule30`, `pediatricSchedules_cosineSimilarity_bounds` | `PediatricCaseAndSensitivity.lean` | Proved | Standard | Verified feasible for repaired MINLP, manuscript MINLP, and MILP |
