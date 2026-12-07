# The DeMorganization of a Locale (`arxiv-2406.12486`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Arrieta, *The DeMorganization of a locale* (`arXiv:2406.12486`),
staged at `DeMorganization_final_revised.tex`.

## Formalization Notes

### 1. Missing Nonzero Requirement $b \ne 0$ in Proposition 5.2

1. **Source location**:
   `DeMorganization_final_revised.tex`, Section 5, Proposition 5.2
   (`\label{prop.construction}`, lines 366–375; specifically item `(1_n)` `\label{1n}` at line 369
   and item `(4_n)` `\label{4n}` at line 372).

2. **Mathematical explanation of the counterexample**:
   Proposition 5.2 states that for any metric locale $(L, d)$ without isolated points and any
   $a < 1$ with $a^* = 0$, there exists a family $\{B_n\}_{n \in \mathbb{N}}$ of subsets of $L$ and,
   for every $n \in \mathbb{N}$ and $b \in B_n$, two elements $0 \ne g_b, h_b \le b$ with
   $g_b \wedge h_b = 0$ such that for each $n \in \mathbb{N}$:
   - `(1_n)` for all $b \in B_n$, $d(b) \le \frac{2}{n}$;
   - `(2_n)` for all $x \in L$ with $d(x) \le \frac{1}{n}$, $0 \ne x \wedge b$ for at most one
     $b \in B_n$;
   - `(3_n)` for all $m < n$, $b \in B_n$, and $b' \in B_m$, $g_{b'} \wedge b = 0 = h_{b'} \wedge b$;
   - `(4_n)` $B_n$ is maximal among families satisfying `(1_n)`–`(3_n)`;
   - `(5_n)` for all $b \in B_n$, $a \vee g_b^* = 1 = a \vee h_b^*$.

   Because `(1_n)` omits the requirement $b \ne 0$ ($b \ne \bot$), adjoining $0 = \bot$ to any
   family $B_1$ satisfying `(1_1)`–`(3_1)` preserves `(1_1)`–`(3_1)` unconditionally:
   - `(1_1)` holds for $\bot$ by axiom `(D1)` ($d(\bot) = 0 \le 2$);
   - `(2_1)` holds because $x \wedge \bot = \bot$ can never witness $x \wedge b \ne \bot$;
   - `(3_1)` holds vacuously (and for general $n$, $g_{b'} \wedge \bot = \bot = h_{b'} \wedge \bot$).

   Consequently, literal maximality `(4_1)` forces $B_1 \cup \{\bot\} = B_1$, hence $\bot \in B_1$.
   Instantiating the existential header at $b = \bot \in B_1$ then yields an element $g_\bot \in L$
   with $\bot \ne g_\bot \le \bot$, which is impossible in every frame $L$. The author's own proof
   implicitly intended $b \ne 0$ in `(1_n)`: line 380 explicitly constructs a nonzero seed
   $b' := u \wedge x \ne 0$ before invoking Zorn's lemma, and line 382 applies Lemma 5.1
   (`\label{baselemma}`, which requires $b \ne 0$) to every $b \in B_n$.

3. **Lean 4 counterexample and formalization**:
   In `Papers/arxiv_2406_12486/MetricLocale.lean`:
   - `Order.MetricDiameter.not_exists_literal_maximal_stage_families` disproves the literal
     statement on every frame `L` equipped with any `d : Order.MetricDiameter L` and any `a : L`.
   - `TopologicalSpace.Opens.not_exists_literal_maximal_stage_families_real` instantiates the
     disproof on the concrete intended-domain metric locale `TopologicalSpace.Opens ℝ` equipped with
     `TopologicalSpace.Opens.emetricMetricDiameter ℝ` and the proper dense open set
     $a = \mathbb{R} \setminus \{0\}$, verifying simultaneously that
     `Order.HasNoIsolatedPoints (TopologicalSpace.Opens ℝ)`, `a < ⊤`, and `aᶜ = ⊥` all hold while no
     literal family `(B, g, h)` exists.

4. **Sharp amended theorem**:
   In `Papers/arxiv_2406_12486/MetricLocale.lean`:
   - `Order.MetricDiameter.stageSet`, `Order.MetricDiameter.stageLeft`, and
     `Order.MetricDiameter.stageRight` construct the inductive Zorn stage families and sub-witnesses
     with `b ≠ ⊥` restored in condition `(1_n)` (`b ≠ ⊥ ∧ d b ≤ 2 / (n : ENNReal)`).
   - `Order.MetricDiameter.exists_maximal_disjoint_stage_families` proves the sharp repaired
     Proposition 5.2, where `(1_n)` is `∀ b ∈ B n, b ≠ ⊥ ∧ d b ≤ 2 / (n : ENNReal)` and `(4_n)`
     asserts maximality among all `C : Set L` satisfying repaired `(1_n)` together with `(2_n)` and
     `(3_n)`. All downstream results in Section 5 (`\label{mainmetriclocp}`, and the final Booleanity corollary) are proved unconditionally from
     this sharp repaired construction.

## Source & Attribution

- **Title**: *The DeMorganization of a locale*
- **Author(s)**: Igor Arrieta
- **Copyright**: Copyright © 2025 Igor Arrieta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12486 (`arXiv:2406.12486v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Module Structure

- **`PaperLib/Order/Frame/ExtremallyDisconnected.lean` & `PaperLib/Order/Frame/Metric.lean`**
  (Layer 3 reusable locale/frame infrastructure, documented in `PaperLib/Order/Frame`):
  - Sublocale closure (`Sublocale.closure`), fitting and fitted sublocales (`Sublocale.fitting`,
    `Sublocale.IsFitted`), dense and nearly open frame homomorphisms (`FrameHom.IsDense`,
    `FrameHom.IsNearlyOpen`), points of sublocales (`Sublocale.ptOrderIsoPrimeMem`,
    `Sublocale.isEmpty_pt_iff`), two-element codense sublocales and isolated localic points
    (`Order.IsIsolatedPoint`, `Locale.PT.IsIsolated`, `Order.HasNoIsolatedPoints`,
    `TopologicalSpace.Opens.hasNoIsolatedPoints_iff_perfectSpace`), and extremally disconnected
    frames (`Order.IsExtremallyDisconnectedFrame`,
    `TopologicalSpace.Opens.isExtremallyDisconnectedFrame_iff`).
  - Pultr pre-metric and metric diameters (`Order.PreMetricDiameter`, `Order.MetricDiameter`,
    `Order.DiamApprox`, `Order.IsMetrizableFrame`), regularity of metric frames
    (`Order.IsMetrizableFrame.toIsRegularFrame`), discrete families (`Order.IsDiscreteFamily`,
    `Order.IsDiscreteFamily.sup_iInf_compl`), quotient and sublocale metric diameters
    (`Order.MetricDiameter.quotient`, `Sublocale.metricDiameter`, `Sublocale.instIsMetrizableFrame`),
    and the canonical `Metric.ediam` diameter on `TopologicalSpace.Opens X`
    (`TopologicalSpace.Opens.emetricMetricDiameter`).
- **`Papers/arxiv_2406_12486/DeMorganization.lean`** (Sections 2–4):
  - Heyting implication identities (`H1`–`H12`), dense-open intersection formulas and fittedness of
    `Sublocale.booleanization` (`\label{boolean1}`, `Sublocale.isFitted_booleanization`,
    `Sublocale.booleanization_eq_iInf_openSublocale_sup_compl`).
  - Definition of `Sublocale.demorganization` (`⨅ a : L, Sublocale.openSublocale (aᶜ ⊔ aᶜᶜ)`), its
    universal property as the greatest dense extremally disconnected sublocale (`\label{dm}`,
    `Sublocale.isGreatest_demorganization`), fittedness (`Sublocale.isFitted_demorganization`),
    strict inequality `Sublocale.booleanization < Sublocale.demorganization` on `Fin 3`
    (`Sublocale.booleanization_lt_demorganization_fin_three`), and the regular-open frontier
    criterion for pointless spatial DeMorganizations on sober spaces
    (`TopologicalSpace.Opens.isEmpty_pt_demorganization_iff_forall_mem_frontier_regularOpen`).
- **`Papers/arxiv_2406_12486/MetricLocale.lean`** (Section 4 Remark & Section 5):
  - Proof (under standard Lean axioms) of the regular no-isolated-points splitting lemma (`\label{baselemma}`,
    `Order.exists_disjoint_le_and_sup_compl_eq_top`), avoiding external citations.
  - 4-point formalization note disproofs and sharp repaired inductive Zorn stage construction across scales
    `n : ℕ+` (`\label{prop.construction}`, `Order.MetricDiameter.stageSet`,
    `Order.MetricDiameter.exists_maximal_disjoint_stage_families`), metric separation lemma
    (`\label{cor.nee}`, `Order.MetricDiameter.exists_le_and_pnat_inf_compl_eq_bot_or_inf_eq_bot`),
    and stage-join theorem (`\label{mainmetriclocp}`,
    `Order.MetricDiameter.disjoint_and_compl_inf_and_compl_le_of_stage_families`,
    `Order.MetricDiameter.exists_disjoint_dense_compl_le_sup`).
  - Main corollaries: domination of dense elements by `gᶜ ⊔ gᶜᶜ` (`\label{last.cor.nw}`,
    `Order.exists_compl_sup_compl_compl_le_of_isMetrizableFrame`), equality
    `Sublocale.booleanization = Sublocale.demorganization` on metrizable frames without isolated
    points (`\label{main.corollary}`,
    `Sublocale.booleanization_eq_demorganization_of_isMetrizableFrame`), Booleanity of extremally
    disconnected metrizable frames without isolated points
    (`Sublocale.booleanization_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
    `Sublocale.isBoolean_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
    `Order.sup_compl_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
    `Order.completeBooleanAlgebraOfExtremallyDisconnectedMetrizable`), and pointlessness of the
    DeMorganization of every perfect metric space
    (`TopologicalSpace.Opens.isEmpty_pt_demorganization_of_metricSpace`).
- **`Papers/arxiv_2406_12486.lean`**: Umbrella module re-exporting all Layer 4 modules.

## Intended-Domain Non-Vacuity Witnesses

- **`TopologicalSpace.Opens ℝ`** (`TopologicalSpace.Opens.demorganization_eq_booleanization_and_lt_top_real`):
  certifies that `Opens ℝ` is a nontrivial metrizable frame without isolated points that is neither
  extremally disconnected nor Boolean, whose DeMorganization coincides with its Booleanization, lies
  strictly below `⊤`, and is pointless (`TopologicalSpace.Opens.isEmpty_pt_demorganization_real`).
- **`TopologicalSpace.Opens.regularOpensSublocale ℚ`**
  (`TopologicalSpace.Opens.nontrivial_extremallyDisconnected_metrizable_noIsolatedPoints_rat`):
  because every extremally disconnected metric *space* without isolated points is empty, any spatial
  witness for the final Booleanity corollary would be degenerate (`⊥ = ⊤`); using sublocale
  metrizability (`Sublocale.instIsMetrizableFrame`), the pointless frame of regular opens of `ℚ`
  jointly satisfies `Nontrivial`, `Order.IsExtremallyDisconnectedFrame`, `Order.IsMetrizableFrame`,
  and `Order.HasNoIsolatedPoints`.
