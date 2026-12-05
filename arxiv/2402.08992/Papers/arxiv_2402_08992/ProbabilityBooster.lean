module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Variance Reduction and Low
   Sample Complexity in Stochastic Optimization via Proximal Point Method", arXiv:2402.08992v3,
   https://arxiv.org/abs/2402.08992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08992.ProximalSubproblemBounds
public import Papers.arxiv_2402_08992.Errata

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Probability Booster (PB)

This module formalizes Section 5 (`\label{sec:PB}`, lines 672–853) of Jiaming Liang, *Variance
Reduction and Low Sample Complexity in Stochastic Optimization via Proximal Point Method*
(`arXiv:2402.08992v3`), defining the Probability Booster algorithm and
proving its high-probability suboptimality guarantee.

## Main declarations

- `Papers.arxiv_2402_08992.pbStep1IndexSet`, `Papers.arxiv_2402_08992.pbStep2IndexSet`,
  `Papers.arxiv_2402_08992.pbPivotIndex`, `Papers.arxiv_2402_08992.pbPivotPoint`,
  `Papers.arxiv_2402_08992.pbGradEst`, `Papers.arxiv_2402_08992.pbStep3IndexSet`,
  `Papers.arxiv_2402_08992.pbSelectedIndex`, `Papers.arxiv_2402_08992.pbOutput`:
  Algorithm 3 index sets, pivot selection, robust gradient estimate, and
  selected candidate pair.
- `Papers.arxiv_2402_08992.pbOutput_mem`,
  `Papers.arxiv_2402_08992.measurable_pbOutput_of_measurable`,
  `Papers.arxiv_2402_08992.measurable_pbOutput`:
  Feasibility preservation in `\mathrm{dom}\, h` and Borel measurability of the PB output.
- `Papers.arxiv_2402_08992.pb_deterministic_boost_bound`,
  `Papers.arxiv_2402_08992.pb_boost_high_prob`: Deterministic candidate-selection bound and
  high-probability boosting guarantee.

## Source correspondence

- `paper_ver3.tex` (`\label{sec:PB}`, lines 672–853):
  - `\label{alg:PB}`: `Papers.arxiv_2402_08992.pbStep1IndexSet`,
    `Papers.arxiv_2402_08992.pbStep2IndexSet`, `Papers.arxiv_2402_08992.pbPivotPoint`,
    `Papers.arxiv_2402_08992.pbGradEst`, `Papers.arxiv_2402_08992.pbStep3IndexSet`,
    `Papers.arxiv_2402_08992.pbOutput`.
  - `\label{prop:boost}`, `\label{ineq:phi}`:
    `Papers.arxiv_2402_08992.pb_boost_high_prob`.

## Formalization notes

None (uses pseudometric properties of d_h proven in Errata.lean).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2402_08992

attribute [local instance] CompositeObjective.isProbabilityMeasure_P
/-! ### Algorithm 3: Probability Booster -/

section Algorithm3

/-- Step 1 index set `\mathcal{J}_1 = \mathrm{STS}(\{w^j\}_{j=1}^n, d_2)` of Algorithm 3. -/
noncomputable def pbStep1IndexSet {d n : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n) :
    Finset (Fin n) :=
  stsOutput (fun u v ↦ ‖u - v‖) (fun j ↦ (zw j).2) hn

theorem pbStep1IndexSet_def {d n : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n) :
    pbStep1IndexSet zw hn = stsOutput (fun u v ↦ ‖u - v‖) (fun j ↦ (zw j).2) hn := by
  unfold pbStep1IndexSet; rfl

/-- Step 2 index set `\mathcal{J}_2 = \mathrm{STS}(\{z^j\}_{j=1}^n, d_2)` of Algorithm 3. -/
noncomputable def pbStep2IndexSet {d n : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n) :
    Finset (Fin n) :=
  stsOutput (fun u v ↦ ‖u - v‖) (fun j ↦ (zw j).1) hn

theorem pbStep2IndexSet_def {d n : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n) :
    pbStep2IndexSet zw hn = stsOutput (fun u v ↦ ‖u - v‖) (fun j ↦ (zw j).1) hn := by
  unfold pbStep2IndexSet; rfl

/-- Nonemptiness of `\mathcal{J}_1 \cap \mathcal{J}_2` by the pigeonhole principle, since both
sets have cardinality strictly greater than `2n/3`. -/
theorem pbStep12Inter_nonempty {d n : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n) :
    (pbStep1IndexSet zw hn ∩ pbStep2IndexSet zw hn).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hdisj : Disjoint (pbStep1IndexSet zw hn) (pbStep2IndexSet zw hn) :=
    Finset.disjoint_iff_inter_eq_empty.mpr hempty
  have h1 : 2 * n < 3 * (pbStep1IndexSet zw hn).card :=
    sts_two_thirds_gt (fun u v ↦ ‖u - v‖) (fun j ↦ (zw j).2) hn
  have h2 : 2 * n < 3 * (pbStep2IndexSet zw hn).card :=
    sts_two_thirds_gt (fun u v ↦ ‖u - v‖) (fun j ↦ (zw j).1) hn
  have hunion : (pbStep1IndexSet zw hn ∪ pbStep2IndexSet zw hn).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  omega

/-- Chosen pivot index `j_0 \in \mathcal{J}_1 \cap \mathcal{J}_2` in Step 3 of Algorithm 3. -/
noncomputable def pbPivotIndex {d n : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n) :
    Fin n :=
  (pbStep12Inter_nonempty zw hn).choose

/-- The pivot index `pbPivotIndex zw hn` belongs to `\mathcal{J}_1 \cap \mathcal{J}_2`. -/
theorem pbPivotIndex_mem_inter {d n : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n) :
    pbPivotIndex zw hn ∈ pbStep1IndexSet zw hn ∩ pbStep2IndexSet zw hn :=
  (pbStep12Inter_nonempty zw hn).choose_spec

/-- Pivot point `\tilde{w} := w^{j_0}` in Step 3 of Algorithm 3. -/
noncomputable def pbPivotPoint {d n : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin d) :=
  (zw (pbPivotIndex zw hn)).2

theorem pbPivotPoint_def {d n : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n) :
    pbPivotPoint zw hn = (zw (pbPivotIndex zw hn)).2 := by
  unfold pbPivotPoint; rfl

/-- Robust gradient estimate `\bar{s}(\tilde{w}) = \mathrm{RGE}(\tilde{w}, n, q)` in Step 3 of
Algorithm 3. -/
noncomputable def pbGradEst {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) {n q : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ξ_rge : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin d) :=
  rgeEstimate prob.s (pbPivotPoint zw hn) ξ_rge hn

theorem pbGradEst_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) {n q : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ξ_rge : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    pbGradEst prob zw ξ_rge hn = rgeEstimate prob.s (pbPivotPoint zw hn) ξ_rge hn := by
  unfold pbGradEst; rfl

/-- Step 4 index set `\mathcal{J}_3 = \mathrm{STS}(\{w^j\}_{j=1}^n, d_h)` of Algorithm 3. -/
noncomputable def pbStep3IndexSet {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam : ℝ) (zBar : EuclideanSpace ℝ (Fin d)) {n q : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ξ_rge : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    Finset (Fin n) :=
  stsOutput
    (surrogateDist prob.h lam zBar (pbPivotPoint zw hn) (pbGradEst prob zw ξ_rge hn))
    (fun j ↦ (zw j).2) hn

theorem pbStep3IndexSet_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam : ℝ) (zBar : EuclideanSpace ℝ (Fin d)) {n q : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ξ_rge : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    pbStep3IndexSet prob lam zBar zw ξ_rge hn =
      stsOutput
        (surrogateDist prob.h lam zBar (pbPivotPoint zw hn) (pbGradEst prob zw ξ_rge hn))
        (fun j ↦ (zw j).2) hn := by
  unfold pbStep3IndexSet; rfl

/-- Nonemptiness of `\mathcal{J}_1 \cap \mathcal{J}_2 \cap \mathcal{J}_3` by the pigeonhole
principle, since each of `\mathcal{J}_1, \mathcal{J}_2, \mathcal{J}_3` has cardinality strictly
greater than `2n/3`. -/
theorem pbTripleInter_nonempty {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam : ℝ) (zBar : EuclideanSpace ℝ (Fin d)) {n q : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ξ_rge : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    (pbStep1IndexSet zw hn ∩ pbStep2IndexSet zw hn ∩
      pbStep3IndexSet prob lam zBar zw ξ_rge hn).Nonempty := by
  let J₁ := pbStep1IndexSet zw hn
  let J₂ := pbStep2IndexSet zw hn
  let J₃ := pbStep3IndexSet prob lam zBar zw ξ_rge hn
  have h1 : 2 * n < 3 * J₁.card :=
    sts_two_thirds_gt (fun u v ↦ ‖u - v‖) (fun j ↦ (zw j).2) hn
  have h2 : 2 * n < 3 * J₂.card :=
    sts_two_thirds_gt (fun u v ↦ ‖u - v‖) (fun j ↦ (zw j).1) hn
  have h3 : 2 * n < 3 * J₃.card :=
    sts_two_thirds_gt
      (surrogateDist prob.h lam zBar (pbPivotPoint zw hn) (pbGradEst prob zw ξ_rge hn))
      (fun j ↦ (zw j).2) hn
  have hunion12 : (J₁ ∪ J₂).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hcard12 : (J₁ ∪ J₂).card + (J₁ ∩ J₂).card = J₁.card + J₂.card :=
    Finset.card_union_add_card_inter J₁ J₂
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hdisj : Disjoint (J₁ ∩ J₂) J₃ :=
    Finset.disjoint_iff_inter_eq_empty.mpr hempty
  have hunion123 : ((J₁ ∩ J₂) ∪ J₃).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [Finset.card_union_of_disjoint hdisj] at hunion123
  omega

/-- Selected output index `j \in \mathcal{J}_1 \cap \mathcal{J}_2 \cap \mathcal{J}_3` in
Algorithm 3. -/
noncomputable def pbSelectedIndex {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam : ℝ) (zBar : EuclideanSpace ℝ (Fin d)) {n q : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ξ_rge : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    Fin n :=
  (pbTripleInter_nonempty prob lam zBar zw ξ_rge hn).choose

/-- The selected index `pbSelectedIndex prob lam zBar zw ξ_rge hn` belongs to
`\mathcal{J}_1 \cap \mathcal{J}_2 \cap \mathcal{J}_3`. -/
theorem pbSelectedIndex_mem_inter {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam : ℝ) (zBar : EuclideanSpace ℝ (Fin d)) {n q : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ξ_rge : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    pbSelectedIndex prob lam zBar zw ξ_rge hn ∈
      pbStep1IndexSet zw hn ∩ pbStep2IndexSet zw hn ∩
        pbStep3IndexSet prob lam zBar zw ξ_rge hn :=
  (pbTripleInter_nonempty prob lam zBar zw ξ_rge hn).choose_spec

/-- Output pair `(z^j, w^j)` of Algorithm 3. -/
noncomputable def pbOutput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam : ℝ) (zBar : EuclideanSpace ℝ (Fin d)) {n q : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ξ_rge : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  zw (pbSelectedIndex prob lam zBar zw ξ_rge hn)

theorem pbOutput_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam : ℝ) (zBar : EuclideanSpace ℝ (Fin d)) {n q : ℕ}
    (zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ξ_rge : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    pbOutput prob lam zBar zw ξ_rge hn =
      zw (pbSelectedIndex prob lam zBar zw ξ_rge hn) := by
  unfold pbOutput; rfl

end Algorithm3

/-! ### Domain Membership and Measurability of PB -/

section Measurability

/-- The pivot point `\tilde{w}` lies in `\mathrm{dom}\, h` whenever every candidate `w^j` does. -/
theorem pbPivotPoint_mem {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) {n : ℕ}
    {zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzw_mem : ∀ j, (zw j).2 ∈ prob.domH) (hn : 1 ≤ n) :
    pbPivotPoint zw hn ∈ prob.domH :=
  hzw_mem (pbPivotIndex zw hn)

/-- The output pair `(z^j, w^j)` of Algorithm 3 lies in `\mathrm{dom}\, h \times \mathrm{dom}\, h`
whenever every input candidate pair does. -/
theorem pbOutput_mem {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (lam : ℝ) (zBar : EuclideanSpace ℝ (Fin d)) {n q : ℕ}
    {zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzw_mem : ∀ j, (zw j).1 ∈ prob.domH ∧ (zw j).2 ∈ prob.domH)
    (ξ_rge : Fin n → Fin q → Ω) (hn : 1 ≤ n) :
    (pbOutput prob lam zBar zw ξ_rge hn).1 ∈ prob.domH ∧
      (pbOutput prob lam zBar zw ξ_rge hn).2 ∈ prob.domH :=
  hzw_mem (pbSelectedIndex prob lam zBar zw ξ_rge hn)

private lemma measurableSet_mem_pbStep1IndexSet {d n : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {zw : Ω₀ → Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzw : Measurable zw) (hn : 1 ≤ n) (j : Fin n) :
    MeasurableSet {ω | j ∈ pbStep1IndexSet (zw ω) hn} := by
  have hw_meas : ∀ i : Fin n, Measurable (fun ω ↦ (zw ω i).2) := fun i ↦
    measurable_snd.comp ((measurable_pi_apply i).comp hzw)
  exact measurableSet_mem_stsOutput (d := fun _ u v ↦ ‖u - v‖)
    (fun _ u v ↦ norm_nonneg (u - v)) hn (fun ω i ↦ (zw ω i).2)
    (fun i k ↦ ((hw_meas k).sub (hw_meas i)).norm) j

private lemma measurableSet_mem_pbStep2IndexSet {d n : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {zw : Ω₀ → Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzw : Measurable zw) (hn : 1 ≤ n) (j : Fin n) :
    MeasurableSet {ω | j ∈ pbStep2IndexSet (zw ω) hn} := by
  have hz_meas : ∀ i : Fin n, Measurable (fun ω ↦ (zw ω i).1) := fun i ↦
    measurable_fst.comp ((measurable_pi_apply i).comp hzw)
  exact measurableSet_mem_stsOutput (d := fun _ u v ↦ ‖u - v‖)
    (fun _ u v ↦ norm_nonneg (u - v)) hn (fun ω i ↦ (zw ω i).1)
    (fun i k ↦ ((hz_meas k).sub (hz_meas i)).norm) j

/-- Borel measurability of the pivot point `\tilde{w} = \mathrm{pbPivotPoint}(zw)`. -/
theorem measurable_pbPivotPoint {d n : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {zw : Ω₀ → Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzw : Measurable zw) (hn : 1 ≤ n) :
    Measurable (fun ω ↦ pbPivotPoint (zw ω) hn) := by
  let J : Ω₀ → Finset (Fin n) := fun ω ↦ pbStep1IndexSet (zw ω) hn ∩ pbStep2IndexSet (zw ω) hn
  have hJ_ne : ∀ ω, (J ω).Nonempty := fun ω ↦ pbStep12Inter_nonempty (zw ω) hn
  have hJ_meas : ∀ j : Fin n, MeasurableSet {ω | j ∈ J ω} := by
    intro j
    have heq : {ω | j ∈ J ω} =
        {ω | j ∈ pbStep1IndexSet (zw ω) hn} ∩ {ω | j ∈ pbStep2IndexSet (zw ω) hn} := by
      ext ω; simp [J]
    rw [heq]
    exact (measurableSet_mem_pbStep1IndexSet hzw hn j).inter
      (measurableSet_mem_pbStep2IndexSet hzw hn j)
  have hf_meas : ∀ j : Fin n, Measurable (fun ω ↦ (zw ω j).2) := fun j ↦
    measurable_snd.comp ((measurable_pi_apply j).comp hzw)
  exact measurable_finset_choose hJ_ne hJ_meas hf_meas

/-- Borel measurability of the robust gradient estimate `\bar{s}(\tilde{w})`. -/
theorem measurable_pbGradEst {d n q : ℕ} {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (prob : CompositeObjective d Ω)
    {zw : Ω₀ → Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzw : Measurable zw) {ξ_rge : Ω₀ → Fin n → Fin q → Ω} (hξ : Measurable ξ_rge)
    (hn : 1 ≤ n) :
    Measurable (fun ω ↦ pbGradEst prob (zw ω) (ξ_rge ω) hn) :=
  (measurable_rgeEstimate_pair prob hn).comp ((measurable_pbPivotPoint hzw hn).prodMk hξ)

/-- Borel measurability of the Algorithm 3 output pair when the prox-center and candidate pairs
are measurable, the candidate pairs lie in `\mathrm{dom}\, h \times \mathrm{dom}\, h`, and the RGE
noise variables are measurable. -/
theorem measurable_pbOutput_of_measurable {d n q : ℕ} {Ω Ω₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (prob : CompositeObjective d Ω) (lam : ℝ)
    {zBar : Ω₀ → EuclideanSpace ℝ (Fin d)} (hzBar : Measurable zBar)
    {zw : Ω₀ → Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzw : Measurable zw)
    (hzw_mem : ∀ ω j, (zw ω j).1 ∈ prob.domH ∧ (zw ω j).2 ∈ prob.domH)
    {ξ_rge : Ω₀ → Fin n → Fin q → Ω} (hξ : Measurable ξ_rge) (hn : 1 ≤ n) :
    Measurable (fun ω ↦ pbOutput prob lam (zBar ω) (zw ω) (ξ_rge ω) hn) := by
  have hw_meas : ∀ i : Fin n, Measurable (fun ω ↦ (zw ω i).2) := fun i ↦
    measurable_snd.comp ((measurable_pi_apply i).comp hzw)
  have hh_meas : ∀ i : Fin n, Measurable (fun ω ↦ prob.h (zw ω i).2) := fun i ↦
    prob.measurable_h_comp (hw_meas i) (fun ω ↦ (hzw_mem ω i).2)
  have hwTilde_meas : Measurable (fun ω ↦ pbPivotPoint (zw ω) hn) :=
    measurable_pbPivotPoint hzw hn
  have hsBar_meas : Measurable (fun ω ↦ pbGradEst prob (zw ω) (ξ_rge ω) hn) :=
    measurable_pbGradEst prob hzw hξ hn
  have hJ3_meas : ∀ j : Fin n,
      MeasurableSet {ω | j ∈ pbStep3IndexSet prob lam (zBar ω) (zw ω) (ξ_rge ω) hn} := by
    intro j
    refine measurableSet_mem_stsOutput
      (d := fun ω u v ↦
        surrogateDist prob.h lam (zBar ω) (pbPivotPoint (zw ω) hn)
          (pbGradEst prob (zw ω) (ξ_rge ω) hn) u v)
      (fun _ u v ↦ surrogateDist_nonneg _ _ _ _ _ u v) hn (fun ω i ↦ (zw ω i).2)
      (fun i k ↦ ?_) j
    have hdir : Measurable (fun ω ↦
        pbGradEst prob (zw ω) (ξ_rge ω) hn +
          (1 / lam) • (pbPivotPoint (zw ω) hn - zBar ω)) :=
      hsBar_meas.add ((hwTilde_meas.sub hzBar).const_smul (1 / lam))
    have hip : Measurable (fun ω ↦
        ⟪pbGradEst prob (zw ω) (ξ_rge ω) hn +
            (1 / lam) • (pbPivotPoint (zw ω) hn - zBar ω),
          (zw ω k).2 - (zw ω i).2⟫_ℝ) :=
      (continuous_fst.inner continuous_snd).measurable.comp
        (hdir.prodMk ((hw_meas k).sub (hw_meas i)))
    have hval : (fun ω ↦
        surrogateDist prob.h lam (zBar ω) (pbPivotPoint (zw ω) hn)
          (pbGradEst prob (zw ω) (ξ_rge ω) hn) (zw ω k).2 (zw ω i).2) =
        fun ω ↦ ‖(prob.h (zw ω k).2 - prob.h (zw ω i).2) +
          ⟪pbGradEst prob (zw ω) (ξ_rge ω) hn +
              (1 / lam) • (pbPivotPoint (zw ω) hn - zBar ω),
            (zw ω k).2 - (zw ω i).2⟫_ℝ‖ := by
      ext ω
      simp [surrogateDist_def, Real.norm_eq_abs]
    rw [hval]
    exact (((hh_meas k).sub (hh_meas i)).add hip).norm
  let J : Ω₀ → Finset (Fin n) := fun ω ↦
    pbStep1IndexSet (zw ω) hn ∩ pbStep2IndexSet (zw ω) hn ∩
      pbStep3IndexSet prob lam (zBar ω) (zw ω) (ξ_rge ω) hn
  have hJ_ne : ∀ ω, (J ω).Nonempty := fun ω ↦
    pbTripleInter_nonempty prob lam (zBar ω) (zw ω) (ξ_rge ω) hn
  have hJ_meas : ∀ j : Fin n, MeasurableSet {ω | j ∈ J ω} := by
    intro j
    have heq : {ω | j ∈ J ω} =
        ({ω | j ∈ pbStep1IndexSet (zw ω) hn} ∩ {ω | j ∈ pbStep2IndexSet (zw ω) hn}) ∩
          {ω | j ∈ pbStep3IndexSet prob lam (zBar ω) (zw ω) (ξ_rge ω) hn} := by
      ext ω; simp [J, and_assoc]
    rw [heq]
    exact ((measurableSet_mem_pbStep1IndexSet hzw hn j).inter
      (measurableSet_mem_pbStep2IndexSet hzw hn j)).inter (hJ3_meas j)
  have hf_meas : ∀ j : Fin n, Measurable (fun ω ↦ zw ω j) := fun j ↦
    (measurable_pi_apply j).comp hzw
  exact measurable_finset_choose hJ_ne hJ_meas hf_meas

/-- Borel measurability of the Algorithm 3 output pair when the candidate pairs are measurable
and lie in `\mathrm{dom}\, h \times \mathrm{dom}\, h` and the RGE noise variables are
measurable. -/
theorem measurable_pbOutput {d n q : ℕ} {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (prob : CompositeObjective d Ω) (lam : ℝ) (zBar : EuclideanSpace ℝ (Fin d))
    {zw : Ω₀ → Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzw : Measurable zw)
    (hzw_mem : ∀ ω j, (zw ω j).1 ∈ prob.domH ∧ (zw ω j).2 ∈ prob.domH)
    {ξ_rge : Ω₀ → Fin n → Fin q → Ω} (hξ : Measurable ξ_rge) (hn : 1 ≤ n) :
    Measurable (fun ω ↦ pbOutput prob lam zBar (zw ω) (ξ_rge ω) hn) :=
  measurable_pbOutput_of_measurable prob lam measurable_const hzw hzw_mem hξ hn

end Measurability

/-! ### Deterministic Candidate-Selection Bound in Proposition 5.1 -/

section Analysis

/-- Deterministic candidate-selection inequality underlying Proposition 5.1 (`\label{prop:boost}`,
lines 762–848 of `paper_ver3.tex`): if strictly more than `2n/3` candidate pairs satisfy the
`\tau`-accuracy bound (`E_1`) and the robust gradient estimate at `\tilde{w}` satisfies
`\|\bar{s}(\tilde{w}) - \nabla f(\tilde{w})\| \le L \sqrt{2\lambda\tau / (1 + \lambda\mu)}`
(`E_2`), then the pair `(z^j, w^j)` output by Algorithm 3 satisfies `\eqref{ineq:phi}`. -/
theorem pb_deterministic_boost_bound {d n q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) {lam : ℝ} (hlam : 0 < lam)
    (zBar : EuclideanSpace ℝ (Fin d)) (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hκ : 1 ≤ prob.condNum)
    {zw : Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzw_mem : ∀ j, (zw j).1 ∈ prob.domH ∧ (zw j).2 ∈ prob.domH)
    (ξ_rge : Fin n → Fin q → Ω)
    (hE1 :
      let zHat := prob.proxPoint lam zBar
      let J₀ := Finset.univ.filter fun j : Fin n ↦
        prob.proxObj lam zBar (zw j).2 - prob.proxObj lam zBar zHat +
          (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw j).1‖ ^ 2 ≤ τ
      2 * n < 3 * J₀.card)
    (hE2 :
      ‖pbGradEst prob zw ξ_rge hn - prob.gradF (pbPivotPoint zw hn)‖ ≤
        prob.L * Real.sqrt (2 * lam * τ / (1 + lam * prob.μ))) :
    let zHat := prob.proxPoint lam zBar
    let out := pbOutput prob lam zBar zw ξ_rge hn
    prob.proxObj lam zBar out.2 - prob.proxObj lam zBar zHat +
      (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - out.1‖ ^ 2 ≤
    12 * τ + 57 * prob.condNum * τ := by
  intro zHat out
  have hμ_pos : 0 < prob.μ := prob.mu_pos
  have hL_pos : 0 < prob.L := prob.L_pos
  have h1μ_pos : 0 < 1 + lam * prob.μ := by positivity
  have h2μ_pos : 0 < 2 + lam * prob.μ := by positivity
  have hzHat_mem : zHat ∈ prob.domH := prob.proxPoint_mem hlam zBar
  let J₀ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    prob.proxObj lam zBar (zw j).2 - prob.proxObj lam zBar zHat +
      (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw j).1‖ ^ 2 ≤ τ
  have hJ0_card : 2 * n < 3 * J₀.card := hE1
  let r_w : ℝ := Real.sqrt (2 * lam * τ / (1 + lam * prob.μ))
  let r_z : ℝ := Real.sqrt ((2 + lam * prob.μ) * lam * τ / (1 + lam * prob.μ))
  have hrw_pos : 0 < r_w := Real.sqrt_pos.mpr (by positivity)
  have hrz_pos : 0 < r_z := Real.sqrt_pos.mpr (by positivity)
  have hrw_sq : r_w ^ 2 = 2 * lam * τ / (1 + lam * prob.μ) := Real.sq_sqrt (by positivity)
  have hrz_sq : r_z ^ 2 = (2 + lam * prob.μ) * lam * τ / (1 + lam * prob.μ) :=
    Real.sq_sqrt (by positivity)
  -- Step 0: Component bounds on J₀
  have hJ0_bounds : ∀ j ∈ J₀,
      ‖(zw j).2 - zHat‖ ≤ r_w ∧
        prob.bregmanDiv lam zBar zHat (zw j).2 ≤ τ ∧
        ‖(zw j).1 - zHat‖ ≤ r_z := by
    intro j hj
    have hj_ineq :
        prob.proxObj lam zBar (zw j).2 - prob.proxObj lam zBar zHat +
          (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw j).1‖ ^ 2 ≤ τ :=
      (Finset.mem_filter.mp hj).2
    obtain ⟨htwo_lo, _⟩ := prob.proxObj_sub_proxPoint_twoSided hlam zBar (hzw_mem j).2
    have hD_nn : 0 ≤ prob.bregmanDiv lam zBar zHat (zw j).2 :=
      prob.bregmanDiv_nonneg hlam zBar (hzw_mem j).2
    have hw_nn : 0 ≤ (1 + lam * prob.μ) / (2 * lam) * ‖(zw j).2 - zHat‖ ^ 2 := by positivity
    have hz_nn :
        0 ≤ (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw j).1‖ ^ 2 := by
      positivity
    have hsum_le :
        (1 + lam * prob.μ) / (2 * lam) * ‖(zw j).2 - zHat‖ ^ 2 +
          prob.bregmanDiv lam zBar zHat (zw j).2 +
          (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw j).1‖ ^ 2 ≤ τ := by
      linarith
    refine ⟨?_, by linarith, ?_⟩
    · have hw_term : (1 + lam * prob.μ) / (2 * lam) * ‖(zw j).2 - zHat‖ ^ 2 ≤ τ := by linarith
      have hw_sq : ‖(zw j).2 - zHat‖ ^ 2 ≤ 2 * lam * τ / (1 + lam * prob.μ) := by
        rw [le_div_iff₀ h1μ_pos]
        have hmul : (1 + lam * prob.μ) * ‖(zw j).2 - zHat‖ ^ 2 ≤ 2 * lam * τ := by
          have : (2 * lam) * ((1 + lam * prob.μ) / (2 * lam) * ‖(zw j).2 - zHat‖ ^ 2) ≤
              (2 * lam) * τ :=
            mul_le_mul_of_nonneg_left hw_term (by positivity)
          have hsimp : (2 * lam) * ((1 + lam * prob.μ) / (2 * lam) * ‖(zw j).2 - zHat‖ ^ 2) =
              (1 + lam * prob.μ) * ‖(zw j).2 - zHat‖ ^ 2 := by field_simp
          linarith
        linarith
      calc
        ‖(zw j).2 - zHat‖ = Real.sqrt (‖(zw j).2 - zHat‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ r_w := Real.sqrt_le_sqrt hw_sq
    · have hz_term :
          (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw j).1‖ ^ 2 ≤ τ := by
        linarith
      have hz_sq : ‖(zw j).1 - zHat‖ ^ 2 ≤ (2 + lam * prob.μ) * lam * τ / (1 + lam * prob.μ) := by
        rw [norm_sub_rev, le_div_iff₀ h1μ_pos]
        have hmul :
            (lam * (2 + lam * prob.μ)) *
              ((1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw j).1‖ ^ 2) ≤
              (lam * (2 + lam * prob.μ)) * τ :=
          mul_le_mul_of_nonneg_left hz_term (by positivity)
        have hsimp :
            (lam * (2 + lam * prob.μ)) *
              ((1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw j).1‖ ^ 2) =
              (1 + lam * prob.μ) * ‖zHat - (zw j).1‖ ^ 2 := by field_simp
        linarith
      calc
        ‖(zw j).1 - zHat‖ = Real.sqrt (‖(zw j).1 - zHat‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ r_z := Real.sqrt_le_sqrt hz_sq
  -- Step 1 & 2: STS bounds on J₁ and J₂
  have hJ1 : ∀ j ∈ pbStep1IndexSet zw hn, ‖(zw j).2 - zHat‖ ≤ 3 * r_w := by
    have hsub : J₀ ⊆ Finset.univ.filter fun i : Fin n ↦ ‖zHat - (zw i).2‖ ≤ r_w := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rw [norm_sub_rev]
      exact (hJ0_bounds i hi).1
    have hcnt : 2 * n < 3 * stsBallCount (fun u v ↦ ‖u - v‖) (fun i ↦ (zw i).2) zHat r_w := by
      rw [stsBallCount_def]
      have := Finset.card_le_card hsub
      omega
    exact sts_ball_three_eps (fun u v ↦ norm_sub_rev u v)
      (fun u v w ↦ norm_sub_le_norm_sub_add_norm_sub u v w)
      hn (fun i ↦ (zw i).2) zHat hrw_pos hcnt
  have hJ2 : ∀ j ∈ pbStep2IndexSet zw hn, ‖(zw j).1 - zHat‖ ≤ 3 * r_z := by
    have hsub : J₀ ⊆ Finset.univ.filter fun i : Fin n ↦ ‖zHat - (zw i).1‖ ≤ r_z := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rw [norm_sub_rev]
      exact (hJ0_bounds i hi).2.2
    have hcnt : 2 * n < 3 * stsBallCount (fun u v ↦ ‖u - v‖) (fun i ↦ (zw i).1) zHat r_z := by
      rw [stsBallCount_def]
      have := Finset.card_le_card hsub
      omega
    exact sts_ball_three_eps (fun u v ↦ norm_sub_rev u v)
      (fun u v w ↦ norm_sub_le_norm_sub_add_norm_sub u v w)
      hn (fun i ↦ (zw i).1) zHat hrz_pos hcnt
  -- Step 3: Pivot and gradient error bounds
  --
  let j₀ := pbPivotIndex zw hn
  let wTilde := pbPivotPoint zw hn
  let sBar := pbGradEst prob zw ξ_rge hn
  have hj0_mem : j₀ ∈ pbStep1IndexSet zw hn ∩ pbStep2IndexSet zw hn :=
    pbPivotIndex_mem_inter zw hn
  have hwTilde_dist : ‖wTilde - zHat‖ ≤ 3 * r_w :=
    hJ1 j₀ (Finset.mem_inter.mp hj0_mem).1
  have hwTilde_mem : wTilde ∈ prob.domH := (hzw_mem j₀).2
  have hsBar_grad_hat : ‖sBar - prob.gradF zHat‖ ≤ 4 * prob.L * r_w := by
    have hlip : ‖prob.gradF wTilde - prob.gradF zHat‖ ≤ prob.L * (3 * r_w) :=
      (prob.gradF_lipschitz wTilde hwTilde_mem zHat hzHat_mem).trans
        (mul_le_mul_of_nonneg_left hwTilde_dist hL_pos.le)
    have htri : ‖sBar - prob.gradF zHat‖ ≤
        ‖sBar - prob.gradF wTilde‖ + ‖prob.gradF wTilde - prob.gradF zHat‖ :=
      norm_sub_le_norm_sub_add_norm_sub sBar (prob.gradF wTilde) (prob.gradF zHat)
    linarith
  have hpert_coeff :
      ‖sBar - prob.gradF zHat‖ + (1 / lam) * ‖wTilde - zHat‖ ≤
        4 * (prob.L + 1 / lam) * r_w := by
    have h1 : (1 / lam) * ‖wTilde - zHat‖ ≤ (1 / lam) * (3 * r_w) :=
      mul_le_mul_of_nonneg_left hwTilde_dist (by positivity)
    have h2 : 0 ≤ (1 / lam) * r_w := by positivity
    linarith
  have hdh_J0 : ∀ j ∈ J₀,
      surrogateDist prob.h lam zBar wTilde sBar (zw j).2 zHat ≤
        τ + 8 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) := by
    intro j hj
    obtain ⟨hdh_le, _⟩ := prob.bregmanDiv_surrogate_bound hlam zBar wTilde sBar (hzw_mem j).2
    change surrogateDist prob.h lam zBar wTilde sBar (zw j).2 zHat ≤
        prob.bregmanDiv lam zBar zHat (zw j).2 +
          (‖sBar - prob.gradF zHat‖ + (1 / lam) * ‖wTilde - zHat‖) * ‖(zw j).2 - zHat‖ at hdh_le
    have hD_le : prob.bregmanDiv lam zBar zHat (zw j).2 ≤ τ := (hJ0_bounds j hj).2.1
    have hw_le : ‖(zw j).2 - zHat‖ ≤ r_w := (hJ0_bounds j hj).1
    have hmul_le :
        (‖sBar - prob.gradF zHat‖ + (1 / lam) * ‖wTilde - zHat‖) * ‖(zw j).2 - zHat‖ ≤
          (4 * (prob.L + 1 / lam) * r_w) * r_w :=
      mul_le_mul hpert_coeff hw_le (norm_nonneg _) (by positivity)
    have halg :
        (4 * (prob.L + 1 / lam) * r_w) * r_w =
          8 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) := by
      have hsq : r_w * r_w = r_w ^ 2 := (sq r_w).symm
      rw [mul_assoc, hsq, hrw_sq]
      field_simp
      ring
    linarith
  -- Step 4: STS bound on J₃
  let ε₃ : ℝ := τ + 8 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ)
  have hε3_pos : 0 < ε₃ := by positivity
  have hJ3 : ∀ j ∈ pbStep3IndexSet prob lam zBar zw ξ_rge hn,
      surrogateDist prob.h lam zBar wTilde sBar (zw j).2 zHat ≤
        3 * τ + 24 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) := by
    have hsub : J₀ ⊆ Finset.univ.filter fun i : Fin n ↦
        surrogateDist prob.h lam zBar wTilde sBar zHat (zw i).2 ≤ ε₃ := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rw [surrogateDist_symm]
      exact hdh_J0 i hi
    have hcnt : 2 * n < 3 * stsBallCount
        (surrogateDist prob.h lam zBar wTilde sBar) (fun i ↦ (zw i).2) zHat ε₃ := by
      rw [stsBallCount_def]
      have := Finset.card_le_card hsub
      omega
    have h3 := sts_ball_three_eps (surrogateDist_symm prob.h lam zBar wTilde sBar)
      (surrogateDist_triangle prob.h lam zBar wTilde sBar)
      hn (fun i ↦ (zw i).2) zHat hε3_pos hcnt
    intro j hj
    have hle := h3 j hj
    have halg : 3 * ε₃ = 3 * τ + 24 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) := by
      simp only [ε₃]
      ring
    linarith
  -- Combine bounds for selected index `j = pbSelectedIndex ...`
  let jSel := pbSelectedIndex prob lam zBar zw ξ_rge hn
  have hjSel_mem := pbSelectedIndex_mem_inter prob lam zBar zw ξ_rge hn
  have hjSel_1 : jSel ∈ pbStep1IndexSet zw hn :=
    (Finset.mem_inter.mp (Finset.mem_inter.mp hjSel_mem).1).1
  have hjSel_2 : jSel ∈ pbStep2IndexSet zw hn :=
    (Finset.mem_inter.mp (Finset.mem_inter.mp hjSel_mem).1).2
  have hjSel_3 : jSel ∈ pbStep3IndexSet prob lam zBar zw ξ_rge hn :=
    (Finset.mem_inter.mp hjSel_mem).2
  have hD_sel :
      prob.bregmanDiv lam zBar zHat (zw jSel).2 ≤
        3 * τ + 48 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) := by
    obtain ⟨_, hD_le⟩ := prob.bregmanDiv_surrogate_bound hlam zBar wTilde sBar (hzw_mem jSel).2
    change prob.bregmanDiv lam zBar zHat (zw jSel).2 ≤
        surrogateDist prob.h lam zBar wTilde sBar (zw jSel).2 zHat +
          (‖sBar - prob.gradF zHat‖ + (1 / lam) * ‖wTilde - zHat‖) * ‖(zw jSel).2 - zHat‖ at hD_le
    have hdh_sel := hJ3 jSel hjSel_3
    have hw_sel := hJ1 jSel hjSel_1
    have hmul_le :
        (‖sBar - prob.gradF zHat‖ + (1 / lam) * ‖wTilde - zHat‖) * ‖(zw jSel).2 - zHat‖ ≤
          (4 * (prob.L + 1 / lam) * r_w) * (3 * r_w) :=
      mul_le_mul hpert_coeff hw_sel (norm_nonneg _) (by positivity)
    have halg :
        (4 * (prob.L + 1 / lam) * r_w) * (3 * r_w) =
          24 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) := by
      have hsq : r_w * r_w = r_w ^ 2 := (sq r_w).symm
      have hprod : (4 * (prob.L + 1 / lam) * r_w) * (3 * r_w) =
          12 * (prob.L + 1 / lam) * (r_w * r_w) := by ring
      rw [hprod, hsq, hrw_sq]
      field_simp
      ring
    have hsum_eq :
        (3 * τ + 24 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ)) +
          24 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) =
        3 * τ + 48 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) := by ring
    linarith
  obtain ⟨_, htwo_hi⟩ := prob.proxObj_sub_proxPoint_twoSided hlam zBar (hzw_mem jSel).2
  change prob.proxObj lam zBar (zw jSel).2 - prob.proxObj lam zBar zHat ≤
      (1 + lam * prob.L) / (2 * lam) * ‖(zw jSel).2 - zHat‖ ^ 2 +
        prob.bregmanDiv lam zBar zHat (zw jSel).2 at htwo_hi
  have hw_quad_le :
      (1 + lam * prob.L) / (2 * lam) * ‖(zw jSel).2 - zHat‖ ^ 2 ≤
        9 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) := by
    have hw_sq : ‖(zw jSel).2 - zHat‖ ^ 2 ≤ (3 * r_w) ^ 2 := by
      have := hJ1 jSel hjSel_1
      gcongr
    have hmul :
        (1 + lam * prob.L) / (2 * lam) * ‖(zw jSel).2 - zHat‖ ^ 2 ≤
          (1 + lam * prob.L) / (2 * lam) * (3 * r_w) ^ 2 :=
      mul_le_mul_of_nonneg_left hw_sq (by positivity)
    have halg :
        (1 + lam * prob.L) / (2 * lam) * (3 * r_w) ^ 2 =
          9 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) := by
      have h3 : (3 * r_w) ^ 2 = 9 * r_w ^ 2 := by ring
      rw [h3, hrw_sq]
      field_simp
    linarith
  have hz_quad_le :
      (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw jSel).1‖ ^ 2 ≤ 9 * τ := by
    have hz_sq : ‖zHat - (zw jSel).1‖ ^ 2 ≤ (3 * r_z) ^ 2 := by
      rw [norm_sub_rev]
      have := hJ2 jSel hjSel_2
      gcongr
    have hmul :
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw jSel).1‖ ^ 2 ≤
          (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * (3 * r_z) ^ 2 :=
      mul_le_mul_of_nonneg_left hz_sq (by positivity)
    have halg :
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * (3 * r_z) ^ 2 = 9 * τ := by
      have h3 : (3 * r_z) ^ 2 = 9 * r_z ^ 2 := by ring
      rw [h3, hrz_sq]
      field_simp
    linarith
  have hratio_le : (1 + lam * prob.L) * τ / (1 + lam * prob.μ) ≤ prob.condNum * τ := by
    have hμ_le_L : prob.μ ≤ prob.L := by
      rw [CompositeObjective.condNum_def, one_le_div hμ_pos] at hκ
      exact hκ
    have hnum_le : (1 + lam * prob.L) * prob.μ ≤ prob.L * (1 + lam * prob.μ) := by nlinarith
    have hfrac : (1 + lam * prob.L) / (1 + lam * prob.μ) ≤ prob.condNum := by
      rw [CompositeObjective.condNum_def, div_le_div_iff₀ h1μ_pos hμ_pos]
      exact hnum_le
    calc
      (1 + lam * prob.L) * τ / (1 + lam * prob.μ)
        = ((1 + lam * prob.L) / (1 + lam * prob.μ)) * τ := by ring
      _ ≤ prob.condNum * τ := mul_le_mul_of_nonneg_right hfrac hτ.le
  have hout_eq : out = zw jSel := rfl
  rw [hout_eq]
  have htot_eq :
      9 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ) +
        (3 * τ + 48 * (1 + lam * prob.L) * τ / (1 + lam * prob.μ)) + 9 * τ =
      12 * τ + 57 * ((1 + lam * prob.L) * τ / (1 + lam * prob.μ)) := by ring
  have hcomb :
      prob.proxObj lam zBar (zw jSel).2 - prob.proxObj lam zBar zHat +
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw jSel).1‖ ^ 2 ≤
      12 * τ + 57 * ((1 + lam * prob.L) * τ / (1 + lam * prob.μ)) := by
    linarith
  linarith

/-! ### High-Probability Guarantee of Algorithm 3 -/

/-- High-probability suboptimality guarantee for the Probability Booster: if `n, q \ge 1`, `q
\ge \frac{18(1 + \lambda\mu)\sigma^2}
{\lambda L^2 \tau}`, and each independent candidate pair `(z^j, w^j)` satisfies the `\tau`-accuracy
event `B_j` with probability at least `3/4`, then with probability at least `1 - 2\exp(-n/72)`,
the output pair `(z^j, w^j)` of Algorithm 3 satisfies
`\phi^\lambda(w^j) - \phi^\lambda(\hat{z}) + \frac{1 + \lambda\mu}{\lambda(2 + \lambda\mu)}
\|\hat{z} - z^j\|^2 \le 12\tau + 57\kappa\tau`. -/
theorem pb_boost_high_prob {d : ℕ} {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    (prob : CompositeObjective d Ω) {lam : ℝ} (hlam : 0 < lam)
    {zBar : EuclideanSpace ℝ (Fin d)} (_hzBar : zBar ∈ prob.domH)
    {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {τ : ℝ} (hτ : 0 < τ) (hκ : 1 ≤ prob.condNum)
    (hq_bound : 18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ) ≤ (q : ℝ))
    {zw : Ω₀ → Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzw_meas : Measurable zw)
    (hzw_mem : ∀ ω j, (zw ω j).1 ∈ prob.domH ∧ (zw ω j).2 ∈ prob.domH)
    {ξ_rge : Fin n → Fin q → Ω₀ → Ω}
    (hξ_meas : ∀ j i, Measurable (ξ_rge j i))
    (hξ_law : ∀ j i, ℙ.map (ξ_rge j i) = prob.P)
    (hξ_indep : iIndepFun (Function.uncurry ξ_rge) ℙ)
    (hindep_zw_rge : IndepFun zw (fun ω (p : Fin n × Fin q) ↦ ξ_rge p.1 p.2 ω) ℙ)
    (hB_indep :
      let B : Fin n → Set Ω₀ := fun j ↦
        {ω | prob.proxObj lam zBar (zw ω j).2 -
            prob.proxObj lam zBar (prob.proxPoint lam zBar) +
          (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
            ‖prob.proxPoint lam zBar - (zw ω j).1‖ ^ 2 ≤ τ}
      iIndepFun (fun j ω ↦ (B j).indicator (fun _ ↦ (1 : ℝ)) ω) ℙ)
    (hB_prob :
      let B : Fin n → Set Ω₀ := fun j ↦
        {ω | prob.proxObj lam zBar (zw ω j).2 -
            prob.proxObj lam zBar (prob.proxPoint lam zBar) +
          (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
            ‖prob.proxPoint lam zBar - (zw ω j).1‖ ^ 2 ≤ τ}
      ∀ j, (3 / 4 : ℝ) ≤ ℙ.real (B j)) :
    1 - 2 * Real.exp (-(n : ℝ) / 72) ≤
      ℙ.real {ω |
        let out := pbOutput prob lam zBar (zw ω) (fun j i ↦ ξ_rge j i ω) hn
        prob.proxObj lam zBar out.2 -
          prob.proxObj lam zBar (prob.proxPoint lam zBar) +
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
          ‖prob.proxPoint lam zBar - out.1‖ ^ 2 ≤
        12 * τ + 57 * prob.condNum * τ} := by
  have hμ_pos : 0 < prob.μ := prob.mu_pos
  have hL_pos : 0 < prob.L := prob.L_pos
  have h1μ_pos : 0 < 1 + lam * prob.μ := by positivity
  have h2μ_pos : 0 < 2 + lam * prob.μ := by positivity
  let zHat := prob.proxPoint lam zBar
  let B : Fin n → Set Ω₀ := fun j ↦
    {ω | prob.proxObj lam zBar (zw ω j).2 - prob.proxObj lam zBar zHat +
      (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw ω j).1‖ ^ 2 ≤ τ}
  let E₁ : Set Ω₀ := {ω | 2 * n < 3 * (Finset.univ.filter fun j ↦ ω ∈ B j).card}
  have hB_meas : ∀ j : Fin n, MeasurableSet (B j) := by
    intro j
    have hw_meas : Measurable (fun ω ↦ (zw ω j).2) :=
      measurable_snd.comp ((measurable_pi_apply j).comp hzw_meas)
    have hz_meas : Measurable (fun ω ↦ (zw ω j).1) :=
      measurable_fst.comp ((measurable_pi_apply j).comp hzw_meas)
    have hprox_meas : Measurable (fun ω ↦ prob.proxObj lam zBar (zw ω j).2) := by
      have heq : (fun ω ↦ prob.proxObj lam zBar (zw ω j).2) =
          fun ω ↦ prob.compositeObj (zw ω j).2 + (1 / (2 * lam)) * ‖(zw ω j).2 - zBar‖ ^ 2 := by
        ext ω; exact prob.proxObj_apply lam zBar (zw ω j).2
      rw [heq]
      exact (prob.measurable_compositeObj_comp hw_meas (fun ω ↦ (hzw_mem ω j).2)).add
        (measurable_const.mul ((hw_meas.sub measurable_const).norm.pow_const 2))
    have hquad_meas : Measurable (fun ω ↦
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (zw ω j).1‖ ^ 2) :=
      measurable_const.mul ((measurable_const.sub hz_meas).norm.pow_const 2)
    exact measurableSet_le ((hprox_meas.sub measurable_const).add hquad_meas) measurable_const
  have hE1_prob : 1 - Real.exp (-(n : ℝ) / 72) ≤ ℙ.real E₁ :=
    hoeffding_bernoulli_two_thirds hn hB_meas hB_indep hB_prob
  -- Express E₁ as a measurable preimage under `zw`
  let Z := Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let DomZ : Set Z := {z | ∀ j : Fin n, (z j).1 ∈ prob.domH ∧ (z j).2 ∈ prob.domH}
  have hDomZ_meas : MeasurableSet DomZ := by
    have heq : DomZ = ⋂ j : Fin n,
        (((fun z : Z ↦ (z j).1) ⁻¹' prob.domH) ∩ ((fun z : Z ↦ (z j).2) ⁻¹' prob.domH)) := by
      ext z; simp [DomZ]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    exact (prob.domH_closed.measurableSet.preimage
        (measurable_fst.comp (measurable_pi_apply j))).inter
      (prob.domH_closed.measurableSet.preimage
        (measurable_snd.comp (measurable_pi_apply j)))
  let E₁_sub : Set DomZ := {z : DomZ |
    2 * n < 3 * (Finset.univ.filter fun j : Fin n ↦
      prob.proxObj lam zBar (z.1 j).2 - prob.proxObj lam zBar zHat +
        (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (z.1 j).1‖ ^ 2 ≤ τ).card}
  have hE1_sub_meas : MeasurableSet E₁_sub := by
    let ind : Fin n → DomZ → ℝ := fun j z ↦
      if prob.proxObj lam zBar (z.1 j).2 - prob.proxObj lam zBar zHat +
          (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (z.1 j).1‖ ^ 2 ≤ τ
      then (1 : ℝ) else 0
    have hind_meas : ∀ j : Fin n, Measurable (ind j) := by
      intro j
      have hw_sub : Measurable (fun z : DomZ ↦ (z.1 j).2) :=
        measurable_snd.comp ((measurable_pi_apply j).comp measurable_subtype_coe)
      have hz_sub : Measurable (fun z : DomZ ↦ (z.1 j).1) :=
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_subtype_coe)
      have hprox_sub : Measurable (fun z : DomZ ↦ prob.proxObj lam zBar (z.1 j).2) := by
        have heq : (fun z : DomZ ↦ prob.proxObj lam zBar (z.1 j).2) =
            fun z : DomZ ↦
              prob.compositeObj (z.1 j).2 + (1 / (2 * lam)) * ‖(z.1 j).2 - zBar‖ ^ 2 := by
          ext z; exact prob.proxObj_apply lam zBar (z.1 j).2
        rw [heq]
        exact (prob.measurable_compositeObj_comp hw_sub (fun z ↦ (z.2 j).2)).add
          (measurable_const.mul ((hw_sub.sub measurable_const).norm.pow_const 2))
      have hquad_sub : Measurable (fun z : DomZ ↦
          (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (z.1 j).1‖ ^ 2) :=
        measurable_const.mul ((measurable_const.sub hz_sub).norm.pow_const 2)
      have hset : MeasurableSet {z : DomZ |
          prob.proxObj lam zBar (z.1 j).2 - prob.proxObj lam zBar zHat +
            (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) * ‖zHat - (z.1 j).1‖ ^ 2 ≤ τ} :=
        measurableSet_le ((hprox_sub.sub measurable_const).add hquad_sub) measurable_const
      exact Measurable.ite hset measurable_const measurable_const
    have hsum_eq : ∀ z : DomZ, (∑ j : Fin n, ind j z) =
        ((Finset.univ.filter fun j : Fin n ↦
          prob.proxObj lam zBar (z.1 j).2 - prob.proxObj lam zBar zHat +
            (1 + lam * prob.μ) / (lam * (2 + lam * prob.μ)) *
              ‖zHat - (z.1 j).1‖ ^ 2 ≤ τ).card : ℝ) := by
      intro z
      simp only [ind, ← Finset.sum_boole]
    have heq : E₁_sub = {z : DomZ | 2 * (n : ℝ) < 3 * ∑ j : Fin n, ind j z} := by
      ext z
      simp only [E₁_sub, Set.mem_ofPred_eq, hsum_eq]
      exact_mod_cast Iff.rfl
    rw [heq]
    exact measurableSet_lt measurable_const
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ hind_meas j))
  let E₁_z : Set Z := Subtype.val '' E₁_sub
  have hE1_z_meas : MeasurableSet E₁_z :=
    (MeasurableEmbedding.subtype_coe hDomZ_meas).measurableSet_image.mpr hE1_sub_meas
  have hE1_z_sub_DomZ : E₁_z ⊆ DomZ := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hE1_preimage : E₁ = zw ⁻¹' E₁_z := by
    ext ω
    simp only [E₁, E₁_z, E₁_sub, B, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hω
      exact ⟨⟨zw ω, hzw_mem ω⟩, hω, rfl⟩
    · rintro ⟨z, hz, hzeq⟩
      rw [← hzeq]
      exact hz
  -- Apply Fubini on `ℙ.map (zw, U) = (ℙ.map zw).prod (ℙ.map U)`
  let Ξ := Fin n × Fin q → Ω
  let U : Ω₀ → Ξ := fun ω p ↦ ξ_rge p.1 p.2 ω
  have hU_meas : Measurable U := Measurable.of_eval fun p ↦ hξ_meas p.1 p.2
  let P_Z : Measure Z := ℙ.map zw
  let P_Ξ : Measure Ξ := ℙ.map U
  have hprod : ℙ.map (fun ω ↦ (zw ω, U ω)) = P_Z.prod P_Ξ :=
    (indepFun_iff_map_prod_eq_prod_map_map hzw_meas.aemeasurable hU_meas.aemeasurable).mp
      hindep_zw_rge
  let δ : ℝ := (prob.L / 3) * Real.sqrt (2 * lam * τ / (1 + lam * prob.μ))
  have hδ_pos : 0 < δ := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hq_rge : 4 * prob.σ ^ 2 / δ ^ 2 ≤ (q : ℝ) := by
    have hδ_sq : δ ^ 2 = 2 * lam * prob.L ^ 2 * τ / (9 * (1 + lam * prob.μ)) := by
      simp only [δ, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * τ / (1 + lam * prob.μ))]
      field_simp
      ring
    have h4_eq : 4 * prob.σ ^ 2 / δ ^ 2 =
        18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ) := by
      rw [hδ_sq]
      field_simp
      ring
    rw [h4_eq]
    exact hq_bound
  let S_G : Set (Z × Ξ) := {p |
    ‖rgeEstimate prob.s (pbPivotPoint p.1 hn) (fun j i ↦ p.2 (j, i)) hn -
      prob.gradF (pbPivotPoint p.1 hn)‖ ≤ 3 * δ}
  have hSG_meas : MeasurableSet S_G := by
    have hpiv_meas : Measurable (fun p : Z × Ξ ↦ pbPivotPoint p.1 hn) :=
      (measurable_pbPivotPoint measurable_id hn).comp measurable_fst
    have hξp_meas : Measurable (fun p : Z × Ξ ↦ fun (j : Fin n) (i : Fin q) ↦ p.2 (j, i)) :=
      Measurable.of_eval fun j ↦
        Measurable.of_eval fun i ↦ (measurable_pi_apply (j, i)).comp measurable_snd
    have hrge_meas : Measurable (fun p : Z × Ξ ↦
        rgeEstimate prob.s (pbPivotPoint p.1 hn) (fun j i ↦ p.2 (j, i)) hn) :=
      (measurable_rgeEstimate_pair prob hn).comp (hpiv_meas.prodMk hξp_meas)
    exact measurableSet_le (hrge_meas.sub (prob.gradF_meas.comp hpiv_meas)).norm measurable_const
  let E₂ : Set Ω₀ := {ω |
    ‖pbGradEst prob (zw ω) (fun j i ↦ ξ_rge j i ω) hn -
      prob.gradF (pbPivotPoint (zw ω) hn)‖ ≤ 3 * δ}
  have hE12_pre : E₁ ∩ E₂ = (fun ω ↦ (zw ω, U ω)) ⁻¹' ((E₁_z ×ˢ Set.univ) ∩ S_G) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
      hE1_preimage]
    rfl
  have hE12_meas_eq : ℙ (E₁ ∩ E₂) = (P_Z.prod P_Ξ) ((E₁_z ×ˢ Set.univ) ∩ S_G) := by
    rw [hE12_pre, ← hprod]
    exact (Measure.map_apply (hzw_meas.prodMk hU_meas)
      ((hE1_z_meas.prod MeasurableSet.univ).inter hSG_meas)).symm
  have hrge_fiber : ∀ z ∈ E₁_z,
      ENNReal.ofReal (1 - Real.exp (-(n : ℝ) / 72)) ≤
        P_Ξ (Prod.mk z ⁻¹' ((E₁_z ×ˢ Set.univ) ∩ S_G)) := by
    intro z hz
    have hfib_eq : Prod.mk z ⁻¹' ((E₁_z ×ˢ Set.univ) ∩ S_G) =
        {u : Ξ | ‖rgeEstimate prob.s (pbPivotPoint z hn) (fun j i ↦ u (j, i)) hn -
          prob.gradF (pbPivotPoint z hn)‖ ≤ 3 * δ} := by
      ext u
      simp [hz, S_G]
    rw [hfib_eq]
    have hx_mem : pbPivotPoint z hn ∈ prob.domH :=
      pbPivotPoint_mem prob (fun j ↦ (hE1_z_sub_DomZ hz j).2) hn
    let ξ' : Fin n → Fin q → Ξ → Ω := fun j i u ↦ u (j, i)
    have hξ'_meas : ∀ j i, Measurable (ξ' j i) := fun j i ↦ measurable_pi_apply (j, i)
    have hξ'_law : ∀ j i, P_Ξ.map (ξ' j i) = prob.P := by
      intro j i
      simp only [P_Ξ]
      rw [Measure.map_map (hξ'_meas j i) hU_meas]
      exact hξ_law j i
    have hξ'_indep : iIndepFun (Function.uncurry ξ') P_Ξ := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      have hmeas_inter : MeasurableSet (⋂ p ∈ S, Function.uncurry ξ' p ⁻¹' sets p) :=
        Finset.measurableSet_biInter S fun p hp ↦ (hsets p hp).preimage
          (measurable_pi_apply p)
      simp only [P_Ξ]
      rw [Measure.map_apply hU_meas hmeas_inter]
      have hU_inter : U ⁻¹' (⋂ p ∈ S, Function.uncurry ξ' p ⁻¹' sets p) =
          ⋂ p ∈ S, Function.uncurry ξ_rge p ⁻¹' sets p := by
        ext ω; simp [U, ξ']
      rw [hU_inter, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hξ_indep) S hsets]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hmap_p :=
        Measure.map_apply (μ := ℙ) hU_meas ((hsets p hp).preimage (measurable_pi_apply p))
      exact hmap_p.symm
    have hconc := rge_concentration prob hx_mem hn hq hδ_pos hq_rge hξ'_meas hξ'_law hξ'_indep
    have htoReal : ENNReal.ofReal (P_Ξ.real
        {u : Ξ | ‖rgeEstimate prob.s (pbPivotPoint z hn) (fun j i ↦ u (j, i)) hn -
          prob.gradF (pbPivotPoint z hn)‖ ≤ 3 * δ}) =
        P_Ξ {u : Ξ | ‖rgeEstimate prob.s (pbPivotPoint z hn) (fun j i ↦ u (j, i)) hn -
          prob.gradF (pbPivotPoint z hn)‖ ≤ 3 * δ} :=
      ENNReal.ofReal_toReal (measure_ne_top P_Ξ _)
    rw [← htoReal]
    exact ENNReal.ofReal_le_ofReal hconc
  have hprod_ge :
      ENNReal.ofReal (1 - Real.exp (-(n : ℝ) / 72)) * P_Z E₁_z ≤
        (P_Z.prod P_Ξ) ((E₁_z ×ˢ Set.univ) ∩ S_G) := by
    rw [Measure.prod_apply ((hE1_z_meas.prod MeasurableSet.univ).inter hSG_meas)]
    have hzero : ∀ z ∉ E₁_z, P_Ξ (Prod.mk z ⁻¹' ((E₁_z ×ˢ Set.univ) ∩ S_G)) = 0 := by
      intro z hz
      have hempty : Prod.mk z ⁻¹' ((E₁_z ×ˢ Set.univ) ∩ S_G) = ∅ := by
        ext u; simp [hz]
      rw [hempty, measure_empty]
    have hind_eq : (fun z ↦ P_Ξ (Prod.mk z ⁻¹' ((E₁_z ×ˢ Set.univ) ∩ S_G))) =
        E₁_z.indicator (fun z ↦ P_Ξ (Prod.mk z ⁻¹' ((E₁_z ×ˢ Set.univ) ∩ S_G))) := by
      ext z
      by_cases hz : z ∈ E₁_z
      · simp [hz]
      · simp [hz]
    rw [hind_eq, lintegral_indicator hE1_z_meas]
    calc
      ENNReal.ofReal (1 - Real.exp (-(n : ℝ) / 72)) * P_Z E₁_z
        = ∫⁻ _z in E₁_z, ENNReal.ofReal (1 - Real.exp (-(n : ℝ) / 72)) ∂P_Z := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ z in E₁_z, P_Ξ (Prod.mk z ⁻¹' ((E₁_z ×ˢ Set.univ) ∩ S_G)) ∂P_Z :=
            setLIntegral_mono' hE1_z_meas hrge_fiber
  have hPZ_E1 : P_Z E₁_z = ℙ E₁ := by
    rw [hE1_preimage]
    exact Measure.map_apply hzw_meas hE1_z_meas
  have hE12_ennreal :
      ENNReal.ofReal (1 - Real.exp (-(n : ℝ) / 72)) * ℙ E₁ ≤ ℙ (E₁ ∩ E₂) := by
    rw [hE12_meas_eq, ← hPZ_E1]
    exact hprod_ge
  have hexp_le_one : Real.exp (-(n : ℝ) / 72) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hE12_real :
      (1 - Real.exp (-(n : ℝ) / 72)) * ℙ.real E₁ ≤ ℙ.real (E₁ ∩ E₂) := by
    have hto := ENNReal.toReal_mono (measure_ne_top ℙ (E₁ ∩ E₂)) hE12_ennreal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hto
    exact hto
  have hE12_sq : 1 - 2 * Real.exp (-(n : ℝ) / 72) ≤ ℙ.real (E₁ ∩ E₂) := by
    have hmul : (1 - Real.exp (-(n : ℝ) / 72)) ^ 2 ≤
        (1 - Real.exp (-(n : ℝ) / 72)) * ℙ.real E₁ := by
      have hsq_eq : (1 - Real.exp (-(n : ℝ) / 72)) ^ 2 =
          (1 - Real.exp (-(n : ℝ) / 72)) * (1 - Real.exp (-(n : ℝ) / 72)) := sq _
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_left hE1_prob (by linarith)
    have hsq_ge : 1 - 2 * Real.exp (-(n : ℝ) / 72) ≤ (1 - Real.exp (-(n : ℝ) / 72)) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp (-(n : ℝ) / 72))]
    linarith
  refine hE12_sq.trans (measureReal_mono fun ω hω ↦ ?_)
  obtain ⟨hω1, hω2⟩ := hω
  dsimp only [E₂, Set.mem_ofPred_eq] at hω2
  have h3δ : 3 * δ = prob.L * Real.sqrt (2 * lam * τ / (1 + lam * prob.μ)) := by
    simp only [δ]; ring
  rw [h3δ] at hω2
  exact pb_deterministic_boost_bound prob hlam zBar hn hτ hκ (hzw_mem ω)
    (fun j i ↦ ξ_rge j i ω) hω1 hω2

end Analysis

end Papers.arxiv_2402_08992
