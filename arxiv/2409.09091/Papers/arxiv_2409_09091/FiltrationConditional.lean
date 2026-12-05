module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09091.RunoffDynamics

/-!
# Filtration Measurability, Future $\sigma$-Algebra Decomposition, and One-Step Conditional Means

This module establishes the $\sigma$-algebra inclusions $\mathcal{F}_t \subseteq \mathcal{E}_{t+1}$
and $\mathcal{H}_t \subseteq \mathcal{G}_{t+1}$, measurability of $B_{t+1}$, $\mathrm{SC}_t$,
$\mathrm{SCB}_t$, $F_t$, and $G_t$ with respect to $\mathcal{F}_t$ (and $\mathcal{E}_t$ under
deterministic capacity $C_t = c$), the future $\sigma$-algebra decomposition
$\sigma(B_s, R_s, C_s : s > t) = \sigma(B_{t+1}) \vee \sigma(R_s, C_s : s > t)$, integrability
propagation across all cell and aggregate processes, and the one-step conditional backlog
recursions under `IsBacklogFirstSharing`.

## Main declarations

- `Papers.«arxiv-2409.09091».calF_le_calE_add_one`,
  `Papers.«arxiv-2409.09091».calH_le_calG_add_one`:
  step inclusions $\mathcal{F}_t \le \mathcal{E}_{t+1}$ and $\mathcal{H}_t \le \mathcal{G}_{t+1}$.
- `Papers.«arxiv-2409.09091».measurable_backlogAgg_add_one_calF`,
  `Papers.«arxiv-2409.09091».measurableSet_scEvent_calF`,
  `Papers.«arxiv-2409.09091».measurable_unprocessedReported_calF`,
  `Papers.«arxiv-2409.09091».measurable_backlogRetention_calF`:
  $\mathcal{F}_t$-measurability of $B_{t+1}$, $\mathrm{SC}_t$, $F_t$, and $G_t$.
- `Papers.«arxiv-2409.09091».futureSystemSigma_eq_sup`:
  decomposition $\sigma(B_s, R_s, C_s : s > t) = \sigma(B_{t+1}) \sqcup \sigma(R_s, C_s : s > t)$.
- `Papers.«arxiv-2409.09091».condExp_backlog_succ_eq`,
  `Papers.«arxiv-2409.09091».condExp_backlog_succ_eq_unprocessed`,
  `Papers.«arxiv-2409.09091».sum_condExp_backlog_succ_eq`:
  one-step conditional expectation of $B_{i,t-i+1}$ given $\mathcal{F}_t \sqcup \mathcal{G}_t$ and
  aggregate summation to $B_{t+1}$.

## Source correspondence

- `Backlog_v5.tex:239-240`: `calF_le_calE_add_one`, `calH_le_calG_add_one`,
  `measurable_backlogAgg_add_one_calF`, `measurable_B_succ_calH`, `measurableSet_scEvent_calF`,
  `measurable_backlogAgg_add_one_calE_of_const`.
- `Backlog_v5.tex:400-413, 498`: `measurable_backlogProcProb_calF`,
  `measurable_reportedProcProb_calF`, `measurable_unprocessedReported_calF`,
  `measurable_backlogRetention_calF`.
- `Backlog_v5.tex:435-448` (`\label{eq:backlog_b_and_r}`): `condExp_backlog_succ_eq`,
  `condExp_backlog_succ_eq_unprocessed`, `sum_condExp_backlog_succ_eq`.
- `Backlog_v5.tex:544-546`: `futureSystemSigma_eq_sup`.
-/

public section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory
open scoped BigOperators

section FiltrationMeasurability

variable {Ω : Type*}

private lemma measurable_unprocessedReported_of_meas {m : MeasurableSpace Ω} (i₀ : ℤ) (J : ℕ)
    (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ)
    (hB : Measurable[m] (backlogAgg i₀ B t)) (hR : Measurable[m] (reportedAgg J R t))
    (hCm : Measurable[m] (C t)) :
    Measurable[m] (unprocessedReported i₀ J B R C t) := by
  have hsc : MeasurableSet[m] (scEvent i₀ J B R C t) := by
    rw [scEvent_def]; exact measurableSet_le (hB.add hR) hCm
  have hscb : MeasurableSet[m] (scbEvent i₀ B C t) := by
    rw [scbEvent_def]; exact measurableSet_le hB hCm
  have hconst1 : Measurable[m] (fun _ : Ω ↦ (1 : ℝ)) := measurable_const
  have hunp : Measurable[m] (reportedUnprocProb i₀ J B R C t) := by
    rw [reportedUnprocProb_def]
    exact (hconst1.indicator hscb.compl).add
      ((hconst1.sub ((hCm.sub hB).div hR)).indicator (hsc.compl.inter hscb))
  rw [unprocessedReported_def]
  exact hR.mul hunp

private lemma measurable_backlogRetention_of_meas {m : MeasurableSpace Ω} (i₀ : ℤ)
    (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ)
    (hB : Measurable[m] (backlogAgg i₀ B t)) (hCm : Measurable[m] (C t)) :
    Measurable[m] (backlogRetention i₀ B C t) := by
  have hscb : MeasurableSet[m] (scbEvent i₀ B C t) := by
    rw [scbEvent_def]; exact measurableSet_le hB hCm
  have hconst1 : Measurable[m] (fun _ : Ω ↦ (1 : ℝ)) := measurable_const
  rw [backlogRetention_def]
  exact (hconst1.sub (hCm.div hB)).indicator hscb.compl

/-- Under deterministic period-`t` capacity `C_t = c`, `unprocessedReported` ($F_t$) is
`calE_t`-measurable. -/
theorem measurable_unprocessedReported_calE_of_const (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ)
    (C : ℤ → Ω → ℝ) {t : ℤ} {c : ℝ} (hC : ∀ ω, C t ω = c) :
    Measurable[calE i₀ J B R t] (unprocessedReported i₀ J B R C t) :=
  measurable_unprocessedReported_of_meas i₀ J B R C t
    (measurable_backlogAgg_calE i₀ J B R (le_refl t))
    (measurable_reportedAgg_calE i₀ J B R (le_refl t))
    (by rw [funext hC]; exact measurable_const)

/-- Under deterministic period-`t` capacity `C_t = c`, `backlogRetention` ($G_t$) is
`calE_t`-measurable. -/
theorem measurable_backlogRetention_calE_of_const (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ)
    (C : ℤ → Ω → ℝ) {t : ℤ} {c : ℝ} (hC : ∀ ω, C t ω = c) :
    Measurable[calE i₀ J B R t] (backlogRetention i₀ B C t) :=
  measurable_backlogRetention_of_meas i₀ B C t
    (measurable_backlogAgg_calE i₀ J B R (le_refl t))
    (by rw [funext hC]; exact measurable_const)

/-- For any future period `s > t`, `unprocessedReported` ($F_s$) is
`futureSystemSigma`-measurable. -/
theorem measurable_unprocessedReported_futureSystemSigma (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ)
    (C : ℤ → Ω → ℝ) {t s : ℤ} (hts : t < s) :
    Measurable[futureSystemSigma i₀ J B R C t] (unprocessedReported i₀ J B R C s) :=
  have hgen := (futureSystemSigma_le_iff i₀ J B R C t _).mp le_rfl s hts
  measurable_unprocessedReported_of_meas i₀ J B R C s hgen.1.1 hgen.1.2 hgen.2

/-- For any future period `s > t`, `backlogRetention` ($G_s$) is
`futureSystemSigma`-measurable. -/
theorem measurable_backlogRetention_futureSystemSigma (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ)
    (C : ℤ → Ω → ℝ) {t s : ℤ} (hts : t < s) :
    Measurable[futureSystemSigma i₀ J B R C t] (backlogRetention i₀ B C s) :=
  have hgen := (futureSystemSigma_le_iff i₀ J B R C t _).mp le_rfl s hts
  measurable_backlogRetention_of_meas i₀ B C s hgen.1.1 hgen.2

/-- `unprocessedReported` ($F_t$) is measurable with respect to `calE_t ⊔ presentCapFutureAggSigma`
because `B_t, R_t` belong to `calE_t` and `C_t` belongs to `presentCapFutureAggSigma`. -/
theorem measurable_unprocessedReported_calE_sup_presentCap (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ)
    (C : ℤ → Ω → ℝ) (t : ℤ) :
    Measurable[calE i₀ J B R t ⊔ presentCapFutureAggSigma J R C t]
      (unprocessedReported i₀ J B R C t) :=
  measurable_unprocessedReported_of_meas i₀ J B R C t
    ((measurable_backlogAgg_calE i₀ J B R le_rfl).mono le_sup_left le_rfl)
    ((measurable_reportedAgg_calE i₀ J B R le_rfl).mono le_sup_left le_rfl)
    (((presentCapFutureAggSigma_le_iff J R C t _).mp le_rfl).1.mono le_sup_right le_rfl)

/-- `backlogRetention` ($G_t$) is measurable with respect to `calE_t ⊔ presentCapFutureAggSigma`. -/
theorem measurable_backlogRetention_calE_sup_presentCap (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ)
    (C : ℤ → Ω → ℝ) (t : ℤ) :
    Measurable[calE i₀ J B R t ⊔ presentCapFutureAggSigma J R C t]
      (backlogRetention i₀ B C t) :=
  measurable_backlogRetention_of_meas i₀ B C t
    ((measurable_backlogAgg_calE i₀ J B R le_rfl).mono le_sup_left le_rfl)
    (((presentCapFutureAggSigma_le_iff J R C t _).mp le_rfl).1.mono le_sup_right le_rfl)

end FiltrationMeasurability

section RunoffFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {i₀ : ℤ} {J : ℕ}
  {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}

/-- Under `IsClaimsRunoff`, `calH` is a sub-$\sigma$-algebra of the ambient space. -/
theorem calH_le (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) : calH B R P t ≤ mΩ := by
  rw [calH_le_iff]
  exact fun i j _ ↦ ⟨⟨hAx.measurable_R i j, hAx.measurable_B i j⟩, hAx.measurable_P i j⟩

/-- Under `IsClaimsRunoff`, `calG` is a sub-$\sigma$-algebra of the ambient space. -/
theorem calG_le (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) : calG B R t ≤ mΩ :=
  (calG_le_calH B R P t).trans (calH_le hAx t)

/-- Under `IsClaimsRunoff`, `calF` is a sub-$\sigma$-algebra of the ambient space. -/
theorem calF_le (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) : calF i₀ J B R P t ≤ mΩ :=
  (calF_le_calH i₀ J B R P t).trans (calH_le hAx t)

/-- Under `IsClaimsRunoff`, `calE` is a sub-$\sigma$-algebra of the ambient space. -/
theorem calE_le (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) : calE i₀ J B R t ≤ mΩ :=
  (calE_le_calF i₀ J B R P t).trans (calF_le hAx t)

/-- Ambient measurability of `reportedAgg`. -/
theorem measurable_reportedAgg (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    Measurable (reportedAgg J R t) :=
  (measurable_reportedAgg_calE i₀ J B R le_rfl).mono (calE_le hAx t) le_rfl

/-- Ambient measurability of `backlogAgg`. -/
theorem measurable_backlogAgg (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    Measurable (backlogAgg i₀ B t) :=
  (measurable_backlogAgg_calE i₀ J B R le_rfl).mono (calE_le hAx t) le_rfl

/-- Ambient measurability of `processedAgg`. -/
theorem measurable_processedAgg (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    Measurable (processedAgg i₀ P t) :=
  (measurable_processedAgg_calF i₀ J B R P le_rfl).mono (calF_le hAx t) le_rfl

/-- Under `IsClaimsRunoff`, `futureSystemSigma` is a sub-$\sigma$-algebra of the ambient space. -/
theorem futureSystemSigma_le (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    futureSystemSigma i₀ J B R C t ≤ mΩ := by
  rw [futureSystemSigma_le_iff]
  exact fun s _ ↦ ⟨⟨measurable_backlogAgg hAx s, measurable_reportedAgg hAx s⟩, hAx.measurable_C s⟩

/-- Under `IsClaimsRunoff`, `futureAggSigma` is a sub-$\sigma$-algebra of the ambient space. -/
theorem futureAggSigma_le (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    futureAggSigma J R C t ≤ mΩ := by
  rw [futureAggSigma_le_iff]
  exact fun s _ ↦ ⟨measurable_reportedAgg hAx s, hAx.measurable_C s⟩

/-- Under `IsClaimsRunoff`, `presentCapFutureAggSigma` is a sub-$\sigma$-algebra of the ambient
space. -/
theorem presentCapFutureAggSigma_le (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    presentCapFutureAggSigma J R C t ≤ mΩ := by
  rw [presentCapFutureAggSigma_le_iff]
  exact ⟨hAx.measurable_C t, fun s _ ↦ ⟨measurable_reportedAgg hAx s, hAx.measurable_C s⟩⟩

/-- Inclusion `calF_t ≤ calE_{t+1}` deduced from the aggregate backlog recursion. -/
theorem calF_le_calE_add_one (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    calF i₀ J B R P t ≤ calE i₀ J B R (t + 1) := by
  rw [calF_le_iff]
  intro s hs
  refine ⟨⟨measurable_reportedAgg_calE i₀ J B R (by omega),
    measurable_backlogAgg_calE i₀ J B R (by omega)⟩, ?_⟩
  have hP :
      processedAgg i₀ P s =
        fun ω ↦ backlogAgg i₀ B s ω + reportedAgg J R s ω - backlogAgg i₀ B (s + 1) ω := by
    ext ω; linarith [backlogAgg_add_one_eq hAx s ω]
  rw [hP]
  exact ((measurable_backlogAgg_calE i₀ J B R (by omega)).add
    (measurable_reportedAgg_calE i₀ J B R (by omega))).sub
    (measurable_backlogAgg_calE i₀ J B R (by omega))

/-- Inclusion `calH_t ≤ calG_{t+1}` deduced from cell-level backlog dynamics. -/
theorem calH_le_calG_add_one (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    calH B R P t ≤ calG B R (t + 1) := by
  rw [calH_le_iff]
  intro i j hij
  refine ⟨⟨measurable_R_calG B R (by omega), measurable_B_calG B R (by omega)⟩, ?_⟩
  have hP : P i j = fun ω ↦ B i j ω + R i j ω - B i (j + 1) ω := by
    ext ω; linarith [hAx.backlog_dynamics_all i j ω]
  rw [hP]
  exact ((measurable_B_calG B R (by omega)).add (measurable_R_calG B R (by omega))).sub
    (measurable_B_calG B R (by push_cast; omega))

/-- Next-period aggregate backlog `backlogAgg i₀ B (t + 1)` is `calF_t`-measurable. -/
theorem measurable_backlogAgg_add_one_calF (hAx : IsClaimsRunoff i₀ J B R P C) (t : ℤ) :
    Measurable[calF i₀ J B R P t] (backlogAgg i₀ B (t + 1)) := by
  have heq :
      backlogAgg i₀ B (t + 1) =
        fun ω ↦ backlogAgg i₀ B t ω + reportedAgg J R t ω - processedAgg i₀ P t ω :=
    funext (backlogAgg_add_one_eq hAx t)
  rw [heq]
  exact ((measurable_backlogAgg_calF i₀ J B R P le_rfl).add
    (measurable_reportedAgg_calF i₀ J B R P le_rfl)).sub
    (measurable_processedAgg_calF i₀ J B R P le_rfl)

/-- Under deterministic period-`t` capacity `C_t = c`, `backlogAgg i₀ B (t + 1)` is
`calE_t`-measurable. -/
theorem measurable_backlogAgg_add_one_calE_of_const (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ}
    (ht : i₀ ≤ t) {c : ℝ} (hC : ∀ ω, C t ω = c) :
    Measurable[calE i₀ J B R t] (backlogAgg i₀ B (t + 1)) := by
  have heq :
      backlogAgg i₀ B (t + 1) =
        fun ω ↦ max (backlogAgg i₀ B t ω + reportedAgg J R t ω - c) 0 := by
    ext ω; rw [backlogAgg_add_one_eq_max hAx ht ω, hC ω]
  rw [heq]
  exact (((measurable_backlogAgg_calE i₀ J B R le_rfl).add
    (measurable_reportedAgg_calE i₀ J B R le_rfl)).sub measurable_const).max measurable_const

/-- Next-delay cell backlog `B i (j + 1)` is `calH_{i+j}`-measurable. -/
theorem measurable_B_succ_calH (hAx : IsClaimsRunoff i₀ J B R P C) (i : ℤ) (j : ℕ) :
    Measurable[calH B R P (i + (j : ℤ))] (B i (j + 1)) := by
  have heq : B i (j + 1) = fun ω ↦ B i j ω + R i j ω - P i j ω :=
    funext (hAx.backlog_dynamics_all i j)
  rw [heq]
  exact ((measurable_B_calH B R P le_rfl).add (measurable_R_calH B R P le_rfl)).sub
    (measurable_P_calH B R P le_rfl)

/-- The sufficient-capacity event `scEvent` belongs to `calF_t` for `t ≥ i₀`. -/
theorem measurableSet_scEvent_calF (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t) :
    MeasurableSet[calF i₀ J B R P t] (scEvent i₀ J B R C t) := by
  rw [scEvent_eq_processed_eq hAx ht]
  exact measurableSet_eq_fun (measurable_processedAgg_calF i₀ J B R P le_rfl)
    ((measurable_backlogAgg_calF i₀ J B R P le_rfl).add
      (measurable_reportedAgg_calF i₀ J B R P le_rfl))

/-- The sufficient-backlog-capacity event `scbEvent` belongs to `calF_t` for `t ≥ i₀`. -/
theorem measurableSet_scbEvent_calF (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t) :
    MeasurableSet[calF i₀ J B R P t] (scbEvent i₀ B C t) := by
  rw [scbEvent_eq_backlog_le_processed hAx ht]
  exact measurableSet_le (measurable_backlogAgg_calF i₀ J B R P le_rfl)
    (measurable_processedAgg_calF i₀ J B R P le_rfl)

/-- `backlogProcProb` is `calF_t`-measurable for `t ≥ i₀`. -/
theorem measurable_backlogProcProb_calF (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ}
    (ht : i₀ ≤ t) : Measurable[calF i₀ J B R P t] (backlogProcProb i₀ B C t) := by
  have hS : MeasurableSet[calF i₀ J B R P t] {ω | backlogAgg i₀ B t ω ≤ processedAgg i₀ P t ω} :=
    scbEvent_eq_backlog_le_processed hAx ht ▸ measurableSet_scbEvent_calF hAx ht
  have hfn :
      backlogProcProb i₀ B C t =
        ({ω' | backlogAgg i₀ B t ω' ≤ processedAgg i₀ P t ω'}).indicator (fun _ ↦ (1 : ℝ)) +
          ({ω' | backlogAgg i₀ B t ω' ≤ processedAgg i₀ P t ω'})ᶜ.indicator
            (fun ω' ↦ processedAgg i₀ P t ω' / backlogAgg i₀ B t ω') :=
    funext (backlogProcProb_eq_of_processed hAx ht)
  rw [hfn]
  have hconst1 : Measurable[calF i₀ J B R P t] (fun _ : Ω ↦ (1 : ℝ)) := measurable_const
  exact (hconst1.indicator hS).add
    (((measurable_processedAgg_calF i₀ J B R P le_rfl).div
      (measurable_backlogAgg_calF i₀ J B R P le_rfl)).indicator hS.compl)

/-- `reportedProcProb` is `calF_t`-measurable for `t ≥ i₀`. -/
theorem measurable_reportedProcProb_calF (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ}
    (ht : i₀ ≤ t) : Measurable[calF i₀ J B R P t] (reportedProcProb i₀ J B R C t) := by
  have hS₁ :
      MeasurableSet[calF i₀ J B R P t]
        {ω | processedAgg i₀ P t ω = backlogAgg i₀ B t ω + reportedAgg J R t ω} :=
    scEvent_eq_processed_eq hAx ht ▸ measurableSet_scEvent_calF hAx ht
  have hS₂ :
      MeasurableSet[calF i₀ J B R P t]
        {ω | backlogAgg i₀ B t ω ≤ processedAgg i₀ P t ω ∧
          processedAgg i₀ P t ω < backlogAgg i₀ B t ω + reportedAgg J R t ω} := by
    rw [← scCompl_inter_scb_eq_processed hAx ht]
    exact (measurableSet_scEvent_calF hAx ht).compl.inter (measurableSet_scbEvent_calF hAx ht)
  have hfn :
      reportedProcProb i₀ J B R C t =
        ({ω' | processedAgg i₀ P t ω' = backlogAgg i₀ B t ω' + reportedAgg J R t ω'}).indicator
          (fun _ ↦ (1 : ℝ)) +
        ({ω' | backlogAgg i₀ B t ω' ≤ processedAgg i₀ P t ω' ∧
            processedAgg i₀ P t ω' < backlogAgg i₀ B t ω' + reportedAgg J R t ω'}).indicator
          (fun ω' ↦ (processedAgg i₀ P t ω' - backlogAgg i₀ B t ω') / reportedAgg J R t ω') :=
    funext (reportedProcProb_eq_of_processed hAx ht)
  rw [hfn]
  have hconst1 : Measurable[calF i₀ J B R P t] (fun _ : Ω ↦ (1 : ℝ)) := measurable_const
  exact (hconst1.indicator hS₁).add
    ((((measurable_processedAgg_calF i₀ J B R P le_rfl).sub
      (measurable_backlogAgg_calF i₀ J B R P le_rfl)).div
      (measurable_reportedAgg_calF i₀ J B R P le_rfl)).indicator hS₂)

/-- `reportedUnprocProb` is `calF_t`-measurable for `t ≥ i₀`. -/
theorem measurable_reportedUnprocProb_calF (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ}
    (ht : i₀ ≤ t) : Measurable[calF i₀ J B R P t] (reportedUnprocProb i₀ J B R C t) := by
  have hfn : reportedUnprocProb i₀ J B R C t = fun ω ↦ 1 - reportedProcProb i₀ J B R C t ω :=
    funext (reportedUnprocProb_eq_sub hAx t)
  rw [hfn]
  exact measurable_const.sub (measurable_reportedProcProb_calF hAx ht)

/-- `unprocessedReported` ($F_t$) is `calF_t`-measurable for `t ≥ i₀`. -/
theorem measurable_unprocessedReported_calF (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ}
    (ht : i₀ ≤ t) : Measurable[calF i₀ J B R P t] (unprocessedReported i₀ J B R C t) := by
  rw [unprocessedReported_def]
  exact (measurable_reportedAgg_calF i₀ J B R P le_rfl).mul
    (measurable_reportedUnprocProb_calF hAx ht)

/-- `backlogRetention` ($G_t$) is `calF_t`-measurable for `t ≥ i₀`. -/
theorem measurable_backlogRetention_calF (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ}
    (ht : i₀ ≤ t) : Measurable[calF i₀ J B R P t] (backlogRetention i₀ B C t) := by
  have hfn : backlogRetention i₀ B C t = fun ω ↦ 1 - backlogProcProb i₀ B C t ω :=
    funext (backlogRetention_eq_sub i₀ B C t)
  rw [hfn]
  exact measurable_const.sub (measurable_backlogProcProb_calF hAx ht)

/-- Ambient measurability of `unprocessedReported` for `t ≥ i₀`. -/
theorem measurable_unprocessedReported (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t) :
    Measurable (unprocessedReported i₀ J B R C t) :=
  (measurable_unprocessedReported_calF hAx ht).mono (calF_le hAx t) le_rfl

/-- Ambient measurability of `backlogRetention` for `t ≥ i₀`. -/
theorem measurable_backlogRetention (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t) :
    Measurable (backlogRetention i₀ B C t) :=
  (measurable_backlogRetention_calF hAx ht).mono (calF_le hAx t) le_rfl

/-- Decomposition of `futureSystemSigma` into `σ(B_{t+1}) ⊔ futureAggSigma` via the Lindley
recursion for `t + 1 ≥ i₀`. -/
theorem futureSystemSigma_eq_sup (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t + 1) :
    futureSystemSigma i₀ J B R C t =
      MeasurableSpace.comap (backlogAgg i₀ B (t + 1)) inferInstance ⊔ futureAggSigma J R C t := by
  apply le_antisymm
  · rw [futureSystemSigma_le_iff]
    intro s hts
    have hs : s = (t + 1) + ((s - (t + 1)).toNat : ℤ) := by omega
    have hfn :
        backlogAgg i₀ B s = fun ω ↦
          lindleyWait (backlogAgg i₀ B (t + 1) ω)
            (fun k ↦ reportedAgg J R ((t + 1) + (k : ℤ)) ω)
            (fun k ↦ C ((t + 1) + (k : ℤ)) ω) (s - (t + 1)).toNat := by
      ext ω
      conv_lhs => rw [hs]
      exact backlogAgg_eq_lindleyWait hAx ht ω (s - (t + 1)).toNat
    have hfut :
        ∀ u > t,
          Measurable[MeasurableSpace.comap (backlogAgg i₀ B (t + 1)) inferInstance ⊔
              futureAggSigma J R C t] (reportedAgg J R u) ∧
            Measurable[MeasurableSpace.comap (backlogAgg i₀ B (t + 1)) inferInstance ⊔
              futureAggSigma J R C t] (C u) :=
      (futureAggSigma_le_iff J R C t _).mp le_sup_right
    refine ⟨⟨?_, (hfut s hts).1⟩, (hfut s hts).2⟩
    rw [hfn]
    have hw₀ :
        Measurable[MeasurableSpace.comap (backlogAgg i₀ B (t + 1)) inferInstance ⊔
            futureAggSigma J R C t] (backlogAgg i₀ B (t + 1)) :=
      measurable_iff_comap_le.mpr le_sup_left
    exact @measurable_lindleyWait Ω
      (MeasurableSpace.comap (backlogAgg i₀ B (t + 1)) inferInstance ⊔ futureAggSigma J R C t)
      _ _ _ _ hw₀
      (fun k _ ↦ (hfut ((t + 1) + (k : ℤ)) (by omega)).1)
      (fun k _ ↦ (hfut ((t + 1) + (k : ℤ)) (by omega)).2)
  · refine sup_le ?_ ?_
    · rw [← measurable_iff_comap_le]
      exact (((futureSystemSigma_le_iff i₀ J B R C t _).mp le_rfl (t + 1) (by omega)).1).1
    · rw [futureAggSigma_le_iff]
      intro s hts
      have hgen := (futureSystemSigma_le_iff i₀ J B R C t _).mp le_rfl s hts
      exact ⟨hgen.1.2, hgen.2⟩

/-- Also `futureSystemSigma` is contained in `calE_t ⊔ presentCapFutureAggSigma` for `t ≥ i₀`,
because `B_{t+1} = max(B_t + R_t - C_t, 0)` is measurable there. -/
theorem futureSystemSigma_le_calE_sup_presentCap (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ}
    (ht : i₀ ≤ t) :
    futureSystemSigma i₀ J B R C t ≤
      calE i₀ J B R t ⊔ presentCapFutureAggSigma J R C t := by
  have heq :
      backlogAgg i₀ B (t + 1) =
        fun ω ↦ max (backlogAgg i₀ B t ω + reportedAgg J R t ω - C t ω) 0 :=
    funext (backlogAgg_add_one_eq_max hAx ht)
  rw [futureSystemSigma_eq_sup hAx (by omega)]
  refine sup_le ?_ ?_
  · rw [← measurable_iff_comap_le, heq]
    have hB : Measurable[calE i₀ J B R t ⊔ presentCapFutureAggSigma J R C t] (backlogAgg i₀ B t) :=
      (measurable_backlogAgg_calE i₀ J B R le_rfl).mono le_sup_left le_rfl
    have hR : Measurable[calE i₀ J B R t ⊔ presentCapFutureAggSigma J R C t] (reportedAgg J R t) :=
      (measurable_reportedAgg_calE i₀ J B R le_rfl).mono le_sup_left le_rfl
    have hCm : Measurable[calE i₀ J B R t ⊔ presentCapFutureAggSigma J R C t] (C t) :=
      ((presentCapFutureAggSigma_le_iff J R C t _).mp le_rfl).1.mono le_sup_right le_rfl
    exact ((hB.add hR).sub hCm).max measurable_const
  · rw [presentCapFutureAggSigma_def]
    exact le_sup_of_le_right le_sup_right

/-- Integrability of aggregate reportings propagates to every cell `R i j`. -/
theorem integrable_R_of_integrable_reportedAgg {μ : Measure Ω}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hInt : ∀ t ≥ i₀, Integrable (reportedAgg J R t) μ) (i : ℤ) (j : ℕ) :
    Integrable (R i j) μ := by
  by_cases hi : i₀ ≤ i
  · by_cases hj : j ≤ J
    · refine (hInt (i + (j : ℤ)) (by omega)).mono' (hAx.measurable_R i j).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (hAx.nonneg_R i j ω)]
      exact R_le_reportedAgg hAx hj ω
    · have hzero : R i j = 0 := funext fun ω ↦ hAx.reported_zero_gt_J i j (by omega) ω
      rw [hzero]; exact integrable_zero _ _ _
  · have hzero : R i j = 0 := funext fun ω ↦ (hAx.zero_before_i₀ i (by omega) j ω).1
    rw [hzero]; exact integrable_zero _ _ _

/-- Integrability of aggregate reportings propagates to every cell `B i j`. -/
theorem integrable_B_of_integrable_reportedAgg {μ : Measure Ω}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hInt : ∀ t ≥ i₀, Integrable (reportedAgg J R t) μ) (i : ℤ) (j : ℕ) :
    Integrable (B i j) μ := by
  have hsum : Integrable (fun ω ↦ ∑ l ∈ Finset.range (J + 1), R i l ω) μ :=
    integrable_finsetSum _ fun l _ ↦ integrable_R_of_integrable_reportedAgg hAx hInt i l
  refine hsum.mono' (hAx.measurable_B i j).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (hAx.nonneg_B i j ω)]
  exact B_le_sum_reported hAx i j ω

/-- Integrability of aggregate reportings propagates to every cell `P i j`. -/
theorem integrable_P_of_integrable_reportedAgg {μ : Measure Ω}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hInt : ∀ t ≥ i₀, Integrable (reportedAgg J R t) μ) (i : ℤ) (j : ℕ) :
    Integrable (P i j) μ := by
  have hsum : Integrable (fun ω ↦ ∑ l ∈ Finset.range (J + 1), R i l ω) μ :=
    integrable_finsetSum _ fun l _ ↦ integrable_R_of_integrable_reportedAgg hAx hInt i l
  refine hsum.mono' (hAx.measurable_P i j).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (hAx.nonneg_P i j ω)]
  exact P_le_sum_reported hAx i j ω

/-- Integrability of aggregate reportings propagates to `backlogAgg`. -/
theorem integrable_backlogAgg_of_integrable_reportedAgg {μ : Measure Ω}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hInt : ∀ t ≥ i₀, Integrable (reportedAgg J R t) μ) (t : ℤ) :
    Integrable (backlogAgg i₀ B t) μ := by
  change Integrable (fun ω ↦ backlogAgg i₀ B t ω) μ
  simp_rw [backlogAgg_apply]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_B_of_integrable_reportedAgg hAx hInt i (t - i).toNat

/-- Integrability of aggregate reportings propagates to `processedAgg`. -/
theorem integrable_processedAgg_of_integrable_reportedAgg {μ : Measure Ω}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hInt : ∀ t ≥ i₀, Integrable (reportedAgg J R t) μ) (t : ℤ) :
    Integrable (processedAgg i₀ P t) μ := by
  change Integrable (fun ω ↦ processedAgg i₀ P t ω) μ
  simp_rw [processedAgg_apply]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_P_of_integrable_reportedAgg hAx hInt i (t - i).toNat

/-- Integrability of aggregate reportings propagates to `unprocessedReported` ($F_t$) for
`t ≥ i₀`. -/
theorem integrable_unprocessedReported_of_integrable_reportedAgg {μ : Measure Ω}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hInt : ∀ s ≥ i₀, Integrable (reportedAgg J R s) μ) {t : ℤ} (ht : i₀ ≤ t) :
    Integrable (unprocessedReported i₀ J B R C t) μ := by
  refine (hInt t ht).mono' (measurable_unprocessedReported hAx ht).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (unprocessedReported_nonneg hAx t ω)]
  exact unprocessedReported_le_reportedAgg hAx t ω

/-- On any finite measure space, `backlogRetention` ($G_t$) is integrable for `t ≥ i₀`. -/
theorem integrable_backlogRetention {μ : Measure Ω} [IsFiniteMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t) :
    Integrable (backlogRetention i₀ B C t) μ := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_backlogRetention hAx ht).aestronglyMeasurable
    ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (backlogRetention_nonneg hAx ht ω)]
  exact backlogRetention_le_one hAx ht ω

/-- Integrability of `reportedAgg` at the warm-up reference period `i₀ + J`. -/
theorem IsStationaryClaimsRunoff.integrable_reported {μ : Measure Ω} {μ_dev : ℕ → ℝ}
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev) :
    Integrable (reportedAgg J R (i₀ + (J : ℤ))) μ :=
  hStat.integrable_reported_all (i₀ + (J : ℤ)) (by omega)

/-- Strict positivity of `totalExpectedReported J μ_dev` under `IsStationaryClaimsRunoff`. -/
theorem IsStationaryClaimsRunoff.totalExpectedReported_pos {μ : Measure Ω} {μ_dev : ℕ → ℝ}
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev) :
    0 < totalExpectedReported J μ_dev := by
  rw [← hStat.reported_mean_eq_sum_mu]
  exact hStat.reported_mean_pos

/-- Identical distribution of `reportedAgg J R t` with `reportedAgg J R (i₀ + J)` for
`t ≥ i₀ + J`. -/
theorem IsStationaryClaimsRunoff.identDistrib_reportedAgg {μ : Measure Ω} {μ_dev : ℕ → ℝ}
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev) {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t) :
    IdentDistrib (reportedAgg J R t) (reportedAgg J R (i₀ + (J : ℤ))) μ μ := by
  have hshift : t = i₀ + (J : ℤ) + ((t - (i₀ + (J : ℤ))).toNat : ℤ) := by omega
  rw [hshift]
  exact hStat.reported_ident (t - (i₀ + (J : ℤ))).toNat

/-- Identical distribution of `C t` with `C (i₀ + J)` for `t ≥ i₀ + J`. -/
theorem IsStationaryClaimsRunoff.identDistrib_capacity {μ : Measure Ω} {μ_dev : ℕ → ℝ}
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev) {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t) :
    IdentDistrib (C t) (C (i₀ + (J : ℤ))) μ μ := by
  have hshift : t = i₀ + (J : ℤ) + ((t - (i₀ + (J : ℤ))).toNat : ℤ) := by omega
  rw [hshift]
  exact hStat.capacity_ident (t - (i₀ + (J : ℤ))).toNat

/-- Integrability of `C t` for `t ≥ i₀ + J` under `IsStationaryClaimsRunoff`. -/
theorem IsStationaryClaimsRunoff.integrable_capacity_of_ge {μ : Measure Ω} {μ_dev : ℕ → ℝ}
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev) {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t) :
    Integrable (C t) μ :=
  (hStat.identDistrib_capacity ht).integrable_iff.mpr hStat.integrable_capacity

/-- Constant expectation `∫ reportedAgg J R t ∂μ = totalExpectedReported J μ_dev` for
`t ≥ i₀ + J`. -/
theorem IsStationaryClaimsRunoff.integral_reportedAgg_eq {μ : Measure Ω} {μ_dev : ℕ → ℝ}
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev) {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t) :
    (∫ ω, reportedAgg J R t ω ∂μ) = totalExpectedReported J μ_dev := by
  rw [(hStat.identDistrib_reportedAgg ht).integral_eq, hStat.reported_mean_eq_sum_mu]

/-- Under `IsClaimsRunoff` and `IsStationaryClaimsRunoff`, every cell `R i j` is integrable. -/
theorem IsStationaryClaimsRunoff.integrable_R {μ : Measure Ω} {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev) (i : ℤ) (j : ℕ) :
    Integrable (R i j) μ :=
  integrable_R_of_integrable_reportedAgg hAx hStat.integrable_reported_all i j

/-- Under `IsClaimsRunoff` and `IsStationaryClaimsRunoff`, every cell `B i j` is integrable. -/
theorem IsStationaryClaimsRunoff.integrable_B {μ : Measure Ω} {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev) (i : ℤ) (j : ℕ) :
    Integrable (B i j) μ :=
  integrable_B_of_integrable_reportedAgg hAx hStat.integrable_reported_all i j

/-- Under `IsClaimsRunoff` and `IsStationaryClaimsRunoff`, every cell `P i j` is integrable. -/
theorem IsStationaryClaimsRunoff.integrable_P {μ : Measure Ω} {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev) (i : ℤ) (j : ℕ) :
    Integrable (P i j) μ :=
  integrable_P_of_integrable_reportedAgg hAx hStat.integrable_reported_all i j

/-- Under `IsClaimsRunoff` and `IsStationaryClaimsRunoff` on a finite measure space,
`∫ ω, R i j ω ∂μ = μ_dev j` whenever `i ≥ i₀` and `i + j ≥ i₀ + J`. -/
theorem IsStationaryClaimsRunoff.integral_R_eq {μ : Measure Ω} [IsFiniteMeasure μ] {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i : ℤ} {j : ℕ} (hi : i₀ ≤ i) (ht : i₀ + (J : ℤ) ≤ i + (j : ℤ)) :
    (∫ ω, R i j ω ∂μ) = μ_dev j := by
  by_cases hj : j ≤ J
  · have hm : calF i₀ J B R P (i + (j : ℤ)) ≤ mΩ := calF_le hAx (i + (j : ℤ))
    rw [← integral_condExp hm, integral_congr_ae (hStat.condExp_reported_calF i hi j hj ht),
      integral_const_mul, hStat.integral_reportedAgg_eq ht,
      div_mul_cancel₀ _ (ne_of_gt hStat.totalExpectedReported_pos)]
  · have hzero : R i j = 0 := funext fun ω ↦ hAx.reported_zero_gt_J i j (by omega) ω
    rw [hzero]
    simp [hStat.mu_dev_zero_gt_J j (by omega)]

/-- One-step conditional expectation of `B i ((t - i).toNat + 1)` given `calF_t ⊔ calG_t` under
backlog-first sharing, expressed in terms of `backlogRetention` and `reportedUnprocProb`. -/
theorem condExp_backlog_succ_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    {i t : ℤ} (hi : i₀ ≤ i) (ht : i ≤ t)
    (hIntB : Integrable (B i (t - i).toNat) μ)
    (hIntR : Integrable (R i (t - i).toNat) μ)
    (hIntP : Integrable (P i (t - i).toNat) μ) :
    μ[B i ((t - i).toNat + 1) | calF i₀ J B R P t ⊔ calG B R t] =ᵐ[μ] fun ω ↦
      B i (t - i).toNat ω * backlogRetention i₀ B C t ω +
        R i (t - i).toNat ω * reportedUnprocProb i₀ J B R C t ω := by
  let j := (t - i).toNat
  have hm : calF i₀ J B R P t ⊔ calG B R t ≤ mΩ := sup_le (calF_le hAx t) (calG_le hAx t)
  have hij : i + (j : ℤ) ≤ t := by omega
  have hBm : StronglyMeasurable[calF i₀ J B R P t ⊔ calG B R t] (B i j) :=
    ((measurable_B_calG B R hij).mono
      (le_sup_right : calG B R t ≤ calF i₀ J B R P t ⊔ calG B R t) le_rfl).stronglyMeasurable
  have hRm : StronglyMeasurable[calF i₀ J B R P t ⊔ calG B R t] (R i j) :=
    ((measurable_R_calG B R hij).mono
      (le_sup_right : calG B R t ≤ calF i₀ J B R P t ⊔ calG B R t) le_rfl).stronglyMeasurable
  have hdyn : B i (j + 1) = (B i j + R i j) - P i j := funext (hAx.backlog_dynamics i hi j)
  rw [hdyn]
  have hsub := condExp_sub (hIntB.add hIntR) hIntP (calF i₀ J B R P t ⊔ calG B R t)
  have hadd := condExp_add hIntB hIntR (calF i₀ J B R P t ⊔ calG B R t)
  have hBce : μ[B i j | calF i₀ J B R P t ⊔ calG B R t] = B i j :=
    condExp_of_stronglyMeasurable hm hBm hIntB
  have hRce : μ[R i j | calF i₀ J B R P t ⊔ calG B R t] = R i j :=
    condExp_of_stronglyMeasurable hm hRm hIntR
  filter_upwards [hsub, hadd, hProc.condExp_processed_eq i hi t ht] with ω h₁ h₂ h₃
  simp only [Pi.sub_apply, Pi.add_apply] at h₁ h₂
  rw [h₁, h₂, hBce, hRce, h₃, backlogRetention_eq_sub, reportedUnprocProb_eq_sub hAx]
  ring

/-- One-step conditional expectation of `B i ((t - i).toNat + 1)` given `calF_t ⊔ calG_t`
expressed in terms of `backlogRetention` ($G_t$) and `unprocessedReported` ($F_t$). -/
theorem condExp_backlog_succ_eq_unprocessed {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    {i t : ℤ} (hi : i₀ ≤ i) (ht : i ≤ t)
    (hIntB : Integrable (B i (t - i).toNat) μ)
    (hIntR : Integrable (R i (t - i).toNat) μ)
    (hIntP : Integrable (P i (t - i).toNat) μ) :
    μ[B i ((t - i).toNat + 1) | calF i₀ J B R P t ⊔ calG B R t] =ᵐ[μ] fun ω ↦
      B i (t - i).toNat ω * backlogRetention i₀ B C t ω +
        (R i (t - i).toNat ω / reportedAgg J R t ω) * unprocessedReported i₀ J B R C t ω := by
  filter_upwards [condExp_backlog_succ_eq hAx hProc hi ht hIntB hIntR hIntP] with ω hω
  rw [hω, div_reportedAgg_mul_unprocessedReported hAx ht ω]

/-- Aggregate conditional backlog consistency: summing cell-level conditional expectations over
`i ∈ [i₀, t]` recovers `backlogAgg i₀ B (t + 1)`. -/
theorem sum_condExp_backlog_succ_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) {t : ℤ} (ht : i₀ ≤ t)
    (hIntB : ∀ i ∈ Finset.Icc i₀ t, Integrable (B i ((t - i).toNat + 1)) μ) :
    (∑ i ∈ Finset.Icc i₀ t,
      μ[B i ((t - i).toNat + 1) | calF i₀ J B R P t ⊔ calG B R t]) =ᵐ[μ]
      backlogAgg i₀ B (t + 1) := by
  have hm : calF i₀ J B R P t ⊔ calG B R t ≤ mΩ := sup_le (calF_le hAx t) (calG_le hAx t)
  have hsum : backlogAgg i₀ B (t + 1) = ∑ i ∈ Finset.Icc i₀ t, B i ((t - i).toNat + 1) := by
    ext ω; rw [backlogAgg_add_one_eq_sum_Icc hAx ht ω, Finset.sum_apply]
  have hIntAgg : Integrable (backlogAgg i₀ B (t + 1)) μ := by
    rw [hsum]; exact integrable_finsetSum' _ hIntB
  have hmeas : StronglyMeasurable[calF i₀ J B R P t ⊔ calG B R t] (backlogAgg i₀ B (t + 1)) :=
    ((measurable_backlogAgg_add_one_calF hAx t).mono
      (le_sup_left : calF i₀ J B R P t ≤ calF i₀ J B R P t ⊔ calG B R t)
      le_rfl).stronglyMeasurable
  have hce :
      μ[backlogAgg i₀ B (t + 1) | calF i₀ J B R P t ⊔ calG B R t] = backlogAgg i₀ B (t + 1) :=
    condExp_of_stronglyMeasurable hm hmeas hIntAgg
  have hfinsum := condExp_finsetSum hIntB (calF i₀ J B R P t ⊔ calG B R t)
  rw [← hsum, hce] at hfinsum
  exact hfinsum.symm

end RunoffFiltration

end Papers.arxiv_2409_09091
