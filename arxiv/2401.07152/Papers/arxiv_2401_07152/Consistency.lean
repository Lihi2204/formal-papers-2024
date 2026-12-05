module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lihua Lei, Timothy Sudijono,
"Inference for Synthetic Controls via Refined Placebo Tests",
arXiv:2401.07152 (v1), https://arxiv.org/abs/2401.07152.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2401_07152.PlaceboSetup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# Uniform Consistency of the LTO Placebo Test and Inconsistency of the Approximate Placebo Test

This module formalizes Section 6.3 (`thm:consistency`) and Appendix B.6 (`sec:proofs_discussion`)
of Lihua Lei and Timothy Sudijono, *Inference for Synthetic Controls via Refined Placebo Tests*
(`arXiv:2401.07152v1`), establishing that in the fixed-$N$, fixed-$T$ small-sample regime
$\alpha < 1 / N$ as the post-treatment signal strength $\eta \to \infty$:

1. The naive Leave-Two-Out (LTO) placebo test based on the post-treatment RMSPE statistic is
   uniformly consistent over any tight family $\mathcal{G}$ of control potential-outcome panel
   distributions and the signal class
   $\Gamma = \{\tau \in \mathbb{R}^{N \times T} : \forall i, \sum_{t \ge T_0} \tau_{i,t}^2 \ge 1\}$.
2. The approximate (single-leave-out) placebo test is inconsistent: there exist infinitely many
   twin-paired control panel distributions $G$ (forming a tight family) and signal matrices
   $\tau \in \Gamma$, independent of $\eta$, for which the rejection probability of the approximate
   placebo test at any level $\alpha < 1 / N$ equals $0$ when $N$ is even and is at most $1 / N$
   when $N$ is odd for all $\eta$.

## Main declarations

* `SyntheticControl.effectSignalClass`: post-treatment signal matrix class
  $\Gamma = \{\tau : \forall i, \sum_{t \ge T_0} \tau_{i,t}^2 \ge 1\}$.
* `SyntheticControl.altObservedPanel`: observed outcome panel under the scaled post-treatment
  alternative $H_{1,\eta} : Y_{i,t}(1) = Y_{i,t}(0) + \eta \tau_{i,t}$.
* `SyntheticControl.IsValidDonorWeightRule`: leave-out synthetic control weight selector taking
  values in `donorSimplex (Finset.univ \ S)` whenever $[N] \setminus S$ is nonempty.
* `SyntheticControl.postRMSPELeaveOutTable`, `SyntheticControl.postRMSPEPlaceboScore`:
  leave-out post-RMSPE residual table $R_{S; k}$ and single-leave-out placebo summary statistic
  $R_i = R_{\{i\}; i}$ under $H_{1,\eta}$.
* `SyntheticControl.IsBoundedPanel`: uniform control outcome bound $\max_{i,t} |Y_{i,t}(0)| \le M$.
* `SyntheticControl.postRMSPELeaveOutTable_untreated_le`,
  `SyntheticControl.postRMSPELeaveOutTable_treated_ge`,
  `SyntheticControl.naiveLTOPValue_postRMSPE_eq_zero_of_gt`: deterministic upper and lower bounds
  on leave-three-out residuals and vanishing of $p_{\mathrm{naive\text{-}LTO}}$ when
  $\eta > 4 M \sqrt{T - T_0}$.
* `SyntheticControl.IsTightPanelFamily`, `SyntheticControl.ltoUncondPower`,
  `SyntheticControl.ltoUncondPower_ge_one_sub_of_gt`,
  `SyntheticControl.tendsto_iInf_ltoUncondPower_atTop`: tight families of panel distributions,
  unconditional power of the naive LTO test, and uniform consistency as $\eta \to \infty$.
* `SyntheticControl.approxPlaceboUncondPower`, `SyntheticControl.twinIndex`,
  `SyntheticControl.twinWeightRule`, `SyntheticControl.IsTwinPaired`: unconditional power of the
  approximate placebo test, twin-unit involution pairing $(2j, 2j+1)$, twin-matching donor weight
  rule, and twin-paired panels.
* `SyntheticControl.postRMSPEPlaceboScore_twinIndex_eq`,
  `SyntheticControl.one_div_le_approxPlaceboPValue_of_isTwinPaired`,
  `SyntheticControl.approxPlaceboUncondPower_eq_zero_of_even`,
  `SyntheticControl.approxPlaceboUncondPower_le_one_div`: tie between the treated unit and its
  twin in single-leave-out post-RMSPE, lower bound $p_{\mathrm{app\text{-}placebo}}(I) \ge 1 / N$,
  and power bounds $0$ (even $N$) and $\le 1 / N$ (odd $N$) for $\alpha < 1 / N$.
* `SyntheticControl.twinDiracFamily`,
  `SyntheticControl.infinite_twinDiracFamily`,
  `SyntheticControl.isTightPanelFamily_twinDiracFamily`: explicit infinite tight family of
  twin-paired point-mass distributions witnessing inconsistency of the approximate placebo test.
* `SyntheticControl.approxPlaceboUncondPower_dirac_zero_eq_one`: errata counterexample showing that
  for the singleton tight family $\mathcal{G} = \{\delta_0\}$ at the zero panel and a valid weight
  rule avoiding the treated unit, the approximate placebo test has power $1$ for every
  $\tau \in \Gamma$ and $\eta \neq 0$.

## Source correspondence

* Section 6.3, Theorem 6.1 (`thm:consistency`, lines 686–706):
  `SyntheticControl.effectSignalClass`, `SyntheticControl.altObservedPanel`,
  `SyntheticControl.IsTightPanelFamily`, `SyntheticControl.ltoUncondPower`,
  `SyntheticControl.tendsto_iInf_ltoUncondPower_atTop`,
  `SyntheticControl.approxPlaceboUncondPower`,
  `SyntheticControl.approxPlaceboUncondPower_eq_zero_of_even`,
  `SyntheticControl.approxPlaceboUncondPower_le_one_div`.
* Appendix B.6, Proof of Theorem 6.1 (`sec:proofs_discussion`, lines 1236–1276):
  `SyntheticControl.IsBoundedPanel`,
  `SyntheticControl.abs_scPredict_leaveThreeOut_le`,
  `SyntheticControl.postRMSPELeaveOutTable_untreated_le`,
  `SyntheticControl.postRMSPELeaveOutTable_treated_ge`,
  `SyntheticControl.naiveLTOPValue_postRMSPE_eq_zero_of_gt`,
  `SyntheticControl.ltoUncondPower_ge_one_sub_of_gt`,
  `SyntheticControl.twinIndex`, `SyntheticControl.twinWeightRule`,
  `SyntheticControl.IsTwinPaired`,
  `SyntheticControl.postRMSPEPlaceboScore_twinIndex_eq`,
  `SyntheticControl.one_div_le_approxPlaceboPValue_of_isTwinPaired`.
-/

@[expose] public section

namespace Papers.arxiv_2401_07152.SyntheticControl

/-! ### Scaled Post-Treatment Alternative, Signal Class, and Post-RMSPE Residuals -/

/-- The post-treatment signal matrix class
$\Gamma = \{\tau \in \mathbb{R}^{N \times T} : \forall i, \sum_{t \ge T_0} \tau_{i,t}^2 \ge 1\}$
consisting of deterministic treatment effect matrices whose post-treatment squared norm is at
least $1$ for every unit. -/
def effectSignalClass (N T T₀ : ℕ) : Set (Fin N → Fin T → ℝ) :=
  {τ | ∀ i : Fin N, 1 ≤ ∑ t : Fin T with T₀ ≤ t.val, (τ i t) ^ 2}

/-- Definitional unfolding of `effectSignalClass`. -/
theorem effectSignalClass_def (N T T₀ : ℕ) :
    effectSignalClass N T T₀ =
      {τ | ∀ i : Fin N, 1 ≤ ∑ t : Fin T with T₀ ≤ t.val, (τ i t) ^ 2} :=
  rfl

@[simp, grind =]
theorem mem_effectSignalClass_iff {N T T₀ : ℕ} {τ : Fin N → Fin T → ℝ} :
    τ ∈ effectSignalClass N T T₀ ↔
      ∀ i : Fin N, 1 ≤ ∑ t : Fin T with T₀ ≤ t.val, (τ i t) ^ 2 :=
  Iff.rfl

/-- When $T_0 < T$, the constant unit-effect matrix $\tau_{i,t} = 1$ belongs to
`effectSignalClass N T T₀`. -/
theorem const_one_mem_effectSignalClass {N T T₀ : ℕ} (hT : T₀ < T) :
    (fun (_ : Fin N) (_ : Fin T) ↦ (1 : ℝ)) ∈ effectSignalClass N T T₀ := by
  rw [mem_effectSignalClass_iff]
  intro i
  have hmem : (⟨T₀, hT⟩ : Fin T) ∈ Finset.univ.filter (fun t : Fin T ↦ T₀ ≤ t.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hle :
      ((1 : ℝ) ^ 2) ≤ ∑ t : Fin T with T₀ ≤ t.val, (1 : ℝ) ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hmem
  simpa using hle

/-- When $T_0 < T$, the signal class `effectSignalClass N T T₀` is nonempty. -/
theorem effectSignalClass_nonempty {N T T₀ : ℕ} (hT : T₀ < T) :
    (effectSignalClass N T T₀).Nonempty :=
  ⟨fun _ _ ↦ 1, const_one_mem_effectSignalClass hT⟩

/-- Observed outcome panel under the scaled post-treatment alternative
$H_{1,\eta} : Y_{i,t}(1) = Y_{i,t}(0) + \eta \tau_{i,t}$ when unit $I$ is assigned to treatment
starting at period $T_0$. -/
def altObservedPanel {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η : ℝ)
    (I : Fin N) (i : Fin N) (t : Fin T) : ℝ :=
  if i = I ∧ T₀ ≤ t.val then y0 i t + η * τ i t else y0 i t

/-- Definitional unfolding of `altObservedPanel`. -/
theorem altObservedPanel_def {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η : ℝ)
    (I i : Fin N) (t : Fin T) :
    altObservedPanel y0 τ T₀ η I i t =
      if i = I ∧ T₀ ≤ t.val then y0 i t + η * τ i t else y0 i t :=
  rfl

@[simp]
theorem altObservedPanel_of_ne {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η : ℝ)
    {I i : Fin N} (h : i ≠ I) (t : Fin T) :
    altObservedPanel y0 τ T₀ η I i t = y0 i t := by
  simp [altObservedPanel, h]

@[simp]
theorem altObservedPanel_of_lt {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ) {T₀ : ℕ} (η : ℝ)
    (I i : Fin N) {t : Fin T} (h : t.val < T₀) :
    altObservedPanel y0 τ T₀ η I i t = y0 i t := by
  simp [altObservedPanel, not_le_of_gt h]

@[simp]
theorem altObservedPanel_treated_of_le {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ) {T₀ : ℕ} (η : ℝ)
    (I : Fin N) {t : Fin T} (h : T₀ ≤ t.val) :
    altObservedPanel y0 τ T₀ η I I t = y0 I t + η * τ I t := by
  simp [altObservedPanel, h]

@[simp]
theorem altObservedPanel_zero {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (I : Fin N) :
    altObservedPanel y0 τ T₀ 0 I = y0 := by
  ext i t
  simp [altObservedPanel]

/-- `altObservedPanel` coincides with `shiftedPanel` for the scaled treatment trajectory
$t \mapsto \eta \tau_{I,t}$. -/
theorem altObservedPanel_eq_shiftedPanel {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η : ℝ)
    (I : Fin N) :
    altObservedPanel y0 τ T₀ η I = shiftedPanel y0 T₀ I (fun t ↦ η * τ I t) := by
  ext i t
  rw [altObservedPanel_def, shiftedPanel_def]
  split_ifs with h
  · rw [h.1]
  · rfl

/-- A leave-out synthetic control weight rule `w` is valid if for every excluded unit set $S$
whose complement $[N] \setminus S$ is nonempty and every target unit $k$, the weight vector
`w S k` lies in `donorSimplex (Finset.univ \ S)`. -/
def IsValidDonorWeightRule {N : ℕ} (w : Finset (Fin N) → Fin N → Fin N → ℝ) : Prop :=
  ∀ (S : Finset (Fin N)) (k : Fin N),
    (Finset.univ \ S).Nonempty → w S k ∈ donorSimplex (Finset.univ \ S)

/-- Definitional characterization of `IsValidDonorWeightRule`. -/
theorem isValidDonorWeightRule_def {N : ℕ} (w : Finset (Fin N) → Fin N → Fin N → ℝ) :
    IsValidDonorWeightRule w ↔
      ∀ (S : Finset (Fin N)) (k : Fin N),
        (Finset.univ \ S).Nonempty → w S k ∈ donorSimplex (Finset.univ \ S) :=
  Iff.rfl

@[simp, grind =]
theorem isValidDonorWeightRule_iff {N : ℕ} (w : Finset (Fin N) → Fin N → Fin N → ℝ) :
    IsValidDonorWeightRule w ↔
      ∀ (S : Finset (Fin N)) (k : Fin N),
        (Finset.univ \ S).Nonempty → w S k ∈ donorSimplex (Finset.univ \ S) :=
  Iff.rfl

/-- Leave-out synthetic control residual table $R_{S; k}$ evaluated with the post-treatment RMSPE
statistic under the scaled alternative $H_{1,\eta}$ when unit $I$ is treated from period $T_0$. -/
noncomputable def postRMSPELeaveOutTable {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ)
    (w : Finset (Fin N) → Fin N → Fin N → ℝ) (T₀ : ℕ) (η : ℝ) (I : Fin N)
    (S : Finset (Fin N)) (k : Fin N) : ℝ :=
  postRMSPE T₀ (altObservedPanel y0 τ T₀ η I k)
    (scPredict (altObservedPanel y0 τ T₀ η I) (w S k))

/-- Definitional unfolding of `postRMSPELeaveOutTable`. -/
theorem postRMSPELeaveOutTable_def {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ)
    (w : Finset (Fin N) → Fin N → Fin N → ℝ) (T₀ : ℕ) (η : ℝ) (I : Fin N)
    (S : Finset (Fin N)) (k : Fin N) :
    postRMSPELeaveOutTable y0 τ w T₀ η I S k =
      postRMSPE T₀ (altObservedPanel y0 τ T₀ η I k)
        (scPredict (altObservedPanel y0 τ T₀ η I) (w S k)) :=
  rfl

/-- Every entry of `postRMSPELeaveOutTable` is non-negative. -/
theorem postRMSPELeaveOutTable_nonneg {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ)
    (w : Finset (Fin N) → Fin N → Fin N → ℝ) (T₀ : ℕ) (η : ℝ) (I : Fin N)
    (S : Finset (Fin N)) (k : Fin N) :
    0 ≤ postRMSPELeaveOutTable y0 τ w T₀ η I S k :=
  postRMSPE_nonneg T₀ _ _

/-- `postRMSPELeaveOutTable` coincides with `leaveOutResidual (postRMSPE T₀)` on the alternative
observed panel. -/
theorem postRMSPELeaveOutTable_eq_leaveOutResidual {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ)
    (w : Finset (Fin N) → Fin N → Fin N → ℝ) (T₀ : ℕ) (η : ℝ) (I : Fin N)
    (S : Finset (Fin N)) (k : Fin N) :
    postRMSPELeaveOutTable y0 τ w T₀ η I S k =
      leaveOutResidual (postRMSPE T₀) (altObservedPanel y0 τ T₀ η I) w S k := by
  rw [leaveOutResidual_def, postRMSPELeaveOutTable_def, abs_of_nonneg (postRMSPE_nonneg T₀ _ _)]

/-- Single-leave-out post-RMSPE summary statistic $R_i = R_{\{i\}; i}$ for unit $i$ in the
approximate placebo test under $H_{1,\eta}$ when unit $I$ is treated from period $T_0$. -/
noncomputable def postRMSPEPlaceboScore {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ)
    (w : Finset (Fin N) → Fin N → Fin N → ℝ) (T₀ : ℕ) (η : ℝ) (I : Fin N)
    (i : Fin N) : ℝ :=
  postRMSPELeaveOutTable y0 τ w T₀ η I {i} i

/-- Definitional unfolding of `postRMSPEPlaceboScore`. -/
theorem postRMSPEPlaceboScore_def {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ)
    (w : Finset (Fin N) → Fin N → Fin N → ℝ) (T₀ : ℕ) (η : ℝ) (I i : Fin N) :
    postRMSPEPlaceboScore y0 τ w T₀ η I i =
      postRMSPELeaveOutTable y0 τ w T₀ η I {i} i :=
  rfl

/-- Every single-leave-out post-RMSPE summary statistic is non-negative. -/
theorem postRMSPEPlaceboScore_nonneg {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ)
    (w : Finset (Fin N) → Fin N → Fin N → ℝ) (T₀ : ℕ) (η : ℝ) (I i : Fin N) :
    0 ≤ postRMSPEPlaceboScore y0 τ w T₀ η I i :=
  postRMSPELeaveOutTable_nonneg y0 τ w T₀ η I {i} i

/-! ### Pointwise Deterministic Leave-Three-Out Residual Bounds -/

/-- A control potential-outcomes panel `y0` is bounded by $M$ in supremum norm if
$|Y_{i,t}(0)| \le M$ for all units $i$ and time periods $t$. -/
def IsBoundedPanel {N T : ℕ} (y0 : Fin N → Fin T → ℝ) (M : ℝ) : Prop :=
  ∀ (i : Fin N) (t : Fin T), |y0 i t| ≤ M

/-- Definitional characterization of `IsBoundedPanel`. -/
theorem isBoundedPanel_def {N T : ℕ} (y0 : Fin N → Fin T → ℝ) (M : ℝ) :
    IsBoundedPanel y0 M ↔ ∀ (i : Fin N) (t : Fin T), |y0 i t| ≤ M :=
  Iff.rfl

@[simp, grind =]
theorem isBoundedPanel_iff {N T : ℕ} (y0 : Fin N → Fin T → ℝ) (M : ℝ) :
    IsBoundedPanel y0 M ↔ ∀ (i : Fin N) (t : Fin T), |y0 i t| ≤ M :=
  Iff.rfl

/-- Monotonicity of `IsBoundedPanel` in the bound $M$. -/
theorem IsBoundedPanel.mono {N T : ℕ} {y0 : Fin N → Fin T → ℝ} {M₁ M₂ : ℝ}
    (h : IsBoundedPanel y0 M₁) (hle : M₁ ≤ M₂) :
    IsBoundedPanel y0 M₂ :=
  fun i t ↦ (h i t).trans hle

/-- If $0 < N$, $0 < T$, and `IsBoundedPanel y0 M`, then $0 \le M$. -/
theorem nonneg_of_isBoundedPanel {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    {y0 : Fin N → Fin T → ℝ} {M : ℝ} (hM : IsBoundedPanel y0 M) :
    0 ≤ M :=
  (abs_nonneg (y0 ⟨0, hN⟩ ⟨0, hT⟩)).trans (hM ⟨0, hN⟩ ⟨0, hT⟩)

private lemma card_post_periods (T T₀ : ℕ) :
    (Finset.univ.filter fun t : Fin T ↦ T₀ ≤ t.val).card = T - T₀ := by
  have hbij :
      (Finset.univ.filter fun t : Fin T ↦ T₀ ≤ t.val).card = (Finset.Ico T₀ T).card := by
    refine Finset.card_bij (fun (t : Fin T) _ ↦ t.val) ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2, t.isLt⟩
    · intro t₁ _ t₂ _ hEq
      exact Fin.ext hEq
    · intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
      exact ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma univ_sdiff_triple_nonempty {N : ℕ} (hN : 4 ≤ N) (a b c : Fin N) :
    (Finset.univ \ ({a, b, c} : Finset (Fin N))).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hsub : (Finset.univ : Finset (Fin N)) ⊆ {a, b, c} :=
    Finset.sdiff_eq_empty_iff_subset.mp hempty
  have hcard : N ≤ ({a, b, c} : Finset (Fin N)).card := by
    simpa using Finset.card_le_card hsub
  have h3 : ({a, b, c} : Finset (Fin N)).card ≤ 3 := by
    calc
      ({a, b, c} : Finset (Fin N)).card ≤ ({b, c} : Finset (Fin N)).card + 1 :=
        Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin N)).card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp
  omega

/-- When the excluded donor set $S$ contains the treated unit $I$ and $[N] \setminus S$ is
nonempty, the synthetic control prediction under $H_{1,\eta}$ uses only untreated units and
therefore coincides with the control-outcome synthetic control prediction. -/
theorem scPredict_altObservedPanel_eq_of_mem {N T : ℕ} (y0 τ : Fin N → Fin T → ℝ)
    {w : Finset (Fin N) → Fin N → Fin N → ℝ} (hw : IsValidDonorWeightRule w)
    (T₀ : ℕ) (η : ℝ) {I : Fin N} {S : Finset (Fin N)} (hIS : I ∈ S)
    (hS : (Finset.univ \ S).Nonempty) (k : Fin N) (t : Fin T) :
    scPredict (altObservedPanel y0 τ T₀ η I) (w S k) t = scPredict y0 (w S k) t := by
  have hwS : w S k ∈ donorSimplex (Finset.univ \ S) := hw S k hS
  rw [scPredict_eq_sum_donorSimplex hwS t, scPredict_eq_sum_donorSimplex hwS t]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjI : j ≠ I := fun hEq ↦ (Finset.mem_sdiff.mp hj).2 (hEq ▸ hIS)
  rw [altObservedPanel_of_ne y0 τ T₀ η hjI t]

/-- Uniform $L^\infty$ bound on leave-three-out synthetic control predictions: if $N \ge 4$,
`w` is a valid donor weight rule, and $|Y_{i,t}(0)| \le M$ for all $i, t$, then
$|\hat{Y}_{k,t}^{-(i,j,I)}| \le M$ for all $i, j, I, k \in [N]$ and $t \in [T]$. -/
theorem abs_scPredict_leaveThreeOut_le {N T : ℕ} (hN : 4 ≤ N)
    {y0 τ : Fin N → Fin T → ℝ} {w : Finset (Fin N) → Fin N → Fin N → ℝ}
    (hw : IsValidDonorWeightRule w) {M : ℝ} (hM : IsBoundedPanel y0 M)
    (T₀ : ℕ) (η : ℝ) (I i j k : Fin N) (t : Fin T) :
    |scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} k) t| ≤ M := by
  have hne : (Finset.univ \ ({i, j, I} : Finset (Fin N))).Nonempty :=
    univ_sdiff_triple_nonempty hN i j I
  have hIS : I ∈ ({i, j, I} : Finset (Fin N)) := by simp
  rw [scPredict_altObservedPanel_eq_of_mem y0 τ hw T₀ η hIS hne k t]
  exact abs_scPredict_le_of_mem_donorSimplex (hw {i, j, I} k hne) (fun j _ ↦ hM j t)

/-- Deterministic upper bound on untreated leave-three-out post-RMSPE residuals: on the event
$\max_{i,t} |Y_{i,t}(0)| \le M$, for any $i, j \neq I$ and $k \in \{i, j\}$,
$R_{\{i,j,I\}; k} \le 4 M^2$. -/
theorem postRMSPELeaveOutTable_untreated_le {N T : ℕ} (hN : 4 ≤ N) {T₀ : ℕ} (hT : T₀ < T)
    {y0 τ : Fin N → Fin T → ℝ} {w : Finset (Fin N) → Fin N → Fin N → ℝ}
    (hw : IsValidDonorWeightRule w) {M : ℝ} (hM : IsBoundedPanel y0 M)
    (η : ℝ) {I i j k : Fin N} (hi : i ≠ I) (hj : j ≠ I) (hk : k = i ∨ k = j) :
    postRMSPELeaveOutTable y0 τ w T₀ η I {i, j, I} k ≤ 4 * M ^ 2 := by
  have hkI : k ≠ I := by
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  rw [postRMSPELeaveOutTable_def, postRMSPE_def]
  have hpos : (0 : ℝ) < ((T - T₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hT
  rw [div_le_iff₀ hpos]
  have hterm :
      ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ T₀ ≤ t.val),
        (altObservedPanel y0 τ T₀ η I k t -
          scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} k) t) ^ 2 ≤ 4 * M ^ 2 := by
    intro t _
    rw [altObservedPanel_of_ne y0 τ T₀ η hkI t]
    have h1 : |y0 k t| ≤ M := hM k t
    have h2 : |scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} k) t| ≤ M :=
      abs_scPredict_leaveThreeOut_le hN hw hM T₀ η I i j k t
    have habs :
        |y0 k t - scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} k) t| ≤ 2 * M := by
      calc
        |y0 k t - scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} k) t| ≤
            |y0 k t| + |scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} k) t| :=
          abs_sub _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := by ring
    have hsq :
        (y0 k t - scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} k) t) ^ 2 ≤
          (2 * M) ^ 2 := by
      rw [← sq_abs (y0 k t - scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} k) t)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  calc
    (∑ t : Fin T with T₀ ≤ t.val,
        (altObservedPanel y0 τ T₀ η I k t -
          scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} k) t) ^ 2) ≤
        ∑ _t : Fin T with T₀ ≤ _t.val, (4 * M ^ 2) :=
      Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter fun t : Fin T ↦ T₀ ≤ t.val).card : ℝ) * (4 * M ^ 2) := by
      simp
    _ = 4 * M ^ 2 * ((T - T₀ : ℕ) : ℝ) := by
      rw [card_post_periods T T₀]
      ring

/-- Deterministic lower bound on treated leave-three-out post-RMSPE residuals: on the event
$\max_{i,t} |Y_{i,t}(0)| \le M$, for any $\tau \in \Gamma$ and any control pair $(i, j)$,
$R_{\{i,j,I\}; I} \ge \frac{\eta^2}{2(T - T_0)} - 4 M^2$. -/
theorem postRMSPELeaveOutTable_treated_ge {N T : ℕ} (hN : 4 ≤ N) {T₀ : ℕ} (hT : T₀ < T)
    {y0 τ : Fin N → Fin T → ℝ} (hτ : τ ∈ effectSignalClass N T T₀)
    {w : Finset (Fin N) → Fin N → Fin N → ℝ} (hw : IsValidDonorWeightRule w)
    {M : ℝ} (hM : IsBoundedPanel y0 M)
    (η : ℝ) (I i j : Fin N) :
    η ^ 2 / (2 * ((T - T₀ : ℕ) : ℝ)) - 4 * M ^ 2 ≤
      postRMSPELeaveOutTable y0 τ w T₀ η I {i, j, I} I := by
  rw [postRMSPELeaveOutTable_def, postRMSPE_def]
  have hpos : (0 : ℝ) < ((T - T₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hT
  rw [le_div_iff₀ hpos]
  have hterm :
      ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ T₀ ≤ t.val),
        η ^ 2 * (τ I t) ^ 2 / 2 - 4 * M ^ 2 ≤
          (altObservedPanel y0 τ T₀ η I I t -
            scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} I) t) ^ 2 := by
    intro t ht
    have ht0 : T₀ ≤ t.val := (Finset.mem_filter.mp ht).2
    rw [altObservedPanel_treated_of_le y0 τ η I ht0]
    set a := y0 I t - scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} I) t
    set b := η * τ I t
    have hab : y0 I t + η * τ I t -
        scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} I) t = a + b := by
      ring
    rw [hab]
    have halg : b ^ 2 / 2 - a ^ 2 ≤ (a + b) ^ 2 := by
      have hnonneg : 0 ≤ 2 * (a + b / 2) ^ 2 := by positivity
      linarith
    have h1 : |y0 I t| ≤ M := hM I t
    have h2 : |scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} I) t| ≤ M :=
      abs_scPredict_leaveThreeOut_le hN hw hM T₀ η I i j I t
    have habs : |a| ≤ 2 * M := by
      calc
        |a| ≤ |y0 I t| + |scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} I) t| :=
          abs_sub _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := by ring
    have hasq : a ^ 2 ≤ 4 * M ^ 2 := by
      have hsq : |a| ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      linarith
    have hbsq : b ^ 2 = η ^ 2 * (τ I t) ^ 2 := by
      dsimp [b]
      ring
    linarith
  have hsum_ge :
      (∑ t : Fin T with T₀ ≤ t.val, (η ^ 2 * (τ I t) ^ 2 / 2 - 4 * M ^ 2)) ≤
        ∑ t : Fin T with T₀ ≤ t.val,
          (altObservedPanel y0 τ T₀ η I I t -
            scPredict (altObservedPanel y0 τ T₀ η I) (w {i, j, I} I) t) ^ 2 :=
    Finset.sum_le_sum hterm
  have hsum_eval :
      (∑ t : Fin T with T₀ ≤ t.val, (η ^ 2 * (τ I t) ^ 2 / 2 - 4 * M ^ 2)) =
        (η ^ 2 / 2) * (∑ t : Fin T with T₀ ≤ t.val, (τ I t) ^ 2) -
          4 * M ^ 2 * ((T - T₀ : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib]
    have hleft :
        (∑ t : Fin T with T₀ ≤ t.val, η ^ 2 * (τ I t) ^ 2 / 2) =
          (η ^ 2 / 2) * ∑ t : Fin T with T₀ ≤ t.val, (τ I t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    have hright :
        (∑ _t : Fin T with T₀ ≤ _t.val, (4 * M ^ 2)) =
          4 * M ^ 2 * ((T - T₀ : ℕ) : ℝ) := by
      simp [card_post_periods T T₀, mul_comm]
    rw [hleft, hright]
  have hτI : 1 ≤ ∑ t : Fin T with T₀ ≤ t.val, (τ I t) ^ 2 :=
    (mem_effectSignalClass_iff.mp hτ) I
  have hη_mul :
      η ^ 2 / 2 ≤ (η ^ 2 / 2) * ∑ t : Fin T with T₀ ≤ t.val, (τ I t) ^ 2 := by
    nlinarith [sq_nonneg η]
  have hdiv :
      (η ^ 2 / (2 * ((T - T₀ : ℕ) : ℝ)) - 4 * M ^ 2) * ((T - T₀ : ℕ) : ℝ) =
        η ^ 2 / 2 - 4 * M ^ 2 * ((T - T₀ : ℕ) : ℝ) := by
    have hne : ((T - T₀ : ℕ) : ℝ) ≠ 0 := hpos.ne'
    field_simp [hne]
  linarith

/-- On the event $\max_{i,t} |Y_{i,t}(0)| \le M$, if $\eta > 4 M \sqrt{T - T_0}$ and
$\tau \in \Gamma$, the treated unit $I$ strictly wins every 3-way Leave-Two-Out comparison
against $(i, j) \in \mathrm{ltoPairs}(I)$, so $p_{\mathrm{naive\text{-}LTO}}(I) = 0$. -/
theorem naiveLTOPValue_postRMSPE_eq_zero_of_gt {N T : ℕ} (hN : 4 ≤ N) {T₀ : ℕ} (hT : T₀ < T)
    {y0 τ : Fin N → Fin T → ℝ} (hτ : τ ∈ effectSignalClass N T T₀)
    {w : Finset (Fin N) → Fin N → Fin N → ℝ} (hw : IsValidDonorWeightRule w)
    {M : ℝ} (hM : IsBoundedPanel y0 M)
    {η : ℝ} (hη : 4 * M * Real.sqrt ((T - T₀ : ℕ) : ℝ) < η) (I : Fin N) :
    naiveLTOPValue (postRMSPELeaveOutTable y0 τ w T₀ η I) I = 0 := by
  classical
  have hM0 : 0 ≤ M := nonneg_of_isBoundedPanel (by omega) (by omega) hM
  rw [naiveLTOPValue_def, div_eq_zero_iff]
  left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have hpos : (0 : ℝ) < ((T - T₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hT
  have hlhs_nonneg : 0 ≤ 4 * M * Real.sqrt ((T - T₀ : ℕ) : ℝ) := by
    positivity
  have hsq :
      (4 * M * Real.sqrt ((T - T₀ : ℕ) : ℝ)) ^ 2 < η ^ 2 :=
    pow_lt_pow_left₀ hη hlhs_nonneg (by decide)
  have hsq_eval :
      (4 * M * Real.sqrt ((T - T₀ : ℕ) : ℝ)) ^ 2 = 16 * M ^ 2 * ((T - T₀ : ℕ) : ℝ) := by
    calc
      (4 * M * Real.sqrt ((T - T₀ : ℕ) : ℝ)) ^ 2 =
          16 * M ^ 2 * (Real.sqrt ((T - T₀ : ℕ) : ℝ)) ^ 2 := by ring
      _ = 16 * M ^ 2 * ((T - T₀ : ℕ) : ℝ) := by
        rw [Real.sq_sqrt hpos.le]
  have hstrict : 4 * M ^ 2 < η ^ 2 / (2 * ((T - T₀ : ℕ) : ℝ)) - 4 * M ^ 2 := by
    rw [lt_sub_iff_add_lt, ← two_mul, lt_div_iff₀ (by positivity)]
    linarith
  intro p hp
  rw [mem_ltoPairs_iff] at hp
  rcases hp with ⟨hi, hj, _⟩
  rw [not_not, ltoWins_iff, max_lt_iff]
  have hle_i :
      postRMSPELeaveOutTable y0 τ w T₀ η I {p.1, p.2, I} p.1 ≤ 4 * M ^ 2 :=
    postRMSPELeaveOutTable_untreated_le hN hT hw hM η hi hj (Or.inl rfl)
  have hle_j :
      postRMSPELeaveOutTable y0 τ w T₀ η I {p.1, p.2, I} p.2 ≤ 4 * M ^ 2 :=
    postRMSPELeaveOutTable_untreated_le hN hT hw hM η hi hj (Or.inr rfl)
  have hge_I :
      η ^ 2 / (2 * ((T - T₀ : ℕ) : ℝ)) - 4 * M ^ 2 ≤
        postRMSPELeaveOutTable y0 τ w T₀ η I {p.1, p.2, I} I :=
    postRMSPELeaveOutTable_treated_ge hN hT hτ hw hM η I p.1 p.2
  exact ⟨(hle_i.trans_lt hstrict).trans_le hge_I, (hle_j.trans_lt hstrict).trans_le hge_I⟩

/-! ### Uniform Consistency of the Naive Leave-Two-Out Placebo Test -/

/-- A family $\mathcal{G}$ of distributions on $\mathbb{R}^{N \times T}$ is tight if for every
$\varepsilon > 0$ there exists a bound $M \ge 0$ such that
$\mathbb{P}_G(\max_{i,t} |Y_{i,t}(0)| \le M) \ge 1 - \varepsilon$ for all $G \in \mathcal{G}$. -/
def IsTightPanelFamily {N T : ℕ}
    (𝒢 : Set (MeasureTheory.Measure (Fin N → Fin T → ℝ))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
    ∀ G ∈ 𝒢, 1 - ε ≤ G.real {y0 | IsBoundedPanel y0 M}

/-- Definitional characterization of `IsTightPanelFamily`. -/
theorem isTightPanelFamily_def {N T : ℕ}
    (𝒢 : Set (MeasureTheory.Measure (Fin N → Fin T → ℝ))) :
    IsTightPanelFamily 𝒢 ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
        ∀ G ∈ 𝒢, 1 - ε ≤ G.real {y0 | IsBoundedPanel y0 M} :=
  Iff.rfl

@[simp, grind =]
theorem isTightPanelFamily_iff {N T : ℕ}
    (𝒢 : Set (MeasureTheory.Measure (Fin N → Fin T → ℝ))) :
    IsTightPanelFamily 𝒢 ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
        ∀ G ∈ 𝒢, 1 - ε ≤ G.real {y0 | IsBoundedPanel y0 M} :=
  Iff.rfl

/-- Unconditional rejection probability
$\mathbb{P}_{G, \tau, H_{1,\eta}}(p_{\mathrm{naive\text{-}LTO}} \le \alpha)$ of the naive
Leave-Two-Out post-RMSPE placebo test under control panel distribution $G$, uniform treatment
assignment $I \sim \mathrm{Unif}([N])$, and scaled alternative $H_{1,\eta}$. -/
noncomputable def ltoUncondPower {N T : ℕ}
    (G : MeasureTheory.Measure (Fin N → Fin T → ℝ))
    (w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ)
    (τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η α : ℝ) : ℝ :=
  (∑ I : Fin N,
    G.real {y0 | naiveLTOPValue (postRMSPELeaveOutTable y0 τ (w y0) T₀ η I) I ≤ α}) / (N : ℝ)

/-- Definitional unfolding of `ltoUncondPower`. -/
theorem ltoUncondPower_def {N T : ℕ}
    (G : MeasureTheory.Measure (Fin N → Fin T → ℝ))
    (w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ)
    (τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η α : ℝ) :
    ltoUncondPower G w τ T₀ η α =
      (∑ I : Fin N,
        G.real {y0 | naiveLTOPValue (postRMSPELeaveOutTable y0 τ (w y0) T₀ η I) I ≤ α}) /
        (N : ℝ) :=
  rfl

/-- `ltoUncondPower` is non-negative. -/
theorem ltoUncondPower_nonneg {N T : ℕ}
    (G : MeasureTheory.Measure (Fin N → Fin T → ℝ))
    (w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ)
    (τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η α : ℝ) :
    0 ≤ ltoUncondPower G w τ T₀ η α :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg) (Nat.cast_nonneg N)

/-- For any probability measure $G$, `ltoUncondPower G w τ T₀ η α ≤ 1`. -/
theorem ltoUncondPower_le_one {N T : ℕ}
    (G : MeasureTheory.Measure (Fin N → Fin T → ℝ)) [MeasureTheory.IsProbabilityMeasure G]
    (w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ)
    (τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η α : ℝ) :
    ltoUncondPower G w τ T₀ η α ≤ 1 := by
  rw [ltoUncondPower_def]
  have hsum :
      (∑ I : Fin N,
        G.real {y0 | naiveLTOPValue (postRMSPELeaveOutTable y0 τ (w y0) T₀ η I) I ≤ α}) ≤
        (N : ℝ) := by
    calc
      (∑ I : Fin N,
          G.real {y0 | naiveLTOPValue (postRMSPELeaveOutTable y0 τ (w y0) T₀ η I) I ≤ α}) ≤
          ∑ _I : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ MeasureTheory.measureReal_le_one
      _ = (N : ℝ) := by simp
  exact div_le_one_of_le₀ hsum (Nat.cast_nonneg N)

/-- Lower bound on unconditional LTO power: if
$\mathbb{P}_G(\max_{i,t} |Y_{i,t}(0)| \le M) \ge 1 - \varepsilon$,
$\tau \in \Gamma$, $\alpha \ge 0$, and $\eta > 4 M \sqrt{T - T_0}$, then
$\mathbb{P}_{G, \tau, H_{1,\eta}}(p_{\mathrm{naive\text{-}LTO}} \le \alpha) \ge 1 - \varepsilon$. -/
theorem ltoUncondPower_ge_one_sub_of_gt {N T : ℕ} (hN : 4 ≤ N) {T₀ : ℕ} (hT : T₀ < T)
    {G : MeasureTheory.Measure (Fin N → Fin T → ℝ)} [MeasureTheory.IsProbabilityMeasure G]
    {w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ}
    (hw : ∀ y0, IsValidDonorWeightRule (w y0))
    {τ : Fin N → Fin T → ℝ} (hτ : τ ∈ effectSignalClass N T T₀)
    {M ε : ℝ} (hG : 1 - ε ≤ G.real {y0 | IsBoundedPanel y0 M})
    {η α : ℝ} (hα : 0 ≤ α) (hη : 4 * M * Real.sqrt ((T - T₀ : ℕ) : ℝ) < η) :
    1 - ε ≤ ltoUncondPower G w τ T₀ η α := by
  rw [ltoUncondPower_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [le_div_iff₀ hNpos]
  have hterm :
      ∀ I ∈ (Finset.univ : Finset (Fin N)),
        1 - ε ≤ G.real {y0 | naiveLTOPValue (postRMSPELeaveOutTable y0 τ (w y0) T₀ η I) I ≤ α} := by
    intro I _
    refine hG.trans (MeasureTheory.measureReal_mono fun y0 hy0 ↦ ?_)
    change naiveLTOPValue (postRMSPELeaveOutTable y0 τ (w y0) T₀ η I) I ≤ α
    rw [naiveLTOPValue_postRMSPE_eq_zero_of_gt hN hT hτ (hw y0) hy0 hη I]
    exact hα
  calc
    (1 - ε) * (N : ℝ) = ∑ _I : Fin N, (1 - ε) := by
      simp
      ring
    _ ≤ ∑ I : Fin N,
        G.real {y0 | naiveLTOPValue (postRMSPELeaveOutTable y0 τ (w y0) T₀ η I) I ≤ α} :=
      Finset.sum_le_sum hterm

/-- Uniform consistency of the naive Leave-Two-Out post-RMSPE placebo test: for any nonempty
tight collection $\mathcal{G}$ of probability distributions on $\mathbb{R}^{N \times T}$, any
pre-treatment valid donor weight rule $w$, and any level $\alpha \ge 0$,
$\lim_{\eta \to \infty} \inf_{G \in \mathcal{G}, \tau \in \Gamma}
\mathbb{P}_{G, \tau, H_{1,\eta}}(p_{\mathrm{naive\text{-}LTO}} \le \alpha) = 1$. -/
theorem tendsto_iInf_ltoUncondPower_atTop {N T : ℕ} (hN : 4 ≤ N) {T₀ : ℕ} (hT : T₀ < T)
    {𝒢 : Set (MeasureTheory.Measure (Fin N → Fin T → ℝ))}
    (h𝒢_nonempty : 𝒢.Nonempty)
    (h𝒢_prob : ∀ G ∈ 𝒢, MeasureTheory.IsProbabilityMeasure G)
    (h𝒢_tight : IsTightPanelFamily 𝒢)
    {w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ}
    (hw : ∀ y0, IsValidDonorWeightRule (w y0)) {α : ℝ} (hα : 0 ≤ α) :
    Filter.Tendsto
      (fun η : ℝ ↦
        ⨅ (G : 𝒢) (τ : effectSignalClass N T T₀), ltoUncondPower G.1 w τ.1 T₀ η α)
      Filter.atTop (nhds 1) := by
  have : Nonempty 𝒢 := h𝒢_nonempty.to_subtype
  have : Nonempty (effectSignalClass N T T₀) := (effectSignalClass_nonempty hT).to_subtype
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, -, hM⟩ := h𝒢_tight (ε / 2) (half_pos hε)
  refine ⟨4 * M * Real.sqrt ((T - T₀ : ℕ) : ℝ) + 1, fun η hη ↦ ?_⟩
  have hη_gt : 4 * M * Real.sqrt ((T - T₀ : ℕ) : ℝ) < η := by linarith
  have hlow :
      1 - ε / 2 ≤
        ⨅ (G : 𝒢) (τ : effectSignalClass N T T₀), ltoUncondPower G.1 w τ.1 T₀ η α := by
    refine le_ciInf fun G ↦ le_ciInf fun τ ↦ ?_
    have : MeasureTheory.IsProbabilityMeasure G.1 := h𝒢_prob G.1 G.2
    exact ltoUncondPower_ge_one_sub_of_gt hN hT hw τ.2 (hM G.1 G.2) hα hη_gt
  have hhigh :
      (⨅ (G : 𝒢) (τ : effectSignalClass N T T₀), ltoUncondPower G.1 w τ.1 T₀ η α) ≤ 1 := by
    obtain ⟨G₀⟩ := ‹Nonempty 𝒢›
    obtain ⟨τ₀⟩ := ‹Nonempty (effectSignalClass N T T₀)›
    have : MeasureTheory.IsProbabilityMeasure G₀.1 := h𝒢_prob G₀.1 G₀.2
    have hbdd_outer :
        BddBelow (Set.range fun G : 𝒢 ↦
          ⨅ τ : effectSignalClass N T T₀, ltoUncondPower G.1 w τ.1 T₀ η α) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨G, rfl⟩
      exact le_ciInf fun τ ↦ ltoUncondPower_nonneg G.1 w τ.1 T₀ η α
    have hbdd_inner :
        BddBelow (Set.range fun τ : effectSignalClass N T T₀ ↦
          ltoUncondPower G₀.1 w τ.1 T₀ η α) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨τ, rfl⟩
      exact ltoUncondPower_nonneg G₀.1 w τ.1 T₀ η α
    exact (ciInf_le hbdd_outer G₀).trans
      ((ciInf_le hbdd_inner τ₀).trans (ltoUncondPower_le_one G₀.1 w τ₀.1 T₀ η α))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Inconsistency of the Approximate Placebo Test and Errata Counterexample -/

/-- Unconditional rejection probability
$\mathbb{P}_{G, \tau, H_{1,\eta}}(p_{\mathrm{app\text{-}placebo}} \le \alpha)$ of the approximate
post-RMSPE placebo test under control panel distribution $G$, uniform treatment assignment
$I \sim \mathrm{Unif}([N])$, and scaled alternative $H_{1,\eta}$. -/
noncomputable def approxPlaceboUncondPower {N T : ℕ}
    (G : MeasureTheory.Measure (Fin N → Fin T → ℝ))
    (w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ)
    (τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η α : ℝ) : ℝ :=
  (∑ I : Fin N,
    G.real {y0 | approxPlaceboPValue (postRMSPEPlaceboScore y0 τ (w y0) T₀ η I) I ≤ α}) / (N : ℝ)

/-- Definitional unfolding of `approxPlaceboUncondPower`. -/
theorem approxPlaceboUncondPower_def {N T : ℕ}
    (G : MeasureTheory.Measure (Fin N → Fin T → ℝ))
    (w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ)
    (τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η α : ℝ) :
    approxPlaceboUncondPower G w τ T₀ η α =
      (∑ I : Fin N,
        G.real {y0 | approxPlaceboPValue (postRMSPEPlaceboScore y0 τ (w y0) T₀ η I) I ≤ α}) /
        (N : ℝ) :=
  rfl

/-- `approxPlaceboUncondPower` is non-negative. -/
theorem approxPlaceboUncondPower_nonneg {N T : ℕ}
    (G : MeasureTheory.Measure (Fin N → Fin T → ℝ))
    (w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ)
    (τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η α : ℝ) :
    0 ≤ approxPlaceboUncondPower G w τ T₀ η α :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg) (Nat.cast_nonneg N)

/-- For any probability measure $G$, `approxPlaceboUncondPower G w τ T₀ η α ≤ 1`. -/
theorem approxPlaceboUncondPower_le_one {N T : ℕ}
    (G : MeasureTheory.Measure (Fin N → Fin T → ℝ)) [MeasureTheory.IsProbabilityMeasure G]
    (w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ)
    (τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η α : ℝ) :
    approxPlaceboUncondPower G w τ T₀ η α ≤ 1 := by
  rw [approxPlaceboUncondPower_def]
  have hsum :
      (∑ I : Fin N,
        G.real {y0 | approxPlaceboPValue (postRMSPEPlaceboScore y0 τ (w y0) T₀ η I) I ≤ α}) ≤
        (N : ℝ) := by
    calc
      (∑ I : Fin N,
          G.real {y0 | approxPlaceboPValue (postRMSPEPlaceboScore y0 τ (w y0) T₀ η I) I ≤ α}) ≤
          ∑ _I : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ MeasureTheory.measureReal_le_one
      _ = (N : ℝ) := by simp
  exact div_le_one_of_le₀ hsum (Nat.cast_nonneg N)

/-- The twin-unit involution on `Fin N`, pairing even unit $2j$ with odd unit $2j + 1$ whenever
$2j + 1 < N$, and fixing the last unit $N - 1$ when $N$ is odd. -/
def twinIndex {N : ℕ} (i : Fin N) : Fin N :=
  if i.val % 2 = 0 then
    if h : i.val + 1 < N then ⟨i.val + 1, h⟩ else i
  else
    ⟨i.val - 1, by omega⟩

/-- Definitional unfolding of `twinIndex`. -/
theorem twinIndex_def {N : ℕ} (i : Fin N) :
    twinIndex i =
      if i.val % 2 = 0 then
        if h : i.val + 1 < N then ⟨i.val + 1, h⟩ else i
      else
        ⟨i.val - 1, by omega⟩ :=
  rfl

/-- Underlying natural-number index of `twinIndex i`. -/
theorem val_twinIndex {N : ℕ} (i : Fin N) :
    (twinIndex i).val =
      if i.val % 2 = 0 then
        if i.val + 1 < N then i.val + 1 else i.val
      else
        i.val - 1 := by
  dsimp [twinIndex]
  split_ifs <;> rfl

/-- `twinIndex` is an involution: `twinIndex (twinIndex i) = i` for all $i \in [N]$. -/
@[simp, grind =]
theorem twinIndex_twinIndex {N : ℕ} (i : Fin N) :
    twinIndex (twinIndex i) = i := by
  ext
  rw [val_twinIndex, val_twinIndex]
  split_ifs <;> omega

/-- Any unit fixed by `twinIndex` must have index $N - 1$. -/
theorem val_eq_sub_one_of_twinIndex_eq_self {N : ℕ} {i : Fin N} (h : twinIndex i = i) :
    i.val = N - 1 := by
  have hval : (twinIndex i).val = i.val := congrArg Fin.val h
  rw [val_twinIndex] at hval
  have hi := i.isLt
  split_ifs at hval <;> omega

/-- When $N$ is even, `twinIndex` has no fixed points: every unit has a distinct twin. -/
theorem twinIndex_ne_self_of_even {N : ℕ} (hN : Even N) (i : Fin N) :
    twinIndex i ≠ i := by
  rcases hN with ⟨k, rfl⟩
  intro hEq
  have hval : (twinIndex i).val = i.val := congrArg Fin.val hEq
  rw [val_twinIndex] at hval
  have hi := i.isLt
  split_ifs at hval <;> omega

/-- For any $N$, at most one unit in `Fin N` is fixed by `twinIndex`. -/
theorem card_filter_twinIndex_eq_self_le_one (N : ℕ) :
    (Finset.univ.filter fun i : Fin N ↦ twinIndex i = i).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i₁ hi₁ i₂ hi₂
  have h1 := val_eq_sub_one_of_twinIndex_eq_self (Finset.mem_filter.mp hi₁).2
  have h2 := val_eq_sub_one_of_twinIndex_eq_self (Finset.mem_filter.mp hi₂).2
  exact Fin.ext (h1.trans h2.symm)

/-- A unit and its twin always belong to the same pair block $\lfloor i / 2 \rfloor$. -/
theorem val_twinIndex_div_two {N : ℕ} (i : Fin N) :
    (twinIndex i).val / 2 = i.val / 2 := by
  rw [val_twinIndex]
  split_ifs <;> omega

/-- The twin-matching donor weight rule: for target unit $k$ and excluded set $S$, if
`twinIndex k ∉ S` it places weight $1$ on `twinIndex k`; otherwise, when $[N] \setminus S$ is
nonempty, it places weight $1$ on a chosen donor in $[N] \setminus S$. -/
noncomputable def twinWeightRule {N : ℕ} (S : Finset (Fin N)) (k : Fin N) (j : Fin N) : ℝ :=
  if twinIndex k ∉ S then
    if j = twinIndex k then 1 else 0
  else if h : (Finset.univ \ S).Nonempty then
    if j = h.choose then 1 else 0
  else 0

/-- Definitional unfolding of `twinWeightRule`. -/
theorem twinWeightRule_def {N : ℕ} (S : Finset (Fin N)) (k j : Fin N) :
    twinWeightRule S k j =
      if twinIndex k ∉ S then
        if j = twinIndex k then 1 else 0
      else if h : (Finset.univ \ S).Nonempty then
        if j = h.choose then 1 else 0
      else 0 :=
  rfl

/-- `twinWeightRule` is a valid leave-out donor weight rule. -/
theorem isValidDonorWeightRule_twinWeightRule (N : ℕ) :
    IsValidDonorWeightRule (@twinWeightRule N) := by
  intro S k hS
  rw [mem_donorSimplex_iff]
  by_cases htwin : twinIndex k ∉ S
  · have hmem : twinIndex k ∈ Finset.univ \ S :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htwin⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      simp only [twinWeightRule, htwin]
      split_ifs <;> norm_num
    · intro j hj
      simp only [twinWeightRule, htwin]
      have hne : j ≠ twinIndex k := fun hEq ↦ hj (hEq ▸ hmem)
      simp [hne]
    · simp [twinWeightRule, htwin, hmem]
  · have hmem : hS.choose ∈ Finset.univ \ S := hS.choose_spec
    refine ⟨?_, ?_, ?_⟩
    · intro j
      simp only [twinWeightRule, htwin, ↓reduceIte, hS, ↓reduceDIte]
      split_ifs <;> norm_num
    · intro j hj
      simp only [twinWeightRule, htwin, ↓reduceIte, hS, ↓reduceDIte]
      have hne : j ≠ hS.choose := fun hEq ↦ hj (hEq ▸ hmem)
      simp [hne]
    · simp [twinWeightRule, htwin, hS, hmem]

/-- When `twinIndex k ≠ k`, the single-leave-out synthetic control prediction under
`twinWeightRule {k} k` equals the trajectory of `twinIndex k`. -/
theorem scPredict_twinWeightRule_singleton {N T : ℕ} (Y : Fin N → Fin T → ℝ)
    {k : Fin N} (hk : twinIndex k ≠ k) (t : Fin T) :
    scPredict Y (twinWeightRule {k} k) t = Y (twinIndex k) t := by
  have hnotmem : twinIndex k ∉ ({k} : Finset (Fin N)) := by
    simp [hk]
  rw [scPredict_def]
  simp [twinWeightRule, hnotmem]

/-- A panel or treatment effect matrix `A : Fin N → Fin T → ℝ` is twin-paired if every unit
shares the exact same trajectory as its twin `twinIndex i`. -/
def IsTwinPaired {N T : ℕ} (A : Fin N → Fin T → ℝ) : Prop :=
  ∀ i : Fin N, A (twinIndex i) = A i

/-- Definitional characterization of `IsTwinPaired`. -/
theorem isTwinPaired_def {N T : ℕ} (A : Fin N → Fin T → ℝ) :
    IsTwinPaired A ↔ ∀ i : Fin N, A (twinIndex i) = A i :=
  Iff.rfl

@[simp, grind =]
theorem isTwinPaired_iff {N T : ℕ} (A : Fin N → Fin T → ℝ) :
    IsTwinPaired A ↔ ∀ i : Fin N, A (twinIndex i) = A i :=
  Iff.rfl

/-- Any constant panel is twin-paired. -/
theorem isTwinPaired_const {N T : ℕ} (c : ℝ) :
    IsTwinPaired (fun (_ : Fin N) (_ : Fin T) ↦ c) :=
  fun _ ↦ rfl

/-- For a twin-paired control panel `y0` and a treated unit $I$ with `twinIndex I ≠ I`, the
treated unit's single-leave-out post-RMSPE under `twinWeightRule` equals
$(T - T_0)^{-1} \sum_{t \ge T_0} \eta^2 \tau_{I,t}^2$. -/
theorem postRMSPEPlaceboScore_treated_of_isTwinPaired {N T : ℕ}
    {y0 : Fin N → Fin T → ℝ} (hy0 : IsTwinPaired y0) (τ : Fin N → Fin T → ℝ)
    (T₀ : ℕ) (η : ℝ) {I : Fin N} (hI : twinIndex I ≠ I) :
    postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I I =
      (∑ t : Fin T with T₀ ≤ t.val, (η * τ I t) ^ 2) / ((T - T₀ : ℕ) : ℝ) := by
  rw [postRMSPEPlaceboScore_def, postRMSPELeaveOutTable_def, postRMSPE_def]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht0 : T₀ ≤ t.val := (Finset.mem_filter.mp ht).2
  rw [altObservedPanel_treated_of_le y0 τ η I ht0,
    scPredict_twinWeightRule_singleton _ hI t,
    altObservedPanel_of_ne y0 τ T₀ η hI t, congrFun (hy0 I) t]
  ring

/-- For a twin-paired control panel `y0` and a treated unit $I$ with `twinIndex I ≠ I`, the twin
unit `twinIndex I` has the exact same single-leave-out post-RMSPE score as the treated unit $I$. -/
theorem postRMSPEPlaceboScore_twinIndex_eq {N T : ℕ}
    {y0 : Fin N → Fin T → ℝ} (hy0 : IsTwinPaired y0) (τ : Fin N → Fin T → ℝ)
    (T₀ : ℕ) (η : ℝ) {I : Fin N} (hI : twinIndex I ≠ I) :
    postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I (twinIndex I) =
      postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I I := by
  rw [postRMSPEPlaceboScore_treated_of_isTwinPaired hy0 τ T₀ η hI]
  rw [postRMSPEPlaceboScore_def, postRMSPELeaveOutTable_def, postRMSPE_def]
  have hJ : twinIndex (twinIndex I) ≠ twinIndex I := by
    rw [twinIndex_twinIndex]
    exact hI.symm
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht0 : T₀ ≤ t.val := (Finset.mem_filter.mp ht).2
  rw [altObservedPanel_of_ne y0 τ T₀ η hI t,
    scPredict_twinWeightRule_singleton _ hJ t,
    twinIndex_twinIndex,
    altObservedPanel_treated_of_le y0 τ η I ht0,
    congrFun (hy0 I) t]
  ring

/-- For a twin-paired control panel `y0` and any treated unit $I$ with `twinIndex I ≠ I`, the
approximate placebo $p$-value satisfies $p_{\mathrm{app\text{-}placebo}}(I) \ge 1 / N$. -/
theorem one_div_le_approxPlaceboPValue_of_isTwinPaired {N T : ℕ}
    {y0 : Fin N → Fin T → ℝ} (hy0 : IsTwinPaired y0) (τ : Fin N → Fin T → ℝ)
    (T₀ : ℕ) (η : ℝ) {I : Fin N} (hI : twinIndex I ≠ I) :
    1 / (N : ℝ) ≤
      approxPlaceboPValue (postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I) I := by
  rw [approxPlaceboPValue_def]
  have hmem :
      twinIndex I ∈
        (Finset.univ.erase I).filter fun i : Fin N ↦
          postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I I ≤
            postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I i := by
    rw [Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨hI, Finset.mem_univ _⟩,
      (postRMSPEPlaceboScore_twinIndex_eq hy0 τ T₀ η hI).symm.le⟩
  have hcard :
      (1 : ℝ) ≤
        (((Finset.univ.erase I).filter fun i : Fin N ↦
          postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I I ≤
            postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I i).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨twinIndex I, hmem⟩
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg N)

/-- When $N$ is even, for any twin-paired control panel `y0`, any effect matrix $\tau$, any
$\eta \in \mathbb{R}$, and any level $\alpha < 1 / N$, the conditional uniform rejection
probability of the approximate placebo test under `twinWeightRule` is $0$. -/
theorem uniformRejectProb_approxPlacebo_eq_zero_of_even {N T : ℕ} (hN : Even N)
    {y0 : Fin N → Fin T → ℝ} (hy0 : IsTwinPaired y0) (τ : Fin N → Fin T → ℝ)
    (T₀ : ℕ) (η : ℝ) {α : ℝ} (hα : α < 1 / (N : ℝ)) :
    uniformRejectProb
      (fun I ↦ approxPlaceboPValue (postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I) I) α = 0 := by
  rw [uniformRejectProb_def, div_eq_zero_iff]
  left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro I _
  exact not_le_of_gt
    (hα.trans_le
      (one_div_le_approxPlaceboPValue_of_isTwinPaired hy0 τ T₀ η (twinIndex_ne_self_of_even hN I)))

/-- For any $N$ (in particular odd $N$), any twin-paired control panel `y0`, any effect matrix
$\tau$, any $\eta \in \mathbb{R}$, and any level $\alpha < 1 / N$, the conditional uniform
rejection probability of the approximate placebo test under `twinWeightRule` is at most $1 / N$. -/
theorem uniformRejectProb_approxPlacebo_le_one_div_of_isTwinPaired {N T : ℕ}
    {y0 : Fin N → Fin T → ℝ} (hy0 : IsTwinPaired y0) (τ : Fin N → Fin T → ℝ)
    (T₀ : ℕ) (η : ℝ) {α : ℝ} (hα : α < 1 / (N : ℝ)) :
    uniformRejectProb
      (fun I ↦ approxPlaceboPValue (postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I) I) α ≤
      1 / (N : ℝ) := by
  rw [uniformRejectProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hsub :
      (Finset.univ.filter fun I : Fin N ↦
        approxPlaceboPValue (postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I) I ≤ α) ⊆
        Finset.univ.filter fun I : Fin N ↦ twinIndex I = I := by
    intro I hI
    rw [Finset.mem_filter] at hI ⊢
    refine ⟨Finset.mem_univ I, ?_⟩
    by_contra hne
    exact not_le_of_gt
      (hα.trans_le (one_div_le_approxPlaceboPValue_of_isTwinPaired hy0 τ T₀ η hne)) hI.2
  have hle :
      (Finset.univ.filter fun I : Fin N ↦
        approxPlaceboPValue (postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I) I ≤ α).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (card_filter_twinIndex_eq_self_le_one N)
  exact_mod_cast hle

/-- Inconsistency of the approximate placebo test for even $N$: if $G$ is supported on twin-paired
control panels ($G(\{y_0 : \neg \mathrm{IsTwinPaired}(y_0)\}) = 0$) and $\alpha < 1 / N$, then
$\mathbb{P}_{G, \tau, H_{1,\eta}}(p_{\mathrm{app\text{-}placebo}} \le \alpha) = 0$ for all
$\eta$. -/
theorem approxPlaceboUncondPower_eq_zero_of_even {N T : ℕ} (hN : Even N)
    {G : MeasureTheory.Measure (Fin N → Fin T → ℝ)}
    (hG : G {y0 | ¬ IsTwinPaired y0} = 0)
    (τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η : ℝ) {α : ℝ} (hα : α < 1 / (N : ℝ)) :
    approxPlaceboUncondPower G (fun _ ↦ twinWeightRule) τ T₀ η α = 0 := by
  rw [approxPlaceboUncondPower_def, div_eq_zero_iff]
  left
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  have hsub :
      {y0 | approxPlaceboPValue (postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I) I ≤ α} ⊆
        {y0 | ¬ IsTwinPaired y0} := by
    intro y0 hy0 htwin
    exact not_le_of_gt
      (hα.trans_le
        (one_div_le_approxPlaceboPValue_of_isTwinPaired htwin τ T₀ η
          (twinIndex_ne_self_of_even hN I))) hy0
  rw [MeasureTheory.measureReal_def, MeasureTheory.measure_mono_null hsub hG, ENNReal.toReal_zero]

/-- Inconsistency of the approximate placebo test for general (including odd) $N$: if $G$ is a
probability measure supported on twin-paired control panels and $\alpha < 1 / N$, then
$\mathbb{P}_{G, \tau, H_{1,\eta}}(p_{\mathrm{app\text{-}placebo}} \le \alpha) \le 1 / N$ for all
$\eta$. -/
theorem approxPlaceboUncondPower_le_one_div {N T : ℕ}
    {G : MeasureTheory.Measure (Fin N → Fin T → ℝ)} [MeasureTheory.IsProbabilityMeasure G]
    (hG : G {y0 | ¬ IsTwinPaired y0} = 0)
    (τ : Fin N → Fin T → ℝ) (T₀ : ℕ) (η : ℝ) {α : ℝ} (hα : α < 1 / (N : ℝ)) :
    approxPlaceboUncondPower G (fun _ ↦ twinWeightRule) τ T₀ η α ≤ 1 / (N : ℝ) := by
  rw [approxPlaceboUncondPower_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hterm :
      ∀ I : Fin N,
        G.real
          {y0 | approxPlaceboPValue (postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I) I ≤ α} ≤
          if twinIndex I = I then 1 else 0 := by
    intro I
    split_ifs with hEq
    · exact MeasureTheory.measureReal_le_one
    · have hsub :
          {y0 | approxPlaceboPValue (postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I) I ≤ α} ⊆
            {y0 | ¬ IsTwinPaired y0} := by
        intro y0 hy0 htwin
        exact not_le_of_gt
          (hα.trans_le (one_div_le_approxPlaceboPValue_of_isTwinPaired htwin τ T₀ η hEq)) hy0
      rw [MeasureTheory.measureReal_def, MeasureTheory.measure_mono_null hsub hG,
        ENNReal.toReal_zero]
  calc
    (∑ I : Fin N,
        G.real
          {y0 | approxPlaceboPValue (postRMSPEPlaceboScore y0 τ twinWeightRule T₀ η I) I ≤ α}) ≤
        ∑ I : Fin N, (if twinIndex I = I then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun I _ ↦ hterm I
    _ = ((Finset.univ.filter fun I : Fin N ↦ twinIndex I = I).card : ℝ) := by
      simp
    _ ≤ 1 := by
      exact_mod_cast card_filter_twinIndex_eq_self_le_one N

/-- Explicit twin-paired control panel indexed by scale parameter $c \in \mathbb{R}$, assigning
value $c (\lfloor i / 2 \rfloor + 1)$ to unit $i$ at every time period. -/
def twinConstPanel (N T : ℕ) (c : ℝ) : Fin N → Fin T → ℝ :=
  fun i _ ↦ c * (((i.val / 2) + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `twinConstPanel`. -/
theorem twinConstPanel_def (N T : ℕ) (c : ℝ) (i : Fin N) (t : Fin T) :
    twinConstPanel N T c i t = c * (((i.val / 2) + 1 : ℕ) : ℝ) :=
  rfl

@[simp, grind =]
theorem twinConstPanel_apply (N T : ℕ) (c : ℝ) (i : Fin N) (t : Fin T) :
    twinConstPanel N T c i t = c * (((i.val / 2) + 1 : ℕ) : ℝ) :=
  rfl

/-- Every `twinConstPanel N T c` is twin-paired. -/
theorem isTwinPaired_twinConstPanel (N T : ℕ) (c : ℝ) :
    IsTwinPaired (twinConstPanel N T c) := by
  intro i
  ext t
  simp [twinConstPanel, val_twinIndex_div_two]

/-- For $c \in (0, 1]$, `twinConstPanel N T c` is bounded by $N$. -/
theorem isBoundedPanel_twinConstPanel {N T : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    IsBoundedPanel (twinConstPanel N T c) (N : ℝ) := by
  intro i t
  have hnonneg : (0 : ℝ) ≤ (((i.val / 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [twinConstPanel_def, abs_mul, abs_of_pos hc0, abs_of_nonneg hnonneg]
  have hle : (((i.val / 2) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by have := i.isLt; omega : (i.val / 2) + 1 ≤ N)
  nlinarith

/-- Infinite family of twin-paired point-mass control panel distributions
$\mathcal{G}_{\mathrm{twin}} = \{\delta_{\mathrm{twinConstPanel}(c)} : c \in (0, 1]\}$. -/
noncomputable def twinDiracFamily (N T : ℕ) :
    Set (MeasureTheory.Measure (Fin N → Fin T → ℝ)) :=
  (fun c : ℝ ↦ MeasureTheory.Measure.dirac (twinConstPanel N T c)) '' Set.Ioc 0 1

/-- Definitional unfolding of `twinDiracFamily`. -/
theorem twinDiracFamily_def (N T : ℕ) :
    twinDiracFamily N T =
      (fun c : ℝ ↦ MeasureTheory.Measure.dirac (twinConstPanel N T c)) '' Set.Ioc 0 1 :=
  rfl

/-- `twinDiracFamily N T` is nonempty. -/
theorem twinDiracFamily_nonempty (N T : ℕ) :
    (twinDiracFamily N T).Nonempty :=
  ⟨MeasureTheory.Measure.dirac (twinConstPanel N T 1), 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩

/-- Every measure in `twinDiracFamily N T` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_twinDiracFamily {N T : ℕ}
    {G : MeasureTheory.Measure (Fin N → Fin T → ℝ)} (hG : G ∈ twinDiracFamily N T) :
    MeasureTheory.IsProbabilityMeasure G := by
  rcases hG with ⟨c, _, rfl⟩
  infer_instance

/-- Every measure in `twinDiracFamily N T` assigns measure zero to non-twin-paired panels. -/
theorem measure_not_isTwinPaired_of_mem_twinDiracFamily {N T : ℕ}
    {G : MeasureTheory.Measure (Fin N → Fin T → ℝ)} (hG : G ∈ twinDiracFamily N T) :
    G {y0 | ¬ IsTwinPaired y0} = 0 := by
  rcases hG with ⟨c, _, rfl⟩
  have h := (isTwinPaired_iff _).mp (isTwinPaired_twinConstPanel N T c)
  simp [h]

/-- `twinDiracFamily N T` is a tight family of panel distributions. -/
theorem isTightPanelFamily_twinDiracFamily (N T : ℕ) :
    IsTightPanelFamily (twinDiracFamily N T) := by
  intro ε hε
  refine ⟨(N : ℝ), Nat.cast_nonneg N, ?_⟩
  rintro G ⟨c, ⟨hc0, hc1⟩, rfl⟩
  have hmem : twinConstPanel N T c ∈ {y0 | ∀ (i : Fin N) (t : Fin T), |y0 i t| ≤ (N : ℝ)} :=
    isBoundedPanel_twinConstPanel hc0 hc1
  have hreal :
      (MeasureTheory.Measure.dirac (twinConstPanel N T c)).real
        {y0 | IsBoundedPanel y0 (N : ℝ)} = 1 := by
    simp [MeasureTheory.measureReal_def, Set.indicator_of_mem hmem]
  rw [hreal]
  linarith

/-- When $0 < N$ and $0 < T$, `twinDiracFamily N T` is infinite. -/
theorem infinite_twinDiracFamily {N T : ℕ} (hN : 0 < N) (hT : 0 < T) :
    (twinDiracFamily N T).Infinite := by
  refine Set.Infinite.image ?_ (Set.Ioc_infinite zero_lt_one)
  intro c₁ _ c₂ _ hEq
  dsimp at hEq
  have hpanel : twinConstPanel N T c₁ = twinConstPanel N T c₂ := by
    by_contra hne
    have hnotmem :
        twinConstPanel N T c₁ ∉ ({twinConstPanel N T c₂} : Set (Fin N → Fin T → ℝ)) := by
      simp [hne]
    have h1 :
        MeasureTheory.Measure.dirac (twinConstPanel N T c₁)
          ({twinConstPanel N T c₁} : Set (Fin N → Fin T → ℝ)) = 1 := by
      simp
    have h2 :
        MeasureTheory.Measure.dirac (twinConstPanel N T c₂)
          ({twinConstPanel N T c₁} : Set (Fin N → Fin T → ℝ)) = 0 := by
      have hnotmem' :
          twinConstPanel N T c₂ ∉ ({twinConstPanel N T c₁} : Set (Fin N → Fin T → ℝ)) :=
        fun h ↦ hnotmem (Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp h).symm)
      simp [Set.indicator_of_notMem hnotmem']
    rw [hEq] at h1
    exact one_ne_zero (h1.symm.trans h2)
  have heval := congrFun (congrFun hpanel ⟨0, hN⟩) ⟨0, hT⟩
  simpa [twinConstPanel] using heval

/-- For every $G \in \mathrm{twinDiracFamily}(N, T)$, every $\tau \in \Gamma$, every
$\eta \in \mathbb{R}$, and any $\alpha < 1 / N$, the approximate placebo test under
`twinWeightRule` has zero power when $N$ is even and power at most $1 / N$ for arbitrary $N$. -/
theorem approxPlaceboUncondPower_twinDiracFamily {N T T₀ : ℕ}
    {G : MeasureTheory.Measure (Fin N → Fin T → ℝ)} (hG : G ∈ twinDiracFamily N T)
    (τ : Fin N → Fin T → ℝ) (η : ℝ) {α : ℝ} (hα : α < 1 / (N : ℝ)) :
    (Even N → approxPlaceboUncondPower G (fun _ ↦ twinWeightRule) τ T₀ η α = 0) ∧
      approxPlaceboUncondPower G (fun _ ↦ twinWeightRule) τ T₀ η α ≤ 1 / (N : ℝ) := by
  have : MeasureTheory.IsProbabilityMeasure G :=
    isProbabilityMeasure_of_mem_twinDiracFamily hG
  have hnull := measure_not_isTwinPaired_of_mem_twinDiracFamily hG
  exact ⟨fun hEven ↦ approxPlaceboUncondPower_eq_zero_of_even hEven hnull τ T₀ η hα,
    approxPlaceboUncondPower_le_one_div hnull τ T₀ η hα⟩

/-- The singleton family $\{\delta_0\}$ concentrated at the zero control panel is tight. -/
theorem isTightPanelFamily_singleton_dirac_zero (N T : ℕ) :
    IsTightPanelFamily ({MeasureTheory.Measure.dirac (0 : Fin N → Fin T → ℝ)} :
      Set (MeasureTheory.Measure (Fin N → Fin T → ℝ))) := by
  intro ε hε
  refine ⟨0, le_rfl, ?_⟩
  rintro G rfl
  have hreal :
      (MeasureTheory.Measure.dirac (0 : Fin N → Fin T → ℝ)).real
        {y0 | IsBoundedPanel y0 0} = 1 := by
    simp [MeasureTheory.measureReal_def]
  rw [hreal]
  linarith

/-- Errata counterexample for arbitrary tight families $\mathcal{G}$: at the zero control panel
$y_0 = 0$ (whose Dirac mass forms the tight singleton family $\mathcal{G} = \{\delta_0\}$), if
$T_0 < T$, $0 < N$, and the valid donor weight rule $w(0)$ avoids the treated unit $I$ when
forming single-leave-out placebo controls for $i \neq I$ ($w(0, \{i\}, i, I) = 0$), then for
every $\tau \in \Gamma$, every $\eta \neq 0$, and every $\alpha \ge 0$, the approximate placebo
test rejects with probability $1$. -/
theorem approxPlaceboUncondPower_dirac_zero_eq_one {N T : ℕ} (hN : 0 < N) {T₀ : ℕ} (hT : T₀ < T)
    {w : (Fin N → Fin T → ℝ) → Finset (Fin N) → Fin N → Fin N → ℝ}
    (hw_treated : ∀ I : Fin N, w 0 {I} I I = 0)
    (hw_untreated : ∀ I i : Fin N, i ≠ I → w 0 {i} i I = 0)
    {τ : Fin N → Fin T → ℝ} (hτ : τ ∈ effectSignalClass N T T₀)
    {η : ℝ} (hη : η ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    approxPlaceboUncondPower (MeasureTheory.Measure.dirac 0) w τ T₀ η α = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hTpos : (0 : ℝ) < ((T - T₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hT
  have hpval_zero :
      ∀ I : Fin N,
        approxPlaceboPValue (postRMSPEPlaceboScore 0 τ (w 0) T₀ η I) I = 0 := by
    intro I
    rw [approxPlaceboPValue_def, div_eq_zero_iff]
    left
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    have hiI : i ≠ I := (Finset.mem_erase.mp hi).1
    have hpred_zero :
        ∀ k : Fin N, w 0 {k} k I = 0 →
          ∀ t : Fin T, scPredict (altObservedPanel 0 τ T₀ η I) (w 0 {k} k) t = 0 := by
      intro k hwk t
      rw [scPredict_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = I
      · subst hj
        rw [hwk, zero_mul]
      · rw [altObservedPanel_of_ne 0 τ T₀ η hj t]
        simp
    have hscore_i : postRMSPEPlaceboScore 0 τ (w 0) T₀ η I i = 0 := by
      rw [postRMSPEPlaceboScore_def, postRMSPELeaveOutTable_def, postRMSPE_def, div_eq_zero_iff]
      left
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [altObservedPanel_of_ne 0 τ T₀ η hiI t,
        hpred_zero i (hw_untreated I i hiI) t]
      simp
    have hscore_I_pos : 0 < postRMSPEPlaceboScore 0 τ (w 0) T₀ η I I := by
      rw [postRMSPEPlaceboScore_def, postRMSPELeaveOutTable_def, postRMSPE_def]
      refine div_pos ?_ hTpos
      have hsum_eq :
          (∑ t : Fin T with T₀ ≤ t.val,
            (altObservedPanel 0 τ T₀ η I I t -
              scPredict (altObservedPanel 0 τ T₀ η I) (w 0 {I} I) t) ^ 2) =
            η ^ 2 * ∑ t : Fin T with T₀ ≤ t.val, (τ I t) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht0 : T₀ ≤ t.val := (Finset.mem_filter.mp ht).2
        rw [altObservedPanel_treated_of_le 0 τ η I ht0,
          hpred_zero I (hw_treated I) t]
        simp only [Pi.zero_apply, zero_add, sub_zero]
        ring
      rw [hsum_eq]
      have hτI : 1 ≤ ∑ t : Fin T with T₀ ≤ t.val, (τ I t) ^ 2 :=
        (mem_effectSignalClass_iff.mp hτ) I
      have hη2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
      nlinarith
    rw [hscore_i]
    exact not_le_of_gt hscore_I_pos
  rw [approxPlaceboUncondPower_def, div_eq_one_iff_eq hNpos.ne']
  calc
    (∑ I : Fin N,
        (MeasureTheory.Measure.dirac (0 : Fin N → Fin T → ℝ)).real
          {y0 | approxPlaceboPValue (postRMSPEPlaceboScore y0 τ (w y0) T₀ η I) I ≤ α}) =
        ∑ _I : Fin N, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hmem :
          (0 : Fin N → Fin T → ℝ) ∈
            {y0 | approxPlaceboPValue (postRMSPEPlaceboScore y0 τ (w y0) T₀ η I) I ≤ α} := by
        change approxPlaceboPValue (postRMSPEPlaceboScore 0 τ (w 0) T₀ η I) I ≤ α
        rw [hpval_zero I]
        exact hα
      simp [MeasureTheory.measureReal_def, Set.indicator_of_mem hmem]
    _ = (N : ℝ) := by simp

end Papers.arxiv_2401_07152.SyntheticControl
end
