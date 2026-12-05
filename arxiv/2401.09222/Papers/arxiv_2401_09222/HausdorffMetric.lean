module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunchen Tsai, Shingyu Leung, "Local
   Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems", arXiv:2401.09222,
   https://arxiv.org/abs/2401.09222. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09222.ContinuousFrechet
public import Papers.arxiv_2401_09222.DiscreteFrechet
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Hausdorff Trajectory Metrics and Fréchet Domination

Formalizes Section 3.6.3 (`content.tex:305-315`) of Tsai and Leung, *Local Trajectory Variation
Exponent (LTVE) for Visualizing Dynamical Systems* (`arXiv:2401.09222`):

- Continuous one-sided and symmetric Hausdorff trajectory distances (`oneSidedHausdorff`,
  `hausdorffTrajectoryDist`) and their discrete counterparts (`discreteOneSidedHausdorff`,
  `discreteHausdorffDist`).
- Equivalence with Mathlib's `Metric.infDist` and `Metric.hausdorffDist` on trajectory ranges
  (`oneSidedHausdorff_eq_infDist`, `hausdorffTrajectoryDist_eq_metricHausdorffDist`,
  `discreteOneSidedHausdorff_eq_infDist`, `discreteHausdorffDist_eq_metricHausdorffDist`) and
  the triangle inequalities (`hausdorffTrajectoryDist_triangle`,
  `discreteHausdorffDist_triangle`).
- Domination by the continuous and discrete Fréchet distances
  (`hausdorffTrajectoryDist_le_frechetDist`, `discreteHausdorffDist_le_discreteFrechetDist`).
- Time-reversal counterexample `hausdorffTrajectoryDist_reversal_counterexample` ($\Psi_1(t) = t$
  vs. $\Psi_2(t) = 1 - t$) illustrating order-invariance of the Hausdorff metric.

## Main declarations

- `oneSidedHausdorff`, `hausdorffTrajectoryDist`, `discreteOneSidedHausdorff`,
  `discreteHausdorffDist`.
- `oneSidedHausdorff_eq_infDist`, `hausdorffTrajectoryDist_eq_metricHausdorffDist`,
  `hausdorffTrajectoryDist_triangle`, `discreteOneSidedHausdorff_eq_infDist`,
  `discreteHausdorffDist_eq_metricHausdorffDist`, `discreteHausdorffDist_triangle`.
- `hausdorffTrajectoryDist_le_frechetDist`, `discreteHausdorffDist_le_discreteFrechetDist`,
  `hausdorffTrajectoryDist_reversal_counterexample`.

## Source correspondence

- `content.tex`:
  Section 3.6.3 (`content.tex:305-315`, Hausdorff Metric).
-/

public section

open Set

namespace Papers.arxiv_2401_09222

section Hausdorff

/-- One-sided Hausdorff distance $d_H'(\Psi, y) = \inf_{\tau \in [t_0, t_0 + T]}
\|\Psi(\tau) - y\|_2$ (`content.tex:309-310`). -/
@[expose] noncomputable def oneSidedHausdorff {E : Type*} [PseudoMetricSpace E]
    (t₀ T : ℝ) (Ψ : ℝ → E) (y : E) : ℝ :=
  sInf ((fun τ ↦ dist (Ψ τ) y) '' Icc t₀ (t₀ + T))

theorem oneSidedHausdorff_def {E : Type*} [PseudoMetricSpace E]
    (t₀ T : ℝ) (Ψ : ℝ → E) (y : E) :
    oneSidedHausdorff t₀ T Ψ y = sInf ((fun τ ↦ dist (Ψ τ) y) '' Icc t₀ (t₀ + T)) := rfl

/-- Symmetric trajectory Hausdorff distance $d_H(\Psi_1, \Psi_2)$ (`content.tex:312-313`). -/
@[expose] noncomputable def hausdorffTrajectoryDist {E : Type*} [PseudoMetricSpace E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) : ℝ :=
  max
    (sSup ((fun t ↦ oneSidedHausdorff t₀ T Ψ₁ (Ψ₂ t)) '' Icc t₀ (t₀ + T)))
    (sSup ((fun t ↦ oneSidedHausdorff t₀ T Ψ₂ (Ψ₁ t)) '' Icc t₀ (t₀ + T)))

theorem hausdorffTrajectoryDist_def {E : Type*} [PseudoMetricSpace E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) :
    hausdorffTrajectoryDist t₀ T Ψ₁ Ψ₂ =
      max
        (sSup ((fun t ↦ oneSidedHausdorff t₀ T Ψ₁ (Ψ₂ t)) '' Icc t₀ (t₀ + T)))
        (sSup ((fun t ↦ oneSidedHausdorff t₀ T Ψ₂ (Ψ₁ t)) '' Icc t₀ (t₀ + T))) := rfl

/-- Discrete one-sided Hausdorff distance on $k$-discrete trajectories (`content.tex:314`). -/
@[expose] noncomputable def discreteOneSidedHausdorff {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (Ψ : Fin k → E) (y : E) : ℝ :=
  sInf ((fun j : Fin k ↦ dist (Ψ j) y) '' Set.univ)

theorem discreteOneSidedHausdorff_def {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (Ψ : Fin k → E) (y : E) :
    discreteOneSidedHausdorff Ψ y = sInf ((fun j : Fin k ↦ dist (Ψ j) y) '' Set.univ) := rfl

/-- Discrete trajectory Hausdorff distance on $k$-discrete trajectories (`content.tex:314`). -/
@[expose] noncomputable def discreteHausdorffDist {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) : ℝ :=
  max
    (sSup ((fun j : Fin k ↦ discreteOneSidedHausdorff Ψ₁ (Ψ₂ j)) '' Set.univ))
    (sSup ((fun j : Fin k ↦ discreteOneSidedHausdorff Ψ₂ (Ψ₁ j)) '' Set.univ))

theorem discreteHausdorffDist_def {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) :
    discreteHausdorffDist Ψ₁ Ψ₂ =
      max
        (sSup ((fun j : Fin k ↦ discreteOneSidedHausdorff Ψ₁ (Ψ₂ j)) '' Set.univ))
        (sSup ((fun j : Fin k ↦ discreteOneSidedHausdorff Ψ₂ (Ψ₁ j)) '' Set.univ)) := rfl

/-- One-sided trajectory Hausdorff distance coincides with `Metric.infDist` to the trajectory
image $\Psi([t_0, t_0 + T])$ when $0 \le T$. -/
theorem oneSidedHausdorff_eq_infDist {E : Type*} [PseudoMetricSpace E]
    {t₀ T : ℝ} (hT : 0 ≤ T) (Ψ : ℝ → E) (y : E) :
    oneSidedHausdorff t₀ T Ψ y = Metric.infDist y (Ψ '' Icc t₀ (t₀ + T)) := by
  have hne_Icc : (Icc t₀ (t₀ + T)).Nonempty := nonempty_Icc.mpr (by linarith)
  have hglb : IsGLB ((fun τ ↦ dist (Ψ τ) y) '' Icc t₀ (t₀ + T))
      (Metric.infDist y (Ψ '' Icc t₀ (t₀ + T))) := by
    have h1 := Metric.isGLB_infDist (x := y) (hne_Icc.image Ψ)
    have himg : (dist y ·) '' (Ψ '' Icc t₀ (t₀ + T)) =
        (fun τ ↦ dist (Ψ τ) y) '' Icc t₀ (t₀ + T) := by
      ext r; simp only [mem_image, exists_exists_and_eq_and, dist_comm]
    rwa [himg] at h1
  exact hglb.csInf_eq (hne_Icc.image _)

/-- The trajectory Hausdorff distance equals `Metric.hausdorffDist` between the trajectory images
$\Psi_1([t_0, t_0 + T])$ and $\Psi_2([t_0, t_0 + T])$ for continuous trajectories when $0 \le T$. -/
theorem hausdorffTrajectoryDist_eq_metricHausdorffDist {E : Type*} [PseudoMetricSpace E]
    {t₀ T : ℝ} (hT : 0 ≤ T) {Ψ₁ Ψ₂ : ℝ → E}
    (h₁ : ContinuousOn Ψ₁ (Icc t₀ (t₀ + T)))
    (h₂ : ContinuousOn Ψ₂ (Icc t₀ (t₀ + T))) :
    hausdorffTrajectoryDist t₀ T Ψ₁ Ψ₂ =
      Metric.hausdorffDist (Ψ₁ '' Icc t₀ (t₀ + T)) (Ψ₂ '' Icc t₀ (t₀ + T)) := by
  let S₁ := Ψ₁ '' Icc t₀ (t₀ + T)
  let S₂ := Ψ₂ '' Icc t₀ (t₀ + T)
  have hne_Icc : (Icc t₀ (t₀ + T)).Nonempty := nonempty_Icc.mpr (by linarith)
  have hfin : Metric.hausdorffEDist S₁ S₂ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hne_Icc.image Ψ₁) (hne_Icc.image Ψ₂)
      (isCompact_Icc.image_of_continuousOn h₁).isBounded
      (isCompact_Icc.image_of_continuousOn h₂).isBounded
  have h_le : hausdorffTrajectoryDist t₀ T Ψ₁ Ψ₂ ≤ Metric.hausdorffDist S₁ S₂ := by
    rw [hausdorffTrajectoryDist_def]
    refine max_le (csSup_le (hne_Icc.image _) ?_) (csSup_le (hne_Icc.image _) ?_)
    · rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [oneSidedHausdorff_eq_infDist hT]
      have hmem : Ψ₂ t ∈ S₂ := ⟨t, ht, rfl⟩
      calc Metric.infDist (Ψ₂ t) S₁
        _ ≤ Metric.infDist (Ψ₂ t) S₂ + Metric.hausdorffDist S₂ S₁ :=
            Metric.infDist_le_infDist_add_hausdorffDist (by rwa [Metric.hausdorffEDist_comm])
        _ = Metric.hausdorffDist S₁ S₂ := by
            rw [Metric.infDist_zero_of_mem hmem, zero_add, Metric.hausdorffDist_comm]
    · rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [oneSidedHausdorff_eq_infDist hT]
      have hmem : Ψ₁ t ∈ S₁ := ⟨t, ht, rfl⟩
      calc Metric.infDist (Ψ₁ t) S₂
        _ ≤ Metric.infDist (Ψ₁ t) S₁ + Metric.hausdorffDist S₁ S₂ :=
            Metric.infDist_le_infDist_add_hausdorffDist hfin
        _ = Metric.hausdorffDist S₁ S₂ := by rw [Metric.infDist_zero_of_mem hmem, zero_add]
  have h_ge : Metric.hausdorffDist S₁ S₂ ≤ hausdorffTrajectoryDist t₀ T Ψ₁ Ψ₂ := by
    have hbdd1 : BddAbove ((fun t ↦ oneSidedHausdorff t₀ T Ψ₂ (Ψ₁ t)) '' Icc t₀ (t₀ + T)) := by
      have himg : (fun t ↦ oneSidedHausdorff t₀ T Ψ₂ (Ψ₁ t)) '' Icc t₀ (t₀ + T) =
          (fun t ↦ Metric.infDist (Ψ₁ t) S₂) '' Icc t₀ (t₀ + T) := by
        ext r; simp [oneSidedHausdorff_eq_infDist hT, S₂]
      rw [himg]
      exact (isCompact_Icc.image_of_continuousOn
        ((Metric.continuous_infDist_pt S₂).comp_continuousOn h₁)).bddAbove
    have hbdd2 : BddAbove ((fun t ↦ oneSidedHausdorff t₀ T Ψ₁ (Ψ₂ t)) '' Icc t₀ (t₀ + T)) := by
      have himg : (fun t ↦ oneSidedHausdorff t₀ T Ψ₁ (Ψ₂ t)) '' Icc t₀ (t₀ + T) =
          (fun t ↦ Metric.infDist (Ψ₂ t) S₁) '' Icc t₀ (t₀ + T) := by
        ext r; simp [oneSidedHausdorff_eq_infDist hT, S₁]
      rw [himg]
      exact (isCompact_Icc.image_of_continuousOn
        ((Metric.continuous_infDist_pt S₁).comp_continuousOn h₂)).bddAbove
    have hr_nn : 0 ≤ hausdorffTrajectoryDist t₀ T Ψ₁ Ψ₂ := by
      rw [hausdorffTrajectoryDist_def]
      refine le_trans ?_ (le_max_left _ _)
      have h0_nn : 0 ≤ (fun t ↦ oneSidedHausdorff t₀ T Ψ₁ (Ψ₂ t)) t₀ := by
        dsimp only; rw [oneSidedHausdorff_eq_infDist hT]; exact Metric.infDist_nonneg
      exact le_trans h0_nn (le_csSup hbdd2 ⟨t₀, left_mem_Icc.mpr (by linarith), rfl⟩)
    refine Metric.hausdorffDist_le_of_infDist hr_nn ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩; rw [← oneSidedHausdorff_eq_infDist hT]
      exact le_trans (le_csSup hbdd1 ⟨t, ht, rfl⟩) (le_max_right _ _)
    · rintro _ ⟨t, ht, rfl⟩; rw [← oneSidedHausdorff_eq_infDist hT]
      exact le_trans (le_csSup hbdd2 ⟨t, ht, rfl⟩) (le_max_left _ _)
  exact le_antisymm h_le h_ge

theorem hausdorffTrajectoryDist_nonneg {E : Type*} [PseudoMetricSpace E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) : 0 ≤ hausdorffTrajectoryDist t₀ T Ψ₁ Ψ₂ := by
  by_cases hT : 0 ≤ T
  · rw [hausdorffTrajectoryDist_def]
    refine le_trans ?_ (le_max_left _ _)
    by_cases hbdd : BddAbove ((fun t ↦ oneSidedHausdorff t₀ T Ψ₁ (Ψ₂ t)) '' Icc t₀ (t₀ + T))
    · have h0_nn : 0 ≤ (fun t ↦ oneSidedHausdorff t₀ T Ψ₁ (Ψ₂ t)) t₀ := by
        dsimp only; rw [oneSidedHausdorff_eq_infDist hT]; exact Metric.infDist_nonneg
      exact le_trans h0_nn (le_csSup hbdd ⟨t₀, left_mem_Icc.mpr (by linarith), rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · push Not at hT
    have hemp : Icc t₀ (t₀ + T) = ∅ := Icc_eq_empty_of_lt (by linarith)
    simp [hausdorffTrajectoryDist_def, hemp]

theorem hausdorffTrajectoryDist_self {E : Type*} [PseudoMetricSpace E]
    {t₀ T : ℝ} (hT : 0 ≤ T) (Ψ : ℝ → E) : hausdorffTrajectoryDist t₀ T Ψ Ψ = 0 := by
  have hne_Icc : (Icc t₀ (t₀ + T)).Nonempty := nonempty_Icc.mpr (by linarith)
  have hzero : ∀ t ∈ Icc t₀ (t₀ + T), oneSidedHausdorff t₀ T Ψ (Ψ t) = 0 := fun t ht ↦ by
    rw [oneSidedHausdorff_eq_infDist hT]; exact Metric.infDist_zero_of_mem ⟨t, ht, rfl⟩
  rw [hausdorffTrajectoryDist_def]
  have hsup : sSup ((fun t ↦ oneSidedHausdorff t₀ T Ψ (Ψ t)) '' Icc t₀ (t₀ + T)) = 0 := by
    refine le_antisymm (csSup_le (hne_Icc.image _) ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩; exact (hzero t ht).le
    · rw [← hzero t₀ (left_mem_Icc.mpr (by linarith))]
      refine le_csSup ⟨0, ?_⟩ ⟨t₀, left_mem_Icc.mpr (by linarith), rfl⟩
      rintro _ ⟨t, ht, rfl⟩; exact (hzero t ht).le
  rw [hsup, max_self]

theorem hausdorffTrajectoryDist_symm {E : Type*} [PseudoMetricSpace E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) :
    hausdorffTrajectoryDist t₀ T Ψ₁ Ψ₂ = hausdorffTrajectoryDist t₀ T Ψ₂ Ψ₁ := max_comm _ _

/-- Triangle inequality for the trajectory Hausdorff distance on continuous trajectories over
$[t_0, t_0 + T]$ when $0 \le T$. -/
theorem hausdorffTrajectoryDist_triangle {E : Type*} [PseudoMetricSpace E]
    {t₀ T : ℝ} (hT : 0 ≤ T) {Ψ₁ Ψ₂ Ψ₃ : ℝ → E}
    (h₁ : ContinuousOn Ψ₁ (Icc t₀ (t₀ + T)))
    (h₂ : ContinuousOn Ψ₂ (Icc t₀ (t₀ + T)))
    (h₃ : ContinuousOn Ψ₃ (Icc t₀ (t₀ + T))) :
    hausdorffTrajectoryDist t₀ T Ψ₁ Ψ₃ ≤
      hausdorffTrajectoryDist t₀ T Ψ₁ Ψ₂ + hausdorffTrajectoryDist t₀ T Ψ₂ Ψ₃ := by
  rw [hausdorffTrajectoryDist_eq_metricHausdorffDist hT h₁ h₃,
    hausdorffTrajectoryDist_eq_metricHausdorffDist hT h₁ h₂,
    hausdorffTrajectoryDist_eq_metricHausdorffDist hT h₂ h₃]
  have hne_Icc : (Icc t₀ (t₀ + T)).Nonempty := nonempty_Icc.mpr (by linarith)
  exact Metric.hausdorffDist_triangle
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hne_Icc.image _) (hne_Icc.image _)
      (isCompact_Icc.image_of_continuousOn h₁).isBounded
      (isCompact_Icc.image_of_continuousOn h₂).isBounded)

/-- The continuous Hausdorff trajectory distance is bounded above by the continuous Fréchet
distance (`content.tex:306`). -/
theorem hausdorffTrajectoryDist_le_frechetDist {E : Type*} [PseudoMetricSpace E]
    {t₀ T : ℝ} (hT : 0 ≤ T) {Ψ₁ Ψ₂ : ℝ → E}
    (h₁ : ContinuousOn Ψ₁ (Icc t₀ (t₀ + T)))
    (h₂ : ContinuousOn Ψ₂ (Icc t₀ (t₀ + T))) :
    hausdorffTrajectoryDist t₀ T Ψ₁ Ψ₂ ≤ frechetDist t₀ T Ψ₁ Ψ₂ := by
  have hne_Icc : (Icc t₀ (t₀ + T)).Nonempty := nonempty_Icc.mpr (by linarith)
  refine le_frechetDist hT h₁ h₂ fun α β hα hβ ↦ ?_
  have hcomp : IsCompact ((fun τ ↦ dist (Ψ₁ (α τ)) (Ψ₂ (β τ))) '' Icc t₀ (t₀ + T)) :=
    isCompact_Icc.image_of_continuousOn
      (continuous_dist.comp_continuousOn
        ((h₁.comp hα.continuousOn hα.mapsTo).prodMk (h₂.comp hβ.continuousOn hβ.mapsTo)))
  rw [hausdorffTrajectoryDist_def]
  refine max_le (csSup_le (hne_Icc.image _) ?_) (csSup_le (hne_Icc.image _) ?_)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨τ, hτ, hβτ⟩ := hβ.surjOn ht
    calc oneSidedHausdorff t₀ T Ψ₁ (Ψ₂ t)
      _ ≤ dist (Ψ₁ (α τ)) (Ψ₂ t) :=
          csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; exact dist_nonneg⟩ ⟨α τ, hα.mapsTo hτ, rfl⟩
      _ = dist (Ψ₁ (α τ)) (Ψ₂ (β τ)) := by rw [hβτ]
      _ ≤ sSup ((fun s ↦ dist (Ψ₁ (α s)) (Ψ₂ (β s))) '' Icc t₀ (t₀ + T)) :=
          le_csSup hcomp.bddAbove ⟨τ, hτ, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨τ, hτ, hατ⟩ := hα.surjOn ht
    calc oneSidedHausdorff t₀ T Ψ₂ (Ψ₁ t)
      _ ≤ dist (Ψ₂ (β τ)) (Ψ₁ t) :=
          csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; exact dist_nonneg⟩ ⟨β τ, hβ.mapsTo hτ, rfl⟩
      _ = dist (Ψ₁ (α τ)) (Ψ₂ (β τ)) := by rw [hατ, dist_comm]
      _ ≤ sSup ((fun s ↦ dist (Ψ₁ (α s)) (Ψ₂ (β s))) '' Icc t₀ (t₀ + T)) :=
          le_csSup hcomp.bddAbove ⟨τ, hτ, rfl⟩

/-- The discrete Hausdorff trajectory distance is bounded above by the discrete Fréchet
distance when $1 \le k$. -/
theorem discreteHausdorffDist_le_discreteFrechetDist {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (hk : 1 ≤ k) (Ψ₁ Ψ₂ : Fin k → E) :
    discreteHausdorffDist Ψ₁ Ψ₂ ≤ discreteFrechetDist Ψ₁ Ψ₂ := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
  let a := Fin.cast (Nat.sub_add_cancel hk)
  have hne : {r : ℝ | ∃ (m : ℕ) (a b : Fin (m + 1) → Fin k),
      IsDiscreteCoupling k m a b ∧ ∀ j : Fin (m + 1), dist (Ψ₁ (a j)) (Ψ₂ (b j)) ≤ r}.Nonempty := by
    refine ⟨Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ dist (Ψ₁ (a j)) (Ψ₂ (a j))),
      k - 1, a, a, isDiscreteCoupling_diag hk,
      fun j ↦ Finset.le_sup' (fun j ↦ dist (Ψ₁ (a j)) (Ψ₂ (a j))) (Finset.mem_univ j)⟩
  refine le_csInf hne ?_
  rintro r ⟨m, a, b, hc, hr⟩
  rw [discreteHausdorffDist_def]
  refine max_le (csSup_le (Set.univ_nonempty.image _) ?_) (csSup_le (Set.univ_nonempty.image _) ?_)
  · rintro _ ⟨j, _, rfl⟩
    obtain ⟨u, hbu⟩ := isDiscreteCoupling_surj_right hc j
    calc discreteOneSidedHausdorff Ψ₁ (Ψ₂ j)
      _ ≤ dist (Ψ₁ (a u)) (Ψ₂ j) :=
          csInf_le ⟨0, by rintro _ ⟨i, _, rfl⟩; exact dist_nonneg⟩ ⟨a u, mem_univ _, rfl⟩
      _ = dist (Ψ₁ (a u)) (Ψ₂ (b u)) := by rw [hbu]
      _ ≤ r := hr u
  · rintro _ ⟨j, _, rfl⟩
    obtain ⟨u, hau⟩ := isDiscreteCoupling_surj_left hc j
    calc discreteOneSidedHausdorff Ψ₂ (Ψ₁ j)
      _ ≤ dist (Ψ₂ (b u)) (Ψ₁ j) :=
          csInf_le ⟨0, by rintro _ ⟨i, _, rfl⟩; exact dist_nonneg⟩ ⟨b u, mem_univ _, rfl⟩
      _ = dist (Ψ₁ (a u)) (Ψ₂ (b u)) := by rw [hau, dist_comm]
      _ ≤ r := hr u

/-- Discrete one-sided trajectory Hausdorff distance coincides with `Metric.infDist` to the
trajectory image `Set.range Ψ` when `1 ≤ k` (`content.tex:314`). -/
theorem discreteOneSidedHausdorff_eq_infDist {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (hk : 1 ≤ k) (Ψ : Fin k → E) (y : E) :
    discreteOneSidedHausdorff Ψ y = Metric.infDist y (Set.range Ψ) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
  have hne : (Set.range Ψ).Nonempty := Set.range_nonempty Ψ
  have hglb : IsGLB ((fun j : Fin k ↦ dist (Ψ j) y) '' Set.univ)
      (Metric.infDist y (Set.range Ψ)) := by
    have h1 := Metric.isGLB_infDist (x := y) hne
    have himg : (dist y ·) '' Set.range Ψ = (fun j : Fin k ↦ dist (Ψ j) y) '' Set.univ := by
      ext r
      simp only [mem_image, mem_range, mem_univ, true_and, dist_comm]
      exact ⟨by rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩,
        by rintro ⟨j, rfl⟩; exact ⟨Ψ j, ⟨j, rfl⟩, rfl⟩⟩
    rwa [himg] at h1
  exact hglb.csInf_eq (Set.univ_nonempty.image _)

/-- The discrete trajectory Hausdorff distance equals `Metric.hausdorffDist` between `Set.range Ψ₁`
and `Set.range Ψ₂` when `1 ≤ k` (`content.tex:314`). -/
theorem discreteHausdorffDist_eq_metricHausdorffDist {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (hk : 1 ≤ k) (Ψ₁ Ψ₂ : Fin k → E) :
    discreteHausdorffDist Ψ₁ Ψ₂ = Metric.hausdorffDist (Set.range Ψ₁) (Set.range Ψ₂) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
  have hfin : Metric.hausdorffEDist (Set.range Ψ₁) (Set.range Ψ₂) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty _)
      (Set.range_nonempty _) (Set.finite_range _).isBounded (Set.finite_range _).isBounded
  have h_le : discreteHausdorffDist Ψ₁ Ψ₂ ≤ Metric.hausdorffDist (Set.range Ψ₁) (Set.range Ψ₂) := by
    rw [discreteHausdorffDist_def]
    refine max_le (csSup_le (Set.univ_nonempty.image _) ?_)
      (csSup_le (Set.univ_nonempty.image _) ?_)
    · rintro _ ⟨j, _, rfl⟩; dsimp only; rw [discreteOneSidedHausdorff_eq_infDist hk]
      calc Metric.infDist (Ψ₂ j) (Set.range Ψ₁)
        _ ≤ Metric.infDist (Ψ₂ j) (Set.range Ψ₂) +
              Metric.hausdorffDist (Set.range Ψ₂) (Set.range Ψ₁) :=
            Metric.infDist_le_infDist_add_hausdorffDist (by rwa [Metric.hausdorffEDist_comm])
        _ = Metric.hausdorffDist (Set.range Ψ₁) (Set.range Ψ₂) := by
            rw [Metric.infDist_zero_of_mem (Set.mem_range_self j), zero_add,
              Metric.hausdorffDist_comm]
    · rintro _ ⟨j, _, rfl⟩; dsimp only; rw [discreteOneSidedHausdorff_eq_infDist hk]
      calc Metric.infDist (Ψ₁ j) (Set.range Ψ₂)
        _ ≤ Metric.infDist (Ψ₁ j) (Set.range Ψ₁) +
              Metric.hausdorffDist (Set.range Ψ₁) (Set.range Ψ₂) :=
            Metric.infDist_le_infDist_add_hausdorffDist hfin
        _ = Metric.hausdorffDist (Set.range Ψ₁) (Set.range Ψ₂) := by
            rw [Metric.infDist_zero_of_mem (Set.mem_range_self j), zero_add]
  have h_ge : Metric.hausdorffDist (Set.range Ψ₁) (Set.range Ψ₂) ≤ discreteHausdorffDist Ψ₁ Ψ₂ := by
    have hbdd1 : BddAbove ((fun j : Fin k ↦ discreteOneSidedHausdorff Ψ₂ (Ψ₁ j)) '' Set.univ) :=
      ((Set.finite_univ.image _).bddAbove)
    have hbdd2 : BddAbove ((fun j : Fin k ↦ discreteOneSidedHausdorff Ψ₁ (Ψ₂ j)) '' Set.univ) :=
      ((Set.finite_univ.image _).bddAbove)
    have hr_nn : 0 ≤ discreteHausdorffDist Ψ₁ Ψ₂ := by
      rw [discreteHausdorffDist_def]
      refine le_trans ?_ (le_max_left _ _)
      obtain ⟨j₀⟩ := ‹Nonempty (Fin k)›
      have hj0 : 0 ≤ discreteOneSidedHausdorff Ψ₁ (Ψ₂ j₀) := by
        rw [discreteOneSidedHausdorff_eq_infDist hk]; exact Metric.infDist_nonneg
      exact le_trans hj0 (le_csSup hbdd2 ⟨j₀, mem_univ _, rfl⟩)
    refine Metric.hausdorffDist_le_of_infDist hr_nn ?_ ?_
    · rintro _ ⟨j, rfl⟩; rw [← discreteOneSidedHausdorff_eq_infDist hk]
      exact le_trans (le_csSup hbdd1 ⟨j, mem_univ _, rfl⟩) (le_max_right _ _)
    · rintro _ ⟨j, rfl⟩; rw [← discreteOneSidedHausdorff_eq_infDist hk]
      exact le_trans (le_csSup hbdd2 ⟨j, mem_univ _, rfl⟩) (le_max_left _ _)
  exact le_antisymm h_le h_ge

theorem discreteHausdorffDist_nonneg {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (hk : 1 ≤ k) (Ψ₁ Ψ₂ : Fin k → E) : 0 ≤ discreteHausdorffDist Ψ₁ Ψ₂ := by
  rw [discreteHausdorffDist_eq_metricHausdorffDist hk]
  exact Metric.hausdorffDist_nonneg

theorem discreteHausdorffDist_self {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (hk : 1 ≤ k) (Ψ : Fin k → E) : discreteHausdorffDist Ψ Ψ = 0 := by
  rw [discreteHausdorffDist_eq_metricHausdorffDist hk, Metric.hausdorffDist_self_zero]

theorem discreteHausdorffDist_symm {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) :
    discreteHausdorffDist Ψ₁ Ψ₂ = discreteHausdorffDist Ψ₂ Ψ₁ := max_comm _ _

/-- Triangle inequality for the discrete trajectory Hausdorff distance when `1 ≤ k`
(`content.tex:314`). -/
theorem discreteHausdorffDist_triangle {E : Type*} [PseudoMetricSpace E]
    {k : ℕ} (hk : 1 ≤ k) (Ψ₁ Ψ₂ Ψ₃ : Fin k → E) :
    discreteHausdorffDist Ψ₁ Ψ₃ ≤ discreteHausdorffDist Ψ₁ Ψ₂ + discreteHausdorffDist Ψ₂ Ψ₃ := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
  rw [discreteHausdorffDist_eq_metricHausdorffDist hk,
    discreteHausdorffDist_eq_metricHausdorffDist hk,
    discreteHausdorffDist_eq_metricHausdorffDist hk]
  exact Metric.hausdorffDist_triangle
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty _)
      (Set.range_nonempty _) (Set.finite_range _).isBounded (Set.finite_range _).isBounded)

/-- Explicit counterexample showing the trajectory Hausdorff distance ignores time ordering
(`content.tex:306`): $\Psi_1(t) = t$ and $\Psi_2(t) = 1 - t$ on $[0, 1]$ satisfy
$\Psi_1 \neq \Psi_2$ while $d_H(\Psi_1, \Psi_2) = 0$. -/
theorem hausdorffTrajectoryDist_reversal_counterexample :
    ∃ Ψ₁ Ψ₂ : ℝ → ℝ,
      Continuous Ψ₁ ∧ Continuous Ψ₂ ∧ Ψ₁ ≠ Ψ₂ ∧ hausdorffTrajectoryDist 0 1 Ψ₁ Ψ₂ = 0 := by
  let Ψ₁ : ℝ → ℝ := fun t ↦ t
  let Ψ₂ : ℝ → ℝ := fun t ↦ 1 - t
  refine ⟨Ψ₁, Ψ₂, continuous_id, continuous_const.sub continuous_id, ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; norm_num [Ψ₁, Ψ₂] at h0
  · rw [hausdorffTrajectoryDist_eq_metricHausdorffDist (by norm_num) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
      continuous_id.continuousOn (continuous_const.sub continuous_id).continuousOn]
    have himg1 : Ψ₁ '' Icc (0 : ℝ) (0 + 1) = Icc 0 1 := by simp [Ψ₁]
    have himg2 : Ψ₂ '' Icc (0 : ℝ) (0 + 1) = Icc 0 1 := by
      ext y; simp only [Ψ₂, zero_add, mem_image, mem_Icc]
      refine ⟨?_, fun hy ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    rw [himg1, himg2, Metric.hausdorffDist_self_zero]

end Hausdorff

end Papers.arxiv_2401_09222
