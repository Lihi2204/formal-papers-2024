module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.FeelerTree
public import TauCeti.Analysis.Contour.Curve.DiskCrosscut
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.DiskCrosscut
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Side

/-!
# Disk-Crosscut Right Pockets for Inverted Arrangement Feelers

This module specializes `TauCeti.Contour.DiskCrosscut` and
`TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Side` to the right-side pocket enclosed by
a subarc `α[t₁, t₂]` of an inverted simple `PlanarCurve` together with two disjoint feelers
`π₁, π₂` landing on `sphere 0 R`:

- `CrosscutData`: bundles a curve `α` inside `ball 0 R` and two feelers `π₁, π₂` at
  `0 < t₁ < t₂ < 1` landing at angles `φ₁ < φ₂ < φ₁ + 2π`.
- `CrosscutData.rightPocket`: the open connected Jordan inside bounded by `π₁.reverse`,
  `α[t₁, t₂]`, `π₂`, and the clockwise circle arc from `φ₂` to `φ₁` (`jordanSign = -1`).
- `CrosscutData.rightNormal_eventually_mem_rightPocket`, `CrosscutData.transverse_mem_rightPocket`,
  `CrosscutData.inward_circle_eventually_mem_rightPocket`: side classification along `α` and the
  boundary circle arc.
- `CrosscutData.feeler_mem_rightPocket_of_angle_mem` and
  `CrosscutData.feeler_notMem_filledHull_of_angle_mem`: topological side classification of any
  third feeler avoiding the crosscut solely from its landing angle on `sphere 0 R`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.Contour

section DiskCrosscutPocket

/-- Data for a disk crosscut formed by a subarc `α[t₁, t₂]` inside `ball 0 R` together with two
disjoint feelers `π₁, π₂` connecting `α t₁, α t₂` to `sphere 0 R` at angles `φ₁ < φ₂ < φ₁ + 2π`. -/
structure CrosscutData where
  /-- Disk radius `R > 0`. -/
  R : ℝ
  /-- Strict positivity of `R`. -/
  hR : 0 < R
  /-- Underlying simple curve lying strictly inside `ball 0 R`. -/
  α : PlanarCurve
  /-- Trace of `α` lies inside `ball 0 R`. -/
  hα_ball : α.toSet ⊆ Metric.ball (0 : ℂ) R
  /-- First attachment parameter `t₁ ∈ (0, 1)`. -/
  t₁ : ℝ
  /-- Second attachment parameter `t₂ ∈ (0, 1)`. -/
  t₂ : ℝ
  /-- `0 < t₁`. -/
  ht₁_pos : 0 < t₁
  /-- `t₁ < t₂`. -/
  ht₁₂ : t₁ < t₂
  /-- `t₂ < 1`. -/
  ht₂_lt : t₂ < 1
  /-- Landing angle of `π₁` on `sphere 0 R`. -/
  φ₁ : ℝ
  /-- Landing angle of `π₂` on `sphere 0 R`. -/
  φ₂ : ℝ
  /-- `φ₁ < φ₂`. -/
  hφ₁₂ : φ₁ < φ₂
  /-- `φ₂ < φ₁ + 2π`. -/
  hφ_span : φ₂ < φ₁ + 2 * Real.pi
  /-- First feeler from `α t₁` to `circleMap 0 R φ₁`. -/
  π₁ : PlanarCurve
  /-- Second feeler from `α t₂` to `circleMap 0 R φ₂`. -/
  π₂ : PlanarCurve
  /-- `π₁` starts at `α t₁`. -/
  hπ₁_0 : π₁.gamma 0 = α.gamma t₁
  /-- `π₁` ends at `circleMap 0 R φ₁`. -/
  hπ₁_1 : π₁.gamma 1 = circleMap 0 R φ₁
  /-- `π₂` starts at `α t₂`. -/
  hπ₂_0 : π₂.gamma 0 = α.gamma t₂
  /-- `π₂` ends at `circleMap 0 R φ₂`. -/
  hπ₂_1 : π₂.gamma 1 = circleMap 0 R φ₂
  /-- `π₁` stays in `ball 0 R` on `[0, 1)`. -/
  hπ₁_ball : ∀ t ∈ Set.Ico (0 : ℝ) 1, π₁.gamma t ∈ Metric.ball (0 : ℂ) R
  /-- `π₂` stays in `ball 0 R` on `[0, 1)`. -/
  hπ₂_ball : ∀ t ∈ Set.Ico (0 : ℝ) 1, π₂.gamma t ∈ Metric.ball (0 : ℂ) R
  /-- The two feelers are disjoint. -/
  hπ_disj : Disjoint π₁.toSet π₂.toSet
  /-- `π₁` meets `α` only at `α t₁`. -/
  hπ₁_inter : π₁.toSet ∩ α.toSet ⊆ {α.gamma t₁}
  /-- `π₂` meets `α` only at `α t₂`. -/
  hπ₂_inter : π₂.toSet ∩ α.toSet ⊆ {α.gamma t₂}

namespace CrosscutData

/-- The three-piece chain `[π₁.reverse, α[t₁, t₂], π₂]`. -/
noncomputable def chain (D : CrosscutData) : List PlanarCurve :=
  [D.π₁.reverse, D.α.subarc D.ht₁_pos.le D.ht₁₂ D.ht₂_lt.le, D.π₂]

/-- The crosscut parametrization on `[0, 3]`. -/
noncomputable def crosscut (D : CrosscutData) : ℝ → ℂ :=
  concatCurve D.chain

/-- The clockwise loop closing `D.crosscut` along the circle arc from `φ₂` down to `φ₁`. -/
@[expose] noncomputable def rightLoop (D : CrosscutData) : ℝ → ℂ :=
  arcLoop D.crosscut 3 0 D.R D.φ₂ D.φ₁

/-- Evaluation characterization of `CrosscutData.rightLoop`. -/
theorem rightLoop_eq (D : CrosscutData) :
    D.rightLoop = arcLoop D.crosscut 3 0 D.R D.φ₂ D.φ₁ := by
  rfl

/-- The counterclockwise loop closing `D.crosscut` along the circle arc from `φ₂` to `φ₁ + 2π`. -/
@[expose] noncomputable def leftLoop (D : CrosscutData) : ℝ → ℂ :=
  arcLoop D.crosscut 3 0 D.R D.φ₂ (D.φ₁ + 2 * Real.pi)

/-- Trace of the clockwise right-pocket Jordan curve. -/
@[expose] noncomputable def rightTrace (D : CrosscutData) : Set ℂ :=
  D.rightLoop '' uIcc 0 4

/-- Trace of the complementary counterclockwise Jordan curve. -/
@[expose] noncomputable def leftTrace (D : CrosscutData) : Set ℂ :=
  D.leftLoop '' uIcc 0 4

/-- The open connected right pocket bounded by `D.rightTrace`. -/
@[expose] noncomputable def rightPocket (D : CrosscutData) : Set ℂ :=
  TauCeti.filledHull D.rightTrace \ D.rightTrace

theorem chain_isCurveChain (D : CrosscutData) : IsCurveChain D.chain := by
  rw [isCurveChain_iff]
  intro k hk
  have hk2 : k < 2 := by simp [chain] at hk; omega
  interval_cases k
  · simp [chain, D.hπ₁_0]
  · simp [chain, D.hπ₂_0]

theorem ac_crosscut (D : CrosscutData) : AbsolutelyContinuousOnInterval D.crosscut 0 3 := by
  simpa [crosscut, chain] using ac_concatCurve D.chain_isCurveChain

theorem crosscut_zero (D : CrosscutData) : D.crosscut 0 = circleMap 0 D.R D.φ₁ := by
  rw [crosscut, concatCurve_zero (by simp [chain])]
  simp [chain, D.hπ₁_1]

theorem crosscut_three (D : CrosscutData) : D.crosscut 3 = circleMap 0 D.R D.φ₂ := by
  have hlen : (D.chain.length : ℝ) = 3 := by simp [chain]
  rw [crosscut, ← hlen, concatCurve_length D.chain_isCurveChain (by simp [chain])]
  simp [chain, D.hπ₂_1]

theorem crosscut_apply_first (D : CrosscutData) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    D.crosscut s = D.π₁.gamma (1 - s) := by
  have h := concatCurve_apply_of_mem_Icc D.chain_isCurveChain (j := 0) (by simp [chain])
    (by simpa using hs)
  simpa [crosscut, chain] using h

theorem crosscut_apply_mid (D : CrosscutData) {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    D.crosscut s = D.α.gamma (AffineMap.lineMap D.t₁ D.t₂ (s - 1)) := by
  have h := concatCurve_apply_of_mem_Icc D.chain_isCurveChain (j := 1) (by simp [chain])
    (by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hs)
  simpa [crosscut, chain] using h

theorem crosscut_apply_last (D : CrosscutData) {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) 3) :
    D.crosscut s = D.π₂.gamma (s - 2) := by
  have h := concatCurve_apply_of_mem_Icc D.chain_isCurveChain (j := 2) (by simp [chain])
    (by simpa [show (2 : ℝ) + 1 = 3 by norm_num] using hs)
  simpa [crosscut, chain] using h

theorem image_crosscut (D : CrosscutData) :
    D.crosscut '' Set.Icc 0 3 = D.π₁.toSet ∪ (D.α.gamma '' Set.Icc D.t₁ D.t₂) ∪ D.π₂.toSet := by
  have hlen : (D.chain.length : ℝ) = 3 := by simp [chain]
  rw [← Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3), ← hlen, crosscut,
    image_concatCurve D.chain_isCurveChain (by simp [chain])]
  ext z
  simp only [chain, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
  constructor
  · rintro ⟨c, (rfl | rfl | rfl), hz⟩
    · exact Or.inl (Or.inl (by simpa using hz))
    · exact Or.inl (Or.inr (by simpa [PlanarCurve.subarc_toSet] using hz))
    · exact Or.inr hz
  · rintro ((hz | hz) | hz)
    · exact ⟨D.π₁.reverse, Or.inl rfl, by simpa using hz⟩
    · exact ⟨D.α.subarc D.ht₁_pos.le D.ht₁₂ D.ht₂_lt.le, Or.inr (Or.inl rfl),
        by simpa [PlanarCurve.subarc_toSet] using hz⟩
    · exact ⟨D.π₂, Or.inr (Or.inr rfl), hz⟩

theorem crosscut_mem_ball (D : CrosscutData) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 3) :
    D.crosscut s ∈ Metric.ball (0 : ℂ) D.R := by
  by_cases h1 : s ≤ 1
  · rw [D.crosscut_apply_first ⟨hs.1.le, h1⟩]
    exact D.hπ₁_ball (1 - s) ⟨by linarith, by linarith [hs.1]⟩
  · push Not at h1
    by_cases h2 : s ≤ 2
    · rw [D.crosscut_apply_mid ⟨h1.le, h2⟩]
      apply D.hα_ball
      rw [PlanarCurve.toSet_eq]
      refine ⟨AffineMap.lineMap D.t₁ D.t₂ (s - 1), ?_, rfl⟩
      rw [AffineMap.lineMap_apply_ring']
      exact ⟨by nlinarith [D.ht₁_pos, D.ht₁₂], by nlinarith [D.ht₂_lt, D.ht₁₂]⟩
    · push Not at h2
      rw [D.crosscut_apply_last ⟨h2.le, hs.2.le⟩]
      exact D.hπ₂_ball (s - 2) ⟨by linarith, by linarith [hs.2]⟩

theorem injOn_crosscut (D : CrosscutData) : Set.InjOn D.crosscut (Set.Icc (0 : ℝ) 3) := by
  have hdisj : ∀ a (ha : a < D.chain.length), ∀ b (hb : b < D.chain.length), a ≠ b →
      Disjoint (D.chain[a]'ha).openInterior (D.chain[b]'hb).toSet := by
    intro a ha b hb hab
    have ha3 : a < 3 := by simp [chain] at ha; omega
    have hb3 : b < 3 := by simp [chain] at hb; omega
    interval_cases a <;> interval_cases b
    · exact absurd rfl hab
    · simp only [chain, List.getElem_cons_zero, List.getElem_cons_succ,
        PlanarCurve.reverse_openInterior, PlanarCurve.subarc_toSet]
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have hα : z ∈ D.α.toSet := by
        obtain ⟨t, ht, rfl⟩ := hz2
        exact D.α.toSet_eq ▸ ⟨t, ⟨D.ht₁_pos.le.trans ht.1, ht.2.trans D.ht₂_lt.le⟩, rfl⟩
      have hzeq : z = D.α.gamma D.t₁ :=
        D.hπ₁_inter ⟨D.π₁.openInterior_subset_toSet hz1, hα⟩
      exact D.π₁.start_notMem_openInterior (D.hπ₁_0 ▸ hzeq ▸ hz1)
    · simp only [chain, List.getElem_cons_zero, List.getElem_cons_succ,
        PlanarCurve.reverse_openInterior]
      exact D.hπ_disj.mono_left D.π₁.openInterior_subset_toSet
    · simp only [chain, List.getElem_cons_zero, List.getElem_cons_succ,
        PlanarCurve.reverse_toSet, PlanarCurve.subarc_openInterior]
      rw [Set.disjoint_left]
      intro z hz1 hz2
      obtain ⟨t, ht, rfl⟩ := hz1
      have hα : D.α.gamma t ∈ D.α.toSet :=
        D.α.toSet_eq ▸ ⟨t, ⟨D.ht₁_pos.le.trans ht.1.le, ht.2.le.trans D.ht₂_lt.le⟩, rfl⟩
      have hzeq : D.α.gamma t = D.α.gamma D.t₁ := D.hπ₁_inter ⟨hz2, hα⟩
      have hteq : t = D.t₁ := D.α.inj ⟨D.ht₁_pos.le.trans ht.1.le, ht.2.le.trans D.ht₂_lt.le⟩
        ⟨D.ht₁_pos.le, (D.ht₁₂.trans D.ht₂_lt).le⟩ hzeq
      linarith [ht.1]
    · exact absurd rfl hab
    · simp only [chain, List.getElem_cons_succ, List.getElem_cons_zero,
        PlanarCurve.subarc_openInterior]
      rw [Set.disjoint_left]
      intro z hz1 hz2
      obtain ⟨t, ht, rfl⟩ := hz1
      have hα : D.α.gamma t ∈ D.α.toSet :=
        D.α.toSet_eq ▸ ⟨t, ⟨D.ht₁_pos.le.trans ht.1.le, ht.2.le.trans D.ht₂_lt.le⟩, rfl⟩
      have hzeq : D.α.gamma t = D.α.gamma D.t₂ := D.hπ₂_inter ⟨hz2, hα⟩
      have hteq : t = D.t₂ := D.α.inj ⟨D.ht₁_pos.le.trans ht.1.le, ht.2.le.trans D.ht₂_lt.le⟩
        ⟨(D.ht₁_pos.trans D.ht₁₂).le, D.ht₂_lt.le⟩ hzeq
      linarith [ht.2]
    · simp only [chain, List.getElem_cons_zero, List.getElem_cons_succ, PlanarCurve.reverse_toSet]
      exact D.hπ_disj.symm.mono_left D.π₂.openInterior_subset_toSet
    · simp only [chain, List.getElem_cons_succ, List.getElem_cons_zero, PlanarCurve.subarc_toSet]
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have hα : z ∈ D.α.toSet := by
        obtain ⟨t, ht, rfl⟩ := hz2
        exact D.α.toSet_eq ▸ ⟨t, ⟨D.ht₁_pos.le.trans ht.1, ht.2.trans D.ht₂_lt.le⟩, rfl⟩
      have hzeq : z = D.α.gamma D.t₂ :=
        D.hπ₂_inter ⟨D.π₂.openInterior_subset_toSet hz1, hα⟩
      exact D.π₂.start_notMem_openInterior (D.hπ₂_0 ▸ hzeq ▸ hz1)
    · exact absurd rfl hab
  have hnd : (D.chain.map fun c ↦ c.gamma 0).Nodup := by
    simp only [chain, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true, PlanarCurve.reverse_gamma,
      sub_zero, PlanarCurve.subarc_gamma, AffineMap.lineMap_apply_zero, D.hπ₁_1, D.hπ₂_0]
    refine ⟨?_, ?_, not_false⟩
    · rintro (heq | heq)
      · exact circleMap_notMem_ball 0 D.R D.φ₁
          (heq ▸ D.hα_ball (D.α.toSet_eq ▸ ⟨D.t₁,
            ⟨D.ht₁_pos.le, (D.ht₁₂.trans D.ht₂_lt).le⟩, rfl⟩))
      · exact circleMap_notMem_ball 0 D.R D.φ₁
          (heq ▸ D.hα_ball (D.α.toSet_eq ▸ ⟨D.t₂,
            ⟨(D.ht₁_pos.trans D.ht₁₂).le, D.ht₂_lt.le⟩, rfl⟩))
    · intro heq
      have := D.α.inj ⟨D.ht₁_pos.le, (D.ht₁₂.trans D.ht₂_lt).le⟩
        ⟨(D.ht₁_pos.trans D.ht₁₂).le, D.ht₂_lt.le⟩ heq
      linarith [D.ht₁₂]
  have hico := injOn_concatCurve D.chain_isCurveChain hnd hdisj
  have hlen : (D.chain.length : ℝ) = 3 := by simp [chain]
  rw [hlen] at hico
  intro s hs t ht heq
  rcases eq_or_lt_of_le hs.2 with rfl | hslt <;> rcases eq_or_lt_of_le ht.2 with rfl | htlt
  · rfl
  · exfalso
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · have heq' : circleMap 0 D.R D.φ₂ = circleMap 0 D.R D.φ₁ := by
        rw [← D.crosscut_three, ← D.crosscut_zero, heq]
      exact Set.disjoint_left.mp D.hπ_disj (D.hπ₁_1 ▸ PlanarCurve.end_mem_toSet D.π₁)
        (heq' ▸ D.hπ₂_1 ▸ PlanarCurve.end_mem_toSet D.π₂)
    · exact circleMap_notMem_ball 0 D.R D.φ₂
        (D.crosscut_three ▸ heq ▸ D.crosscut_mem_ball ⟨htpos, htlt⟩)
  · exfalso
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · have heq' : circleMap 0 D.R D.φ₁ = circleMap 0 D.R D.φ₂ := by
        rw [← D.crosscut_zero, ← D.crosscut_three, heq]
      exact Set.disjoint_left.mp D.hπ_disj (D.hπ₁_1 ▸ PlanarCurve.end_mem_toSet D.π₁)
        (heq'.symm ▸ D.hπ₂_1 ▸ PlanarCurve.end_mem_toSet D.π₂)
    · exact circleMap_notMem_ball 0 D.R D.φ₂
        (D.crosscut_three ▸ heq.symm ▸ D.crosscut_mem_ball ⟨hspos, hslt⟩)
  · exact hico ⟨hs.1, hslt⟩ ⟨ht.1, htlt⟩ heq

theorem ac_rightLoop (D : CrosscutData) : AbsolutelyContinuousOnInterval D.rightLoop 0 4 := by
  simpa [rightLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
    D.ac_crosscut.arcLoop (β := D.φ₁) (by norm_num) D.crosscut_three

theorem rightLoop_closed (D : CrosscutData) : D.rightLoop 0 = D.rightLoop 4 := by
  simpa [rightLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
    arcLoop_eq_arcLoop_add_one (c := D.crosscut) (a := 0) (b := 3) (z₀ := 0) (r := D.R)
      (α := D.φ₂) (β := D.φ₁) (by norm_num) D.crosscut_zero

theorem injOn_rightLoop (D : CrosscutData) : Set.InjOn D.rightLoop (Set.Ico (0 : ℝ) 4) := by
  have habs : |D.φ₁ - D.φ₂| < 2 * Real.pi := by
    rw [abs_of_neg (by linarith [D.hφ₁₂])]; linarith [D.hφ_span]
  simpa [rightLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
    injOn_arcLoop (by norm_num : (0 : ℝ) < 3) D.injOn_crosscut (fun _ hs ↦ D.crosscut_mem_ball hs)
      D.crosscut_zero D.crosscut_three habs

theorem jordanSign_rightLoop (D : CrosscutData) : jordanSign D.rightLoop 0 4 = -1 := by
  simpa [rightLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
    jordanSign_arcLoop_eq_neg_one (by norm_num : (0 : ℝ) < 3) D.ac_crosscut D.injOn_crosscut
      (fun _ hs ↦ D.crosscut_mem_ball hs) D.crosscut_zero D.crosscut_three D.hφ₁₂ D.hφ_span

theorem isJordanCurve_rightTrace (D : CrosscutData) : TauCeti.IsJordanCurve D.rightTrace := by
  have habs : |D.φ₁ - D.φ₂| < 2 * Real.pi := by
    rw [abs_of_neg (by linarith [D.hφ₁₂])]; linarith [D.hφ_span]
  have hcont : ContinuousOn D.crosscut (Set.Icc 0 3) := by
    have h := D.ac_crosscut.continuousOn
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at h
  simpa [rightTrace, rightLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
    isJordanCurve_image_arcLoop (by norm_num : (0 : ℝ) < 3) hcont D.injOn_crosscut
      (fun _ hs ↦ D.crosscut_mem_ball hs) D.crosscut_zero D.crosscut_three habs

theorem isOpen_rightPocket (D : CrosscutData) : IsOpen D.rightPocket :=
  D.isJordanCurve_rightTrace.isClosed.isOpen_filledHull_sdiff

theorem isConnected_rightPocket (D : CrosscutData) : IsConnected D.rightPocket :=
  D.isJordanCurve_rightTrace.isConnected_filledHull_sdiff

theorem rightTrace_eq (D : CrosscutData) :
    D.rightTrace = D.crosscut '' Set.Icc 0 3 ∪ circleMap 0 D.R '' uIcc D.φ₂ D.φ₁ := by
  simpa [rightTrace, rightLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
    image_arcLoop (c := D.crosscut) (a := 0) (b := 3) (z₀ := 0) (r := D.R)
      (α := D.φ₂) (β := D.φ₁) (by norm_num) D.crosscut_three

theorem leftTrace_eq (D : CrosscutData) :
    D.leftTrace =
      D.crosscut '' Set.Icc 0 3 ∪ circleMap 0 D.R '' uIcc D.φ₂ (D.φ₁ + 2 * Real.pi) := by
  simpa [leftTrace, leftLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
    image_arcLoop (c := D.crosscut) (a := 0) (b := 3) (z₀ := 0) (r := D.R)
      (α := D.φ₂) (β := D.φ₁ + 2 * Real.pi) (by norm_num) D.crosscut_three

theorem rightPocket_subset_ball (D : CrosscutData) :
    D.rightPocket ⊆ Metric.ball (0 : ℂ) D.R := by
  have habs : |D.φ₁ - D.φ₂| < 2 * Real.pi := by
    rw [abs_of_neg (by linarith [D.hφ₁₂])]; linarith [D.hφ_span]
  have hcont : ContinuousOn D.crosscut (Set.Icc 0 3) := by
    have h := D.ac_crosscut.continuousOn
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at h
  intro z hz
  have h := (mem_filledHull_sdiff_image_arcLoop_iff (by norm_num : (0 : ℝ) < 3) hcont
    D.injOn_crosscut (fun _ hs ↦ D.crosscut_mem_ball hs) D.crosscut_zero D.crosscut_three habs).mp
    (by simpa [rightPocket, rightTrace, rightLoop, show (3 : ℝ) + 1 = 4 by norm_num] using hz)
  exact h.1.1

theorem mem_rightPocket_iff_notMem_leftLoop (D : CrosscutData) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) D.R) (hzc : z ∉ D.crosscut '' Set.Icc 0 3) :
    z ∈ D.rightPocket ↔ z ∉ TauCeti.filledHull D.leftTrace := by
  have ha' : D.crosscut 0 = circleMap 0 D.R (D.φ₁ + 2 * Real.pi) := by
    rw [periodic_circleMap, D.crosscut_zero]
  have hmem := mem_filledHull_arcLoop_iff_notMem (by norm_num : (0 : ℝ) < 3) D.ac_crosscut
    D.injOn_crosscut (fun _ hs ↦ D.crosscut_mem_ball hs) ha' D.crosscut_three
    (by linarith [D.hφ_span]) (by linarith [D.hφ₁₂]) hz hzc
  simp only [add_sub_cancel_right] at hmem
  have hnot_rt : z ∉ D.rightTrace := by
    rw [D.rightTrace_eq]
    rintro (h | ⟨θ, -, rfl⟩)
    · exact hzc h
    · exact circleMap_notMem_ball 0 D.R θ hz
  rw [rightPocket, Set.mem_sdiff, and_iff_left hnot_rt]
  have hlt :
      D.leftTrace = arcLoop D.crosscut 3 0 D.R D.φ₂ (D.φ₁ + 2 * Real.pi) '' uIcc 0 (3 + 1) := by
    simp [leftTrace, leftLoop, show (3 : ℝ) + 1 = 4 by norm_num]
  have hrt : D.rightTrace = arcLoop D.crosscut 3 0 D.R D.φ₂ D.φ₁ '' uIcc 0 (3 + 1) := by
    simp [rightTrace, rightLoop, show (3 : ℝ) + 1 = 4 by norm_num]
  rw [hlt, hrt]
  exact hmem.not_left.symm

/-- Derivative of `D.rightLoop` at an interior regular point `t ∈ (t₁, t₂)` of `α`. -/
theorem hasDerivAt_rightLoop_of_mem_Ioo (D : CrosscutData) {t : ℝ} (ht : t ∈ Set.Ioo D.t₁ D.t₂)
    {v : ℂ} (hd : HasDerivAt D.α.gamma v t) :
    let s₀ : ℝ := 1 + (t - D.t₁) / (D.t₂ - D.t₁)
    s₀ ∈ Set.Ioo (1 : ℝ) 2 ∧ D.rightLoop s₀ = D.α.gamma t ∧
    HasDerivAt D.rightLoop ((D.t₂ - D.t₁) • v) s₀ := by
  intro s₀
  have hpos : 0 < D.t₂ - D.t₁ := sub_pos.mpr D.ht₁₂
  have hu : (t - D.t₁) / (D.t₂ - D.t₁) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr ht.1) hpos, (div_lt_one hpos).mpr (by linarith [ht.2])⟩
  have hs₀ : s₀ ∈ Set.Ioo (1 : ℝ) 2 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hval : D.rightLoop s₀ = D.α.gamma t := by
    rw [rightLoop, arcLoop_of_le (by linarith [hs₀.2]), D.crosscut_apply_mid ⟨hs₀.1.le, hs₀.2.le⟩]
    simp only [s₀, add_sub_cancel_left, AffineMap.lineMap_apply_ring']
    rw [div_mul_cancel₀ _ hpos.ne']; ring_nf
  refine ⟨hs₀, hval, ?_⟩
  have hev : D.rightLoop =ᶠ[𝓝 s₀] fun s ↦ D.α.gamma (AffineMap.lineMap D.t₁ D.t₂ (s - 1)) := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
    rw [rightLoop, arcLoop_of_le (by linarith [hs.2]), D.crosscut_apply_mid ⟨hs.1.le, hs.2.le⟩]
  have haff : HasDerivAt (fun s : ℝ ↦ AffineMap.lineMap D.t₁ D.t₂ (s - 1)) (D.t₂ - D.t₁) s₀ := by
    have heq : (fun s : ℝ ↦ AffineMap.lineMap D.t₁ D.t₂ (s - 1)) =
        fun s ↦ D.t₁ + (D.t₂ - D.t₁) * (s - 1) := by
      ext s; simp only [AffineMap.lineMap_apply_ring']; ring
    rw [heq]
    simpa using ((hasDerivAt_id s₀).sub_const 1).const_mul (D.t₂ - D.t₁) |>.const_add D.t₁
  have hline_s₀ : AffineMap.lineMap D.t₁ D.t₂ (s₀ - 1) = t := by
    simp only [s₀, add_sub_cancel_left, AffineMap.lineMap_apply_ring']
    rw [div_mul_cancel₀ _ hpos.ne']; ring
  exact ((hline_s₀ ▸ hd).scomp s₀ haff).congr_of_eventuallyEq hev

/-- At any interior regular point `t ∈ (t₁, t₂)` of `α`, the right normal enters `D.rightPocket`
and the left normal enters `(filledHull D.rightTrace)ᶜ`. -/
theorem rightNormal_eventually_mem_rightPocket (D : CrosscutData) {t : ℝ}
    (ht : t ∈ Set.Ioo D.t₁ D.t₂) {v : ℂ} (hv : v ≠ 0) (hd : HasDerivAt D.α.gamma v t) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      D.α.gamma t - h • (Complex.I * v) ∈ D.rightPocket ∧
      D.α.gamma t + h • (Complex.I * v) ∉ TauCeti.filledHull D.rightTrace := by
  have hpos : 0 < D.t₂ - D.t₁ := sub_pos.mpr D.ht₁₂
  obtain ⟨hs₀, hval, hder⟩ := D.hasDerivAt_rightLoop_of_mem_Ioo ht hd
  have hev := D.ac_rightLoop.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt
    D.rightLoop_closed D.injOn_rightLoop ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩ hder
    (smul_ne_zero hpos.ne' hv)
  rw [D.jordanSign_rightLoop, hval] at hev
  have htend : Tendsto (fun h : ℝ ↦ h / (D.t₂ - D.t₁)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun h : ℝ ↦ h / (D.t₂ - D.t₁)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_pos hh hpos
  filter_upwards [htend.eventually hev] with h ⟨hin, hout⟩
  have hsmul : (h / (D.t₂ - D.t₁)) • (Complex.I * ((D.t₂ - D.t₁) • v)) = h • (Complex.I * v) := by
    rw [mul_smul_comm, smul_smul, div_mul_cancel₀ _ hpos.ne']
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, hsmul] at hin hout
  exact ⟨hin, hout⟩

/-- Transverse side classification along `α(t₁, t₂)` into or out of `D.rightPocket`. -/
theorem transverse_mem_rightPocket (D : CrosscutData) {t : ℝ} (ht : t ∈ Set.Ioo D.t₁ D.t₂)
    {v w : ℂ} (hd : HasDerivAt D.α.gamma v t) {p : ℝ → ℂ} (hp0 : p 0 = D.α.gamma t)
    (hp : HasDerivWithinAt p w (Set.Ici 0) 0) (hw : (conj v * w).im < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, p s ∈ D.rightPocket := by
  have hpos : 0 < D.t₂ - D.t₁ := sub_pos.mpr D.ht₁₂
  obtain ⟨hs₀, hval, hder⟩ := D.hasDerivAt_rightLoop_of_mem_Ioo ht hd
  have hsign : 0 < (jordanSign D.rightLoop 0 4 : ℝ) * (conj ((D.t₂ - D.t₁) • v) * w).im := by
    rw [D.jordanSign_rightLoop]
    have hconj : conj ((D.t₂ - D.t₁) • v) * w = (D.t₂ - D.t₁) • (conj v * w) := by
      simp [Complex.real_smul, mul_assoc]
    rw [hconj, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    push_cast
    nlinarith
  exact D.ac_rightLoop.eventually_mem_filledHull_sdiff_of_hasDerivAt D.rightLoop_closed
    D.injOn_rightLoop ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩ hder (hp0.trans hval.symm) hp hsign

/-- Transverse side classification along `α(t₁, t₂)` entering `(filledHull D.rightTrace)ᶜ`. -/
theorem transverse_notMem_rightPocket (D : CrosscutData) {t : ℝ} (ht : t ∈ Set.Ioo D.t₁ D.t₂)
    {v w : ℂ} (hd : HasDerivAt D.α.gamma v t) {p : ℝ → ℂ} (hp0 : p 0 = D.α.gamma t)
    (hp : HasDerivWithinAt p w (Set.Ici 0) 0) (hw : 0 < (conj v * w).im) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, p s ∉ TauCeti.filledHull D.rightTrace := by
  have hpos : 0 < D.t₂ - D.t₁ := sub_pos.mpr D.ht₁₂
  obtain ⟨hs₀, hval, hder⟩ := D.hasDerivAt_rightLoop_of_mem_Ioo ht hd
  have hsign : (jordanSign D.rightLoop 0 4 : ℝ) * (conj ((D.t₂ - D.t₁) • v) * w).im < 0 := by
    rw [D.jordanSign_rightLoop]
    have hconj : conj ((D.t₂ - D.t₁) • v) * w = (D.t₂ - D.t₁) • (conj v * w) := by
      simp [Complex.real_smul, mul_assoc]
    rw [hconj, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    push_cast
    nlinarith
  exact D.ac_rightLoop.eventually_notMem_filledHull_of_hasDerivAt D.rightLoop_closed
    D.injOn_rightLoop ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩ hder (hp0.trans hval.symm) hp hsign

/-- Inward radial points just inside the open circle arc `(φ₁, φ₂)` lie in `D.rightPocket`. -/
theorem inward_circle_eventually_mem_rightPocket (D : CrosscutData) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo D.φ₁ D.φ₂) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, circleMap 0 (D.R - h) ψ ∈ D.rightPocket := by
  have hspan : 0 < D.φ₂ - D.φ₁ := sub_pos.mpr D.hφ₁₂
  let s₀ : ℝ := 3 + (D.φ₂ - ψ) / (D.φ₂ - D.φ₁)
  have hs₀ : s₀ ∈ Set.Ioo (3 : ℝ) 4 := by
    refine ⟨by linarith [div_pos (sub_pos.mpr hψ.2) hspan], ?_⟩
    have : (D.φ₂ - ψ) / (D.φ₂ - D.φ₁) < 1 := (div_lt_one hspan).mpr (by linarith [hψ.1])
    linarith
  have hang : D.φ₂ + (s₀ - 3) * (D.φ₁ - D.φ₂) = ψ := by
    dsimp only [s₀]
    have h1 : (D.φ₂ - ψ) / (D.φ₂ - D.φ₁) * (D.φ₁ - D.φ₂) = -(D.φ₂ - ψ) := by
      have : D.φ₁ - D.φ₂ = -(D.φ₂ - D.φ₁) := by ring
      rw [this, mul_neg, div_mul_cancel₀ _ hspan.ne']
    linarith
  have hval : D.rightLoop s₀ = circleMap 0 D.R ψ := by
    rw [rightLoop, arcLoop_of_lt hs₀.1, hang]
  have hder : HasDerivAt D.rightLoop ((D.φ₁ - D.φ₂) • (circleMap 0 D.R ψ * Complex.I)) s₀ := by
    simpa [rightLoop, hang] using
      hasDerivAt_arcLoop_of_gt (c := D.crosscut) (b := 3) (z₀ := 0) (r := D.R)
        (α := D.φ₂) (β := D.φ₁) hs₀.1
  have hv_ne : (D.φ₁ - D.φ₂) • (circleMap 0 D.R ψ * Complex.I) ≠ 0 := by
    refine smul_ne_zero (by linarith) (mul_ne_zero ?_ Complex.I_ne_zero)
    rw [circleMap, zero_add]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr D.hR.ne') (Complex.exp_ne_zero _)
  have hev := D.ac_rightLoop.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt
    D.rightLoop_closed D.injOn_rightLoop ⟨by linarith [hs₀.1], hs₀.2⟩ hder hv_ne
  rw [D.jordanSign_rightLoop, hval] at hev
  have hscale : 0 < (D.φ₂ - D.φ₁) * D.R := mul_pos hspan D.hR
  have htend : Tendsto (fun h : ℝ ↦ h / ((D.φ₂ - D.φ₁) * D.R)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun h : ℝ ↦ h / ((D.φ₂ - D.φ₁) * D.R)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_pos hh hscale
  filter_upwards [htend.eventually hev] with h ⟨hin, _⟩
  have hpt : circleMap 0 D.R ψ +
      (h / ((D.φ₂ - D.φ₁) * D.R)) •
        (((-1 : ℤ) : ℝ) • (Complex.I * ((D.φ₁ - D.φ₂) • (circleMap 0 D.R ψ * Complex.I)))) =
      circleMap 0 (D.R - h) ψ := by
    simp only [circleMap, zero_add, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
      Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul]
    have hD : ((D.φ₂ - D.φ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspan.ne'
    have hRne : (D.R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.hR.ne'
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hrearr :
        Complex.I * ((↑D.φ₁ - ↑D.φ₂) * (↑D.R * Complex.exp (↑ψ * Complex.I) * Complex.I)) =
        (Complex.I * Complex.I) * ((↑D.φ₁ - ↑D.φ₂) * ↑D.R * Complex.exp (↑ψ * Complex.I)) := by
      ring
    rw [hrearr, hI2]
    push_cast at hD ⊢
    field_simp [hD, hRne]
    ring
  rwa [hpt] at hin

/-- A feeler avoiding the crosscut and landing in the open circle arc `(φ₁, φ₂)` stays entirely
inside `D.rightPocket` on `[0, 1)`. -/
theorem feeler_mem_rightPocket_of_angle_mem (D : CrosscutData) {π : PlanarCurve} {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo D.φ₁ D.φ₂) (hπ1 : π.gamma 1 = circleMap 0 D.R ψ)
    (hπ_ball : ∀ t ∈ Set.Ico (0 : ℝ) 1, π.gamma t ∈ Metric.ball (0 : ℂ) D.R)
    (hπ_disj : Disjoint π.toSet (D.crosscut '' Set.Icc 0 3)) :
    ∀ t ∈ Set.Ico (0 : ℝ) 1, π.gamma t ∈ D.rightPocket := by
  have hw_not_left : circleMap 0 D.R ψ ∉ D.leftTrace := by
    rw [D.leftTrace_eq]
    rintro (h | ⟨θ, hθ, heq⟩)
    · exact Set.disjoint_left.mp hπ_disj (hπ1 ▸ PlanarCurve.end_mem_toSet π) h
    · rw [Set.uIcc_of_le (by linarith [D.hφ_span])] at hθ
      have hsub : ψ + 2 * Real.pi ∈ Set.Ico D.φ₂ (D.φ₂ + 2 * Real.pi) :=
        ⟨by linarith [hψ.1, D.hφ_span], by linarith [hψ.2]⟩
      have hθ_ico : θ ∈ Set.Ico D.φ₂ (D.φ₂ + 2 * Real.pi) :=
        ⟨hθ.1, by linarith [hθ.2, D.hφ₁₂]⟩
      have heq' : circleMap 0 D.R θ = circleMap 0 D.R (ψ + 2 * Real.pi) := by
        rw [periodic_circleMap]; exact heq
      have := injOn_circleMap_of_abs_sub_le' D.hR.ne' (by linarith :
        D.φ₂ + 2 * Real.pi - D.φ₂ ≤ 2 * Real.pi) hθ_ico hsub heq'
      linarith [hψ.1, hθ.2]
  have hw_not_hull : circleMap 0 D.R ψ ∉ TauCeti.filledHull D.leftTrace := by
    have hsub_cb : TauCeti.filledHull D.leftTrace ⊆ Metric.closedBall (0 : ℂ) D.R := by
      have ha' : D.crosscut 0 = circleMap 0 D.R (D.φ₁ + 2 * Real.pi) := by
        rw [periodic_circleMap, D.crosscut_zero]
      simpa [leftTrace, leftLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
        filledHull_image_arcLoop_subset_closedBall (by norm_num : (0 : ℝ) ≤ 3)
          (fun _ hs ↦ D.crosscut_mem_ball hs) D.hR.le ha' D.crosscut_three
    have hopen_compl : IsOpen D.leftTraceᶜ := by
      have hcont : ContinuousOn D.leftLoop (uIcc 0 4) := by
        simpa [leftLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
          (D.ac_crosscut.arcLoop (β := D.φ₁ + 2 * Real.pi) (by norm_num)
            D.crosscut_three).continuousOn
      exact (isCompact_uIcc.image_of_continuousOn hcont).isClosed.isOpen_compl
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_compl _ hw_not_left
    let z_out : ℂ := circleMap 0 (D.R + r / 2) ψ
    have hz_ball : z_out ∈ Metric.ball (circleMap 0 D.R ψ) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : z_out - circleMap 0 D.R ψ = ((r / 2 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I) := by
        simp only [z_out, circleMap, zero_add, Complex.ofReal_add]; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    have hz_out_hull : z_out ∉ TauCeti.filledHull D.leftTrace := fun h ↦ by
      have hcb := Metric.mem_closedBall.mp (hsub_cb h)
      rw [dist_zero_right] at hcb
      have hnorm : ‖z_out‖ = D.R + r / 2 := by
        simp only [z_out, circleMap, zero_add, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [D.hR, hr_pos] : 0 ≤ D.R + r / 2),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    have hconn := (convex_ball (circleMap 0 D.R ψ) r).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hr_pos) hr_sub hz_ball
    exact mt (mem_filledHull_iff_of_mem_connectedComponentIn hconn).mpr hz_out_hull
  have hopen_out : IsOpen (TauCeti.filledHull D.leftTrace)ᶜ := by
    have hcont : ContinuousOn D.leftLoop (uIcc 0 4) := by
      simpa [leftLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
        (D.ac_crosscut.arcLoop (β := D.φ₁ + 2 * Real.pi) (by norm_num)
          D.crosscut_three).continuousOn
    exact (isCompact_uIcc.image_of_continuousOn hcont).isClosed.isClosed_filledHull.isOpen_compl
  have hπ_cont : ContinuousOn π.gamma (Set.Icc (0 : ℝ) 1) := by
    have h := π.ac.continuousOn; rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at h
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hπ_cont 1 ⟨zero_le_one, le_rfl⟩ (hopen_out.mem_nhds (hπ1.symm ▸ hw_not_hull)))
  let t₀ : ℝ := max 0 (1 - δ / 2)
  have ht₀_ico : t₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
  have ht₀_out : π.gamma t₀ ∉ TauCeti.filledHull D.leftTrace := by
    refine hδ_sub ⟨?_, ⟨ht₀_ico.1, ht₀_ico.2.le⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht₀_ico.2])]
    linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
  have ht₀_in : π.gamma t₀ ∈ D.rightPocket :=
    (D.mem_rightPocket_iff_notMem_leftLoop (hπ_ball t₀ ht₀_ico) (fun h ↦
      Set.disjoint_left.mp hπ_disj (π.toSet_eq ▸ ⟨t₀, ⟨ht₀_ico.1, ht₀_ico.2.le⟩, rfl⟩) h)).mpr
      ht₀_out
  have himg_disj : π.gamma '' Set.Ico (0 : ℝ) 1 ⊆ D.rightTraceᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hrt
    rw [D.rightTrace_eq] at hrt
    rcases hrt with h | ⟨θ, -, heq⟩
    · exact Set.disjoint_left.mp hπ_disj (π.toSet_eq ▸ ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩) h
    · exact circleMap_notMem_ball 0 D.R θ (heq ▸ hπ_ball s hs)
  have himg_preconn : IsPreconnected (π.gamma '' Set.Ico (0 : ℝ) 1) :=
    isPreconnected_Ico.image π.gamma (hπ_cont.mono Set.Ico_subset_Icc_self)
  intro t ht
  have hmem := himg_preconn.subset_connectedComponentIn ⟨t₀, ht₀_ico, rfl⟩ himg_disj ⟨t, ht, rfl⟩
  exact ⟨(mem_filledHull_iff_of_mem_connectedComponentIn hmem).mpr ht₀_in.1,
    himg_disj ⟨t, ht, rfl⟩⟩

/-- A feeler avoiding the crosscut and landing in the complementary circle arc `(φ₂, φ₁ + 2π)`
stays entirely outside `TauCeti.filledHull D.rightTrace` on `[0, 1)`. -/
theorem feeler_notMem_filledHull_of_angle_mem (D : CrosscutData) {π : PlanarCurve} {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo D.φ₂ (D.φ₁ + 2 * Real.pi)) (hπ1 : π.gamma 1 = circleMap 0 D.R ψ)
    (hπ_ball : ∀ t ∈ Set.Ico (0 : ℝ) 1, π.gamma t ∈ Metric.ball (0 : ℂ) D.R)
    (hπ_disj : Disjoint π.toSet (D.crosscut '' Set.Icc 0 3)) :
    ∀ t ∈ Set.Ico (0 : ℝ) 1, π.gamma t ∉ TauCeti.filledHull D.rightTrace := by
  have hw_not_right : circleMap 0 D.R ψ ∉ D.rightTrace := by
    rw [D.rightTrace_eq]
    rintro (h | ⟨θ, hθ, heq⟩)
    · exact Set.disjoint_left.mp hπ_disj (hπ1 ▸ PlanarCurve.end_mem_toSet π) h
    · rw [Set.uIcc_comm, Set.uIcc_of_le D.hφ₁₂.le] at hθ
      have hψ_ico : ψ ∈ Set.Ico D.φ₁ (D.φ₁ + 2 * Real.pi) :=
        ⟨D.hφ₁₂.trans hψ.1 |>.le, hψ.2⟩
      have hθ_ico : θ ∈ Set.Ico D.φ₁ (D.φ₁ + 2 * Real.pi) :=
        ⟨hθ.1, hθ.2.trans_lt D.hφ_span⟩
      have := injOn_circleMap_of_abs_sub_le' D.hR.ne' (by linarith :
        D.φ₁ + 2 * Real.pi - D.φ₁ ≤ 2 * Real.pi) hθ_ico hψ_ico heq
      linarith [hψ.1, hθ.2]
  have hw_not_hull : circleMap 0 D.R ψ ∉ TauCeti.filledHull D.rightTrace := by
    have hsub_cb : TauCeti.filledHull D.rightTrace ⊆ Metric.closedBall (0 : ℂ) D.R := by
      simpa [rightTrace, rightLoop, show (3 : ℝ) + 1 = 4 by norm_num] using
        filledHull_image_arcLoop_subset_closedBall (by norm_num : (0 : ℝ) ≤ 3)
          (fun _ hs ↦ D.crosscut_mem_ball hs) D.hR.le D.crosscut_zero D.crosscut_three
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
      D.isJordanCurve_rightTrace.isClosed.isOpen_compl _ hw_not_right
    let z_out : ℂ := circleMap 0 (D.R + r / 2) ψ
    have hz_ball : z_out ∈ Metric.ball (circleMap 0 D.R ψ) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : z_out - circleMap 0 D.R ψ = ((r / 2 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I) := by
        simp only [z_out, circleMap, zero_add, Complex.ofReal_add]; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    have hz_out_hull : z_out ∉ TauCeti.filledHull D.rightTrace := fun h ↦ by
      have hcb := Metric.mem_closedBall.mp (hsub_cb h)
      rw [dist_zero_right] at hcb
      have hnorm : ‖z_out‖ = D.R + r / 2 := by
        simp only [z_out, circleMap, zero_add, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [D.hR, hr_pos] : 0 ≤ D.R + r / 2),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    have hconn := (convex_ball (circleMap 0 D.R ψ) r).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hr_pos) hr_sub hz_ball
    exact mt (mem_filledHull_iff_of_mem_connectedComponentIn hconn).mpr hz_out_hull
  have hopen_out : IsOpen (TauCeti.filledHull D.rightTrace)ᶜ :=
    D.isJordanCurve_rightTrace.isClosed.isClosed_filledHull.isOpen_compl
  have hπ_cont : ContinuousOn π.gamma (Set.Icc (0 : ℝ) 1) := by
    have h := π.ac.continuousOn; rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at h
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hπ_cont 1 ⟨zero_le_one, le_rfl⟩ (hopen_out.mem_nhds (hπ1.symm ▸ hw_not_hull)))
  let t₀ : ℝ := max 0 (1 - δ / 2)
  have ht₀_ico : t₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
  have ht₀_out : π.gamma t₀ ∉ TauCeti.filledHull D.rightTrace := by
    refine hδ_sub ⟨?_, ⟨ht₀_ico.1, ht₀_ico.2.le⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht₀_ico.2])]
    linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
  have himg_disj : π.gamma '' Set.Ico (0 : ℝ) 1 ⊆ D.rightTraceᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hrt
    rw [D.rightTrace_eq] at hrt
    rcases hrt with h | ⟨θ, -, heq⟩
    · exact Set.disjoint_left.mp hπ_disj (π.toSet_eq ▸ ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩) h
    · exact circleMap_notMem_ball 0 D.R θ (heq ▸ hπ_ball s hs)
  have himg_preconn : IsPreconnected (π.gamma '' Set.Ico (0 : ℝ) 1) :=
    isPreconnected_Ico.image π.gamma (hπ_cont.mono Set.Ico_subset_Icc_self)
  intro t ht
  have hmem := himg_preconn.subset_connectedComponentIn ⟨t₀, ht₀_ico, rfl⟩ himg_disj ⟨t, ht, rfl⟩
  exact mt (mem_filledHull_iff_of_mem_connectedComponentIn hmem).mp ht₀_out


end CrosscutData

end DiskCrosscutPocket

end Papers.arxiv_2402_17322
