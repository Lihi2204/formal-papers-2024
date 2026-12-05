module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
public import PaperLib.Analysis.MetricGraph.ContourTree
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Excursion Functions, Real Trees of Circle Mappings, and Hölder Re-parametrizations

This module formalizes Section 2.1 of Gröger and Troscheit (*On continuum real trees of circle maps
and their graphs*, `arXiv:2401.08479`), connecting continuous functions on the unit circle
$\mathbb{S}^1 = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`), excursion functions on $[0, 1]$, their
associated compact real trees $\mathcal{T}(f)$ (`Metric.ContourTree`), invariance under time changes
$\tau \in \mathrm{Homeo}(\mathbb{S}^1)$, and the Hölder--$p$-variation duality under time changes.

## Main declarations

- `Papers.arxiv_2401_08479.IsExcursion`: continuous functions on $[0, 1]$ vanishing at $0$ and $1$
  and nonnegative on $[0, 1]$.
- `Papers.arxiv_2401_08479.circleExcursion`, `Papers.arxiv_2401_08479.CircleTree`,
  `Papers.arxiv_2401_08479.circleTreeProj`: canonical excursion shift
  $\widetilde{f}(t) = f(a_0 + t) - f(a_0)$ at a global minimizer $a_0 \in \mathbb{S}^1$ and the
  associated compact real tree $\mathcal{T}(f)$.
- `Papers.arxiv_2401_08479.contourTree_cyclicShift_isometry`,
  `Papers.arxiv_2401_08479.circleTree_timeChange_isometry`:
  isometric invariance of $\mathcal{T}(f)$ under cyclic shifts at zeros (hence independence of
  the chosen global minimizer) and under arbitrary time changes
  $\tau \in \mathrm{Homeo}(\mathbb{S}^1)$.
- `Papers.arxiv_2401_08479.holder_circlePVariation_invariant`: invariance of finite
  $(1/\alpha)$-variation under circle homeomorphisms for $\alpha$-Hölder maps.

## Source correspondence

- `ContinuumTreeDuals.tex` (`arXiv:2401.08479`, Section 2):
  - Excursion definition (lines 325–328): `IsExcursion`.
  - Tree pseudometric and real tree $\mathcal{T}(f)$ (lines 331–355): `circleExcursion`,
    `CircleTree`, `circleTreeProj`, `contourTree_cyclicShift_isometry`,
    `circleTree_timeChange_isometry`.
  - Proposition (`\label{thm:holdervariation}`, part (1), lines 434–463):
    `holder_circlePVariation_invariant`.

## Formalization Notes

- In `ContinuumTreeDuals.tex` lines 347–354, the shifted excursion is written
  $\widetilde{f}(x) = f(x - a) + f(a)$ for $a = \arg\min_x f(x)$. When $f(a) \ne 0$ or
  $f(-a) \ne f(a)$, this fails $\widetilde{f}(0) = 0 \le \widetilde{f}(x)$. We formalize the
  canonical excursion shift $\widetilde{f}(t) = f(a + t) - f(a)$, which satisfies
  $0 = \widetilde{f}(0) = \widetilde{f}(1) \le \widetilde{f}(t)$ on $[0, 1]$ (see
  `README.md#formalization-notes`).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 1. Excursion Functions and Circle Excursion Shifts -/

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is an **excursion function** on $[0, 1]$ if it
is continuous on $[0, 1]$, vanishes at $0$ and $1$, and is nonnegative on $[0, 1]$. -/
def IsExcursion (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x

/-- Definitional unfolding of `IsExcursion`. -/
theorem isExcursion_def (f : ℝ → ℝ) :
    IsExcursion f =
      (ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) := by
  unfold IsExcursion
  rfl

/-- Logical characterization of `IsExcursion`. -/
@[simp]
theorem isExcursion_iff {f : ℝ → ℝ} :
    IsExcursion f ↔
      ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := by
  unfold IsExcursion
  rfl

theorem IsExcursion.continuousOn {f : ℝ → ℝ} (hf : IsExcursion f) : ContinuousOn f (Icc 0 1) :=
  hf.1

theorem IsExcursion.zero_eq {f : ℝ → ℝ} (hf : IsExcursion f) : f 0 = 0 :=
  hf.2.1

theorem IsExcursion.one_eq {f : ℝ → ℝ} (hf : IsExcursion f) : f 1 = 0 :=
  hf.2.2.1

theorem IsExcursion.nonneg {f : ℝ → ℝ} (hf : IsExcursion f) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ f x :=
  hf.2.2.2 x hx

/-- Every continuous function $f \in C(\mathbb{S}^1)$ attains its global minimum on
$\mathbb{S}^1$. -/
theorem exists_global_min_circle (f : C(UnitAddCircle, ℝ)) :
    ∃ a : UnitAddCircle, ∀ x : UnitAddCircle, f a ≤ f x := by
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
  exact ⟨a, fun x ↦ ha (mem_univ x)⟩

/-- Chosen global minimizer $a_0 \in \mathbb{S}^1$ of $f \in C(\mathbb{S}^1)$. -/
noncomputable def circleMinPoint (f : C(UnitAddCircle, ℝ)) : UnitAddCircle :=
  (exists_global_min_circle f).choose

/-- Global minimality of `circleMinPoint f`. -/
theorem circleMinPoint_le (f : C(UnitAddCircle, ℝ)) (x : UnitAddCircle) :
    f (circleMinPoint f) ≤ f x :=
  (exists_global_min_circle f).choose_spec x

/-- The shifted excursion function $\widetilde{f}(t) = f(a_0 + t) - f(a_0)$ associated with a
continuous circle map $f \in C(\mathbb{S}^1)$, where $a_0 = \text{circleMinPoint } f$. -/
noncomputable def circleExcursion (f : C(UnitAddCircle, ℝ)) (t : ℝ) : ℝ :=
  f (circleMinPoint f + (t : UnitAddCircle)) - f (circleMinPoint f)

/-- Definitional unfolding of `circleExcursion`. -/
theorem circleExcursion_def (f : C(UnitAddCircle, ℝ)) (t : ℝ) :
    circleExcursion f t = f (circleMinPoint f + (t : UnitAddCircle)) - f (circleMinPoint f) := by
  unfold circleExcursion
  rfl

/-- `circleExcursion f` is continuous on $\mathbb{R}$. -/
theorem continuous_circleExcursion (f : C(UnitAddCircle, ℝ)) :
    Continuous (circleExcursion f) := by
  unfold circleExcursion
  exact (f.continuous.comp (continuous_const.add (AddCircle.continuous_mk' 1))).sub continuous_const

/-- `circleExcursion f` is $1$-periodic on $\mathbb{R}$. -/
theorem circleExcursion_periodic (f : C(UnitAddCircle, ℝ)) :
    Function.Periodic (circleExcursion f) 1 := by
  intro t
  simp only [circleExcursion_def, AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- `circleExcursion f` is an excursion function on $[0, 1]$. -/
theorem isExcursion_circleExcursion (f : C(UnitAddCircle, ℝ)) :
    IsExcursion (circleExcursion f) := by
  refine ⟨(continuous_circleExcursion f).continuousOn, ?_, ?_, ?_⟩
  · simp [circleExcursion_def]
  · simp [circleExcursion_def, AddCircle.coe_period]
  · intro x _
    exact sub_nonneg.mpr (circleMinPoint_le f _)

/-- A circle map $f \in C(\mathbb{S}^1)$ is non-constant if and only if `circleExcursion f` is
non-constant on $[0, 1]$. -/
theorem nontrivial_circleExcursion_iff (f : C(UnitAddCircle, ℝ)) :
    (∃ x y : UnitAddCircle, f x ≠ f y) ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, circleExcursion f s ≠ circleExcursion f t := by
  constructor
  · rintro ⟨x, y, hxy⟩
    obtain ⟨sx, hsx, hsx_eq⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (x - circleMinPoint f)
    obtain ⟨sy, hsy, hsy_eq⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (y - circleMinPoint f)
    refine ⟨sx, Ico_subset_Icc_self hsx, sy, Ico_subset_Icc_self hsy, ?_⟩
    intro heq
    apply hxy
    simp only [circleExcursion_def, hsx_eq, hsy_eq] at heq
    have hx_id : circleMinPoint f + (x - circleMinPoint f) = x := by abel
    have hy_id : circleMinPoint f + (y - circleMinPoint f) = y := by abel
    rw [hx_id, hy_id] at heq
    linarith
  · rintro ⟨s, _, t, _, hst⟩
    refine ⟨circleMinPoint f + (s : UnitAddCircle), circleMinPoint f + (t : UnitAddCircle), ?_⟩
    intro heq
    apply hst
    simp [circleExcursion_def, heq]

/-! ### 2. Real Tree of a Circle Map, Cyclic Shifts, and Time-Change Isometry -/

/-- The compact real rooted tree $\mathcal{T}(f)$ associated with a continuous circle mapping
$f \in C(\mathbb{S}^1)$, realized as `Metric.ContourTree` of `circleExcursion f`. -/
abbrev CircleTree (f : C(UnitAddCircle, ℝ)) : Type :=
  Metric.ContourTree (circleExcursion f) (isExcursion_circleExcursion f).continuousOn

/-- The canonical projection $\pi \colon [0, 1] \to \mathcal{T}(f)$ onto the real tree of $f$. -/
noncomputable def circleTreeProj (f : C(UnitAddCircle, ℝ)) (t : Icc (0 : ℝ) 1) : CircleTree f :=
  Metric.contourTreeMk (isExcursion_circleExcursion f).continuousOn t

/-- Definitional unfolding of `circleTreeProj`. -/
theorem circleTreeProj_def (f : C(UnitAddCircle, ℝ)) (t : Icc (0 : ℝ) 1) :
    circleTreeProj f t =
      Metric.contourTreeMk (isExcursion_circleExcursion f).continuousOn t := by
  unfold circleTreeProj
  rfl

/-- Distance formula in $\mathcal{T}(f)$:
$d(\pi(s), \pi(t)) = \widetilde{f}(s) + \widetilde{f}(t) - 2 \inf_{z \in [\min(s,t),\max(s,t)]}
\widetilde{f}(z)$. -/
theorem dist_circleTreeProj (f : C(UnitAddCircle, ℝ)) (s t : Icc (0 : ℝ) 1) :
    dist (circleTreeProj f s) (circleTreeProj f t) =
      Metric.contourDist (circleExcursion f) s.1 t.1 :=
  Metric.dist_contourTreeMk _ s t

/-- The endpoints $0$ and $1$ project to the same root point in $\mathcal{T}(f)$. -/
theorem circleTreeProj_zero_eq_one (f : C(UnitAddCircle, ℝ)) :
    circleTreeProj f ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
      circleTreeProj f ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
  rw [circleTreeProj, circleTreeProj, Metric.contourTreeMk_eq_iff, Metric.contourDist_def]
  have hex := isExcursion_circleExcursion f
  have hinf : Metric.contourInf (circleExcursion f) 0 1 = 0 := by
    refine le_antisymm ?_ ?_
    · simpa [hex.zero_eq] using Metric.contourInf_le_left hex.continuousOn
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    · refine Metric.le_contourInf fun r hr ↦ hex.nonneg ?_
      simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hr
  simp [hex.zero_eq, hex.one_eq, hinf]

/-- Cyclically shifting an excursion function $g$ by $s_0 \in [0, 1]$ with $g(s_0) = 0$. -/
noncomputable def cyclicShift (g : ℝ → ℝ) (s₀ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 - s₀ then g (s₀ + t) else g (s₀ + t - 1)

theorem isExcursion_cyclicShift {g : ℝ → ℝ} (hg : IsExcursion g) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hgs₀ : g s₀ = 0) :
    IsExcursion (cyclicShift g s₀) := by
  have hcont1 : ContinuousOn (fun t ↦ g (s₀ + t)) (Icc 0 (1 - s₀)) :=
    hg.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun t ht ↦
      ⟨by linarith [hs₀.1, ht.1], by linarith [ht.2]⟩
  have hcont2 : ContinuousOn (fun t ↦ g (s₀ + t - 1)) (Icc (1 - s₀) 1) :=
    hg.continuousOn.comp ((continuous_const.add continuous_id).sub continuous_const).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [hs₀.2, ht.2]⟩
  have hglue : ∀ t ∈ Icc (0 : ℝ) (1 - s₀) ∩ Icc (1 - s₀) 1,
      g (s₀ + t) = g (s₀ + t - 1) := by
    intro t ht
    have ht_eq : t = 1 - s₀ := le_antisymm ht.1.2 ht.2.1
    subst ht_eq
    have h1 : s₀ + (1 - s₀) = 1 := by ring
    have h2 : s₀ + (1 - s₀) - 1 = 0 := by ring
    rw [h2, h1, hg.one_eq, hg.zero_eq]
  have hcont1' : ContinuousOn (cyclicShift g s₀) (Icc 0 (1 - s₀)) :=
    hcont1.congr fun t ht ↦ by simp [cyclicShift, ht.2]
  have hcont2' : ContinuousOn (cyclicShift g s₀) (Icc (1 - s₀) 1) := by
    refine hcont2.congr fun t ht ↦ ?_
    by_cases hle : t ≤ 1 - s₀
    · have heq : t = 1 - s₀ := le_antisymm hle ht.1
      subst heq
      simp only [cyclicShift, le_rfl, ↓reduceIte]
      exact hglue (1 - s₀) ⟨⟨sub_nonneg.mpr hs₀.2, le_rfl⟩, ⟨le_rfl, sub_le_self 1 hs₀.1⟩⟩
    · simp [cyclicShift, hle]
  have hIcc : Icc (0 : ℝ) (1 - s₀) ∪ Icc (1 - s₀) 1 = Icc 0 1 :=
    Icc_union_Icc_eq_Icc (sub_nonneg.mpr hs₀.2) (sub_le_self 1 hs₀.1)
  have hcont : ContinuousOn (cyclicShift g s₀) (Icc 0 1) := by
    rw [← hIcc]
    exact hcont1'.union_of_isClosed hcont2' isClosed_Icc isClosed_Icc
  refine ⟨hcont, ?_, ?_, ?_⟩
  · simp [cyclicShift, sub_nonneg.mpr hs₀.2, hgs₀]
  · by_cases h0 : s₀ = 0
    · subst h0; simp [cyclicShift, hg.one_eq]
    · have hnotle : ¬ (1 : ℝ) ≤ 1 - s₀ := by
        have := lt_of_le_of_ne hs₀.1 (Ne.symm h0)
        linarith
      simp [cyclicShift, hnotle, hgs₀]
  · intro t ht
    by_cases hle : t ≤ 1 - s₀
    · simp only [cyclicShift, hle, ↓reduceIte]
      exact hg.nonneg ⟨by linarith [hs₀.1, ht.1], by linarith⟩
    · simp only [cyclicShift, hle, ↓reduceIte]
      exact hg.nonneg ⟨by linarith, by linarith [hs₀.2, ht.2]⟩

private lemma contourInf_eq_zero_of_mem {g : ℝ → ℝ} (hg : IsExcursion g) {x y s₀ : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ Icc (min x y) (max x y))
    (hgs₀ : g s₀ = 0) :
    Metric.contourInf g x y = 0 := by
  refine le_antisymm ?_ ?_
  · simpa [hgs₀] using Metric.contourInf_le_of_mem_Icc hg.continuousOn hx hy hs₀
  · refine Metric.le_contourInf fun r hr ↦ hg.nonneg ?_
    exact ⟨(le_min hx.1 hy.1).trans hr.1, hr.2.trans (max_le hx.2 hy.2)⟩

private lemma contourDist_cyclicShift {g : ℝ → ℝ} (hg : IsExcursion g) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hgs₀ : g s₀ = 0) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    Metric.contourDist (cyclicShift g s₀) u v =
      Metric.contourDist g (if u ≤ 1 - s₀ then s₀ + u else s₀ + u - 1)
        (if v ≤ 1 - s₀ then s₀ + v else s₀ + v - 1) := by
  wlog huv : u ≤ v generalizing u v
  · rw [Metric.contourDist_comm, this hv hu (le_of_not_ge huv), Metric.contourDist_comm]
  have hcs := isExcursion_cyclicShift hg hs₀ hgs₀
  have h1s₀ : 1 - s₀ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs₀.2, sub_le_self 1 hs₀.1⟩
  have hcs_1s₀ : cyclicShift g s₀ (1 - s₀) = 0 := by
    simp [cyclicShift, hg.one_eq]
  rcases le_or_gt v (1 - s₀) with hv_le | hv_gt
  · have hu_le : u ≤ 1 - s₀ := huv.trans hv_le
    simp only [hu_le, hv_le, ↓reduceIte, Metric.contourDist_def, cyclicShift]
    congr 2
    have hsub : (fun t ↦ g (s₀ + t)) '' Icc (min u v) (max u v) =
        g '' Icc (min (s₀ + u) (s₀ + v)) (max (s₀ + u) (s₀ + v)) := by
      ext z
      simp only [mem_image, mem_Icc, min_eq_left huv, max_eq_right huv,
        min_eq_left (add_le_add_right huv s₀), max_eq_right (add_le_add_right huv s₀)]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact ⟨s₀ + t, ⟨by linarith, by linarith⟩, rfl⟩
      · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
        exact ⟨w - s₀, ⟨by linarith, by linarith⟩, by ring_nf⟩
    have hcongr : Metric.contourInf (cyclicShift g s₀) u v =
        Metric.contourInf (fun t ↦ g (s₀ + t)) u v := by
      simp only [Metric.contourInf_def]
      congr 1
      ext z
      simp only [mem_image, mem_Icc, min_eq_left huv, max_eq_right huv]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact ⟨t, ⟨ht1, ht2⟩, by simp [cyclicShift, ht2.trans hv_le]⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact ⟨t, ⟨ht1, ht2⟩, by simp [cyclicShift, ht2.trans hv_le]⟩
    rw [hcongr, Metric.contourInf_def, hsub, ← Metric.contourInf_def]
  · rcases lt_or_ge u (1 - s₀) with hu_lt | hu_ge
    · have hu_le : u ≤ 1 - s₀ := hu_lt.le
      have hv_not : ¬ v ≤ 1 - s₀ := not_le.mpr hv_gt
      simp only [hu_le, hv_not, ↓reduceIte, Metric.contourDist_def, cyclicShift]
      have hinfL : Metric.contourInf (cyclicShift g s₀) u v = 0 :=
        contourInf_eq_zero_of_mem hcs hu hv
          ⟨(min_le_left u v).trans hu_le, hv_gt.le.trans (le_max_right u v)⟩ hcs_1s₀
      have hsu : s₀ + u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs₀.1, hu.1], by linarith⟩
      have hsv : s₀ + v - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs₀.2, hv.2]⟩
      have hinfR : Metric.contourInf g (s₀ + u) (s₀ + v - 1) = 0 := by
        refine le_antisymm ?_ ?_
        · have hs₀_in : s₀ ∈ Icc (min (s₀ + u) (s₀ + v - 1)) (max (s₀ + u) (s₀ + v - 1)) := by
            rw [min_eq_right (by linarith [hs₀.1, hu.1, hv.2]),
              max_eq_left (by linarith [hs₀.1, hu.1, hv.2])]
            exact ⟨by linarith [hs₀.2, hv.2], by linarith [hu.1]⟩
          simpa [hgs₀] using Metric.contourInf_le_of_mem_Icc hg.continuousOn hsu hsv hs₀_in
        · refine Metric.le_contourInf fun r hr ↦ hg.nonneg ?_
          exact ⟨(le_min hsu.1 hsv.1).trans hr.1, hr.2.trans (max_le hsu.2 hsv.2)⟩
      rw [hinfL, hinfR]
    · by_cases hu_eq : u = 1 - s₀
      · subst hu_eq
        have hv_not : ¬ v ≤ 1 - s₀ := not_le.mpr hv_gt
        simp only [le_rfl, hv_not, ↓reduceIte, Metric.contourDist_def, cyclicShift]
        have h1 : s₀ + (1 - s₀) = 1 := by ring
        rw [h1, hg.one_eq]
        have hinfL : Metric.contourInf (cyclicShift g s₀) (1 - s₀) v = 0 :=
          contourInf_eq_zero_of_mem hcs h1s₀ hv
            ⟨min_le_left (1 - s₀) v, le_max_left (1 - s₀) v⟩ hcs_1s₀
        have hsv : s₀ + v - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs₀.2, hv.2]⟩
        have hinfR : Metric.contourInf g 1 (s₀ + v - 1) = 0 :=
          contourInf_eq_zero_of_mem hg (right_mem_Icc.mpr zero_le_one) hsv
            ⟨(min_le_right _ _).trans hsv.2, le_max_left _ _⟩ hg.one_eq
        rw [hinfL, hinfR]
      · have hu_gt : 1 - s₀ < u := lt_of_le_of_ne hu_ge (Ne.symm hu_eq)
        have hu_not : ¬ u ≤ 1 - s₀ := not_le.mpr hu_gt
        have hv_not : ¬ v ≤ 1 - s₀ := not_le.mpr hv_gt
        simp only [hu_not, hv_not, ↓reduceIte, Metric.contourDist_def, cyclicShift]
        congr 2
        have hsub : (fun t ↦ g (s₀ + t - 1)) '' Icc (min u v) (max u v) =
            g '' Icc (min (s₀ + u - 1) (s₀ + v - 1)) (max (s₀ + u - 1) (s₀ + v - 1)) := by
          ext z
          simp only [mem_image, mem_Icc, min_eq_left huv, max_eq_right huv,
            min_eq_left (sub_le_sub_right (add_le_add_right huv s₀) 1),
            max_eq_right (sub_le_sub_right (add_le_add_right huv s₀) 1)]
          constructor
          · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
            exact ⟨s₀ + t - 1, ⟨by linarith, by linarith⟩, rfl⟩
          · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
            exact ⟨w + 1 - s₀, ⟨by linarith, by linarith⟩, by ring_nf⟩
        have hcongr : Metric.contourInf (cyclicShift g s₀) u v =
            Metric.contourInf (fun t ↦ g (s₀ + t - 1)) u v := by
          simp only [Metric.contourInf_def]
          congr 1
          ext z
          simp only [mem_image, mem_Icc, min_eq_left huv, max_eq_right huv]
          constructor
          · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
            have ht_not : ¬ t ≤ 1 - s₀ := not_le.mpr (hu_gt.trans_le ht1)
            exact ⟨t, ⟨ht1, ht2⟩, by simp [cyclicShift, ht_not]⟩
          · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
            have ht_not : ¬ t ≤ 1 - s₀ := not_le.mpr (hu_gt.trans_le ht1)
            exact ⟨t, ⟨ht1, ht2⟩, by simp [cyclicShift, ht_not]⟩
        rw [hcongr, Metric.contourInf_def, hsub, ← Metric.contourInf_def]

/-- **Cyclic shift invariance of contour trees**: cyclically shifting an excursion function $g$ at
any zero $s_0 \in [0, 1]$ ($g(s_0) = 0$) produces an isometric real tree. -/
noncomputable def contourTree_cyclicShift_isometry {g : ℝ → ℝ} (hg : IsExcursion g) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hgs₀ : g s₀ = 0) :
    Metric.ContourTree (cyclicShift g s₀) (isExcursion_cyclicShift hg hs₀ hgs₀).continuousOn ≃ᵢ
      Metric.ContourTree g hg.continuousOn := by
  classical
  let hcs := isExcursion_cyclicShift hg hs₀ hgs₀
  let shiftPt (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
    if hu : u.1 ≤ 1 - s₀ then
      ⟨s₀ + u.1, by linarith [hs₀.1, u.2.1], by linarith⟩
    else
      ⟨s₀ + u.1 - 1, by linarith, by linarith [hs₀.2, u.2.2]⟩
  have hdist : ∀ u v : Icc (0 : ℝ) 1,
      dist (Metric.contourTreeMk hg.continuousOn (shiftPt u))
        (Metric.contourTreeMk hg.continuousOn (shiftPt v)) =
      dist (Metric.contourTreeMk hcs.continuousOn u)
        (Metric.contourTreeMk hcs.continuousOn v) := by
    intro u v
    rw [Metric.dist_contourTreeMk, Metric.dist_contourTreeMk,
      contourDist_cyclicShift hg hs₀ hgs₀ u.2 v.2]
    dsimp [shiftPt]
    split_ifs <;> rfl
  let fwd : Metric.ContourTree (cyclicShift g s₀) hcs.continuousOn →
      Metric.ContourTree g hg.continuousOn :=
    fun x ↦ Metric.contourTreeMk hg.continuousOn
      (shiftPt (Classical.choose (Metric.surjective_contourTreeMk hcs.continuousOn x)))
  have hfwd_mk : ∀ u : Icc (0 : ℝ) 1,
      fwd (Metric.contourTreeMk hcs.continuousOn u) =
        Metric.contourTreeMk hg.continuousOn (shiftPt u) := by
    intro u
    have hu := Classical.choose_spec
      (Metric.surjective_contourTreeMk hcs.continuousOn (Metric.contourTreeMk hcs.continuousOn u))
    rw [← dist_eq_zero, hdist]
    exact dist_eq_zero.mpr hu
  have hfwd_isom : Isometry fwd := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    obtain ⟨u, rfl⟩ := Metric.surjective_contourTreeMk hcs.continuousOn x
    obtain ⟨v, rfl⟩ := Metric.surjective_contourTreeMk hcs.continuousOn y
    rw [hfwd_mk u, hfwd_mk v]
    exact hdist u v
  have hfwd_surj : Function.Surjective fwd := by
    intro y
    obtain ⟨w, rfl⟩ := Metric.surjective_contourTreeMk hg.continuousOn y
    rcases le_or_gt s₀ w.1 with hsw | hsw
    · let u : Icc (0 : ℝ) 1 := ⟨w.1 - s₀, sub_nonneg.mpr hsw, by linarith [w.2.2, hs₀.1]⟩
      refine ⟨Metric.contourTreeMk hcs.continuousOn u, ?_⟩
      rw [hfwd_mk u]
      have hu : u.1 ≤ 1 - s₀ := by dsimp [u]; linarith [w.2.2]
      simp only [shiftPt, hu, ↓reduceDIte]
      congr 1; ext; dsimp [u]; ring
    · by_cases h0 : w.1 = 0
      · let u₀ : Icc (0 : ℝ) 1 := ⟨1 - s₀, sub_nonneg.mpr hs₀.2, sub_le_self 1 hs₀.1⟩
        refine ⟨Metric.contourTreeMk hcs.continuousOn u₀, ?_⟩
        rw [hfwd_mk u₀]
        have hu₀ : u₀.1 ≤ 1 - s₀ := le_rfl
        simp only [shiftPt, hu₀, ↓reduceDIte]
        rw [Metric.contourTreeMk_eq_iff, Metric.contourDist_def]
        have h1 : s₀ + u₀.1 = 1 := by dsimp [u₀]; ring
        have hinf : Metric.contourInf g 1 w.1 = 0 :=
          contourInf_eq_zero_of_mem hg (right_mem_Icc.mpr zero_le_one) w.2
            ⟨min_le_right 1 w.1, le_max_right 1 w.1⟩ (by rw [h0]; exact hg.zero_eq)
        rw [h0] at hinf
        dsimp only
        rw [h1, h0, hg.one_eq, hg.zero_eq, hinf]
        norm_num
      · let u : Icc (0 : ℝ) 1 := ⟨w.1 + 1 - s₀, by linarith [w.2.1, hs₀.2], by linarith⟩
        refine ⟨Metric.contourTreeMk hcs.continuousOn u, ?_⟩
        rw [hfwd_mk u]
        have hu : ¬ u.1 ≤ 1 - s₀ := by dsimp [u]; linarith [lt_of_le_of_ne w.2.1 (Ne.symm h0)]
        simp only [shiftPt, hu, ↓reduceDIte]
        congr 1; ext; dsimp [u]; ring
  exact
    { toEquiv := Equiv.ofBijective fwd ⟨hfwd_isom.injective, hfwd_surj⟩
      isometry_toFun := hfwd_isom }

/-- Helper: a continuous injective function on `(a, b)` is strictly monotone or antitone. -/
private lemma strictMonoOn_or_strictAntiOn_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Ioo a b)) (hinj : InjOn f (Ioo a b)) :
    StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  by_cases hab : b ≤ a
  · exact Or.inl fun x hx ↦ by linarith [hx.1, hx.2]
  rw [not_le] at hab
  let m₁ := a + (b - a) / 3
  let m₂ := a + 2 * (b - a) / 3
  have hm₁ : m₁ ∈ Ioo a b := by dsimp [m₁]; exact ⟨by linarith, by linarith⟩
  have hm₂ : m₂ ∈ Ioo a b := by dsimp [m₂]; exact ⟨by linarith, by linarith⟩
  have hm₁₂ : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hne12 : f m₁ ≠ f m₂ := fun h ↦ hm₁₂.ne (hinj hm₁ hm₂ h)
  have hsign : ∀ u v w : ℝ, u ∈ Ioo a b → v ∈ Ioo a b → w ∈ Ioo a b →
      u < v → v < w → (f u < f v ↔ f v < f w) := by
    intro u v w hu hv hw huv hvw
    have hsub_uv : Icc u v ⊆ Ioo a b := Icc_subset_Ioo hu.1 hv.2
    have hsub_vw : Icc v w ⊆ Ioo a b := Icc_subset_Ioo hv.1 hw.2
    have hne_uv : f u ≠ f v := fun h ↦ huv.ne (hinj hu hv h)
    have hne_vw : f v ≠ f w := fun h ↦ hvw.ne (hinj hv hw h)
    constructor
    · intro h1
      by_contra h2
      have h2' : f w < f v := lt_of_le_of_ne (not_lt.mp h2) hne_vw.symm
      let c := max (f u) (f w)
      have hc_uv : c ∈ Icc (f u) (f v) := ⟨le_max_left _ _, max_le h1.le h2'.le⟩
      have hc_vw : c ∈ Icc (f w) (f v) := ⟨le_max_right _ _, max_le h1.le h2'.le⟩
      obtain ⟨z₁, hz₁, hfz₁⟩ := intermediate_value_Icc huv.le (hcont.mono hsub_uv) hc_uv
      obtain ⟨z₂, hz₂, hfz₂⟩ := intermediate_value_Icc' hvw.le (hcont.mono hsub_vw) hc_vw
      have hz_eq : z₁ = z₂ := hinj (hsub_uv hz₁) (hsub_vw hz₂) (hfz₁.trans hfz₂.symm)
      have hzv : z₁ = v := le_antisymm hz₁.2 (hz_eq ▸ hz₂.1)
      subst hzv
      dsimp only [c] at hfz₁
      linarith [hfz₁, max_lt h1 h2']
    · intro h2
      by_contra h1
      have h1' : f v < f u := lt_of_le_of_ne (not_lt.mp h1) hne_uv.symm
      let c := min (f u) (f w)
      have hc_uv : c ∈ Icc (f v) (f u) := ⟨le_min h1'.le h2.le, min_le_left _ _⟩
      have hc_vw : c ∈ Icc (f v) (f w) := ⟨le_min h1'.le h2.le, min_le_right _ _⟩
      obtain ⟨z₁, hz₁, hfz₁⟩ := intermediate_value_Icc' huv.le (hcont.mono hsub_uv) hc_uv
      obtain ⟨z₂, hz₂, hfz₂⟩ := intermediate_value_Icc hvw.le (hcont.mono hsub_vw) hc_vw
      have hz_eq : z₁ = z₂ := hinj (hsub_uv hz₁) (hsub_vw hz₂) (hfz₁.trans hfz₂.symm)
      have hzv : z₁ = v := le_antisymm hz₁.2 (hz_eq ▸ hz₂.1)
      subst hzv
      dsimp only [c] at hfz₁
      linarith [hfz₁, lt_min h1' h2]
  have hmid₁ : ∀ u v w : ℝ, u ∈ Ioo a b → v ∈ Ioo a b → w ∈ Ioo a b →
      u < v → v < w → (f u < f v ↔ f u < f w) := by
    intro u v w hu hv hw huv hvw
    have hs := hsign u v w hu hv hw huv hvw
    refine ⟨fun h ↦ lt_trans h (hs.mp h), fun h ↦ ?_⟩
    by_contra hnot
    exact hnot (hs.mpr (lt_of_le_of_lt (not_lt.mp hnot) h))
  have hmid₂ : ∀ u v w : ℝ, u ∈ Ioo a b → v ∈ Ioo a b → w ∈ Ioo a b →
      u < v → v < w → (f v < f w ↔ f u < f w) := by
    intro u v w hu hv hw huv hvw
    have hs := hsign u v w hu hv hw huv hvw
    refine ⟨fun h ↦ lt_trans (hs.mpr h) h, fun h ↦ ?_⟩
    by_contra hnot
    exact hnot (hs.mp (lt_of_lt_of_le h (not_lt.mp hnot)))
  have hpair : ∀ x y : ℝ, x ∈ Ioo a b → y ∈ Ioo a b → x < y → (f x < f y ↔ f m₁ < f m₂) := by
    intro x y hx hy hxy
    have hxm₁ : ∀ z ∈ Ioo a b, z < m₁ → (f z < f m₁ ↔ f m₁ < f m₂) := fun z hz hzm₁ ↦
      hsign z m₁ m₂ hz hm₁ hm₂ hzm₁ hm₁₂
    have hm₂y : ∀ z ∈ Ioo a b, m₂ < z → (f m₂ < f z ↔ f m₁ < f m₂) := fun z hz hm₂z ↦
      (hsign m₁ m₂ z hm₁ hm₂ hz hm₁₂ hm₂z).symm
    rcases lt_trichotomy x m₁ with hxm | rfl | hmx
    · have h1 := hxm₁ x hx hxm
      rcases lt_trichotomy y m₁ with hym | rfl | hmy
      · exact (hmid₁ x y m₁ hx hy hm₁ hxy hym).trans h1
      · exact h1
      · rcases lt_trichotomy y m₂ with hym₂ | rfl | hm₂y'
        · exact (hmid₁ x m₁ y hx hm₁ hy hxm hmy).symm.trans h1
        · exact (hmid₁ x m₁ m₂ hx hm₁ hm₂ hxm hm₁₂).symm.trans h1
        · exact (hmid₁ x m₂ y hx hm₂ hy (hxm.trans hm₁₂) hm₂y').symm.trans
            ((hmid₁ x m₁ m₂ hx hm₁ hm₂ hxm hm₁₂).symm.trans h1)
    · rcases lt_trichotomy y m₂ with hym₂ | rfl | hm₂y'
      · exact hmid₁ m₁ y m₂ hm₁ hy hm₂ hxy hym₂
      · exact Iff.rfl
      · exact (hmid₁ m₁ m₂ y hm₁ hm₂ hy hm₁₂ hm₂y').symm
    · rcases lt_trichotomy x m₂ with hxm₂ | rfl | hm₂x
      · have h1 := (hmid₂ m₁ x m₂ hm₁ hx hm₂ hmx hxm₂).symm
        rcases lt_trichotomy y m₂ with hym₂ | rfl | hm₂y'
        · exact (hmid₁ x y m₂ hx hy hm₂ hxy hym₂).trans h1.symm
        · exact h1.symm
        · exact (hmid₁ x m₂ y hx hm₂ hy hxm₂ hm₂y').symm.trans h1.symm
      · exact hm₂y y hy hxy
      · exact (hmid₂ m₂ x y hm₂ hx hy hm₂x hxy).trans (hm₂y y hy (hm₂x.trans hxy))
  rcases lt_or_gt_of_ne hne12 with hlt | hgt
  · exact Or.inl fun x hx y hy hxy ↦ (hpair x y hx hy hxy).mpr hlt
  · refine Or.inr fun x hx y hy hxy ↦ ?_
    have hne : f x ≠ f y := fun h ↦ hxy.ne (hinj hx hy h)
    exact lt_of_le_of_ne
      (not_lt.mp (fun h ↦ not_lt_of_gt hgt ((hpair x y hx hy hxy).mp h))) hne.symm

/-- Helper: a strictly monotone surjective function on `[0, 1]` is continuous on `[0, 1]`. -/
private lemma continuousOn_Icc_of_strictMonoOn_surjOn {g : ℝ → ℝ}
    (hmono : StrictMonoOn g (Icc 0 1)) (hsurj : SurjOn g (Icc 0 1) (Icc 0 1))
    (hmem : MapsTo g (Icc 0 1) (Icc 0 1)) :
    ContinuousOn g (Icc 0 1) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hg0 : g 0 = 0 := by
    obtain ⟨t, ht, hgt⟩ := hsurj (left_mem_Icc.mpr zero_le_one)
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hgt
    · linarith
        [hmono (left_mem_Icc.mpr zero_le_one) ht ht0, (hmem (left_mem_Icc.mpr zero_le_one)).1]
  have hg1 : g 1 = 1 := by
    obtain ⟨t, ht, hgt⟩ := hsurj (right_mem_Icc.mpr zero_le_one)
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact hgt
    · linarith
        [hmono ht (right_mem_Icc.mpr zero_le_one) ht1, (hmem (right_mem_Icc.mpr zero_le_one)).2]
  have hleft : ∃ δ₁ > 0, ∀ y ∈ Icc (0 : ℝ) 1, y ≤ x → x - y < δ₁ → |g y - g x| < ε := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · refine ⟨1, zero_lt_one, fun y hy hyx _ ↦ ?_⟩
      have : y = 0 := le_antisymm hyx hy.1
      subst this; simp [hε]
    · let target := max 0 (g x - ε / 2)
      have ht_mem : target ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hmem hx).2])⟩
      obtain ⟨z, hz, hgz⟩ := hsurj ht_mem
      have hzx : z < x := by
        by_contra hxz
        rw [not_lt] at hxz
        rcases eq_or_lt_of_le hxz with hxz_eq | hxz'
        · have hg0x : (0 : ℝ) < g x := by
            rw [← hg0]
            exact hmono (left_mem_Icc.mpr zero_le_one) hx hx0
          rw [← hxz_eq] at hgz
          dsimp only [target] at hgz
          have hlt_max : max (0 : ℝ) (g x - ε / 2) < g x := max_lt hg0x (by linarith)
          linarith [hgz, hlt_max]
        · have hlt : g x < g z := hmono hx hz hxz'
          have hle : target ≤ g x := max_le (hmem hx).1 (by linarith)
          linarith [hgz]
      refine ⟨x - z, sub_pos.mpr hzx, fun y hy hyx hxy ↦ ?_⟩
      have hzy : z < y := by linarith
      rw [abs_of_nonpos (sub_nonpos.mpr (hmono.monotoneOn hy hx hyx)), neg_sub]
      have h1 : g z < g y := hmono hz hy hzy
      have hle : g x - ε / 2 ≤ g z := (le_max_right (0 : ℝ) (g x - ε / 2)).trans_eq hgz.symm
      linarith [hε]
  have hright : ∃ δ₂ > 0, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → y - x < δ₂ → |g y - g x| < ε := by
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · refine ⟨1, zero_lt_one, fun y hy hxy _ ↦ ?_⟩
      have : y = 1 := le_antisymm hy.2 hxy
      subst this; simp [hε]
    · let target := min 1 (g x + ε / 2)
      have ht_mem : target ∈ Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (by linarith [(hmem hx).1]), min_le_left _ _⟩
      obtain ⟨z, hz, hgz⟩ := hsurj ht_mem
      have hxz : x < z := by
        by_contra hzx
        rw [not_lt] at hzx
        rcases eq_or_lt_of_le hzx with hzx_eq | hzx'
        · have hgx1 : g x < 1 := by
            rw [← hg1]
            exact hmono hx (right_mem_Icc.mpr zero_le_one) hx1
          rw [hzx_eq] at hgz
          dsimp only [target] at hgz
          have hgt_min : g x < min (1 : ℝ) (g x + ε / 2) := lt_min hgx1 (by linarith)
          linarith [hgz, hgt_min]
        · have hlt : g z < g x := hmono hz hx hzx'
          have hge : g x ≤ target := le_min (hmem hx).2 (by linarith)
          linarith [hgz]
      refine ⟨z - x, sub_pos.mpr hxz, fun y hy hxy hyx ↦ ?_⟩
      have hyz : y < z := by linarith
      rw [abs_of_nonneg (sub_nonneg.mpr (hmono.monotoneOn hx hy hxy))]
      have h1 : g y < g z := hmono hy hz hyz
      have hge : g z ≤ g x + ε / 2 := hgz.trans_le (min_le_right (1 : ℝ) (g x + ε / 2))
      linarith [hε]
  obtain ⟨δ₁, hδ₁, hl⟩ := hleft
  obtain ⟨δ₂, hδ₂, hr⟩ := hright
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyd ↦ ?_⟩
  rw [Real.dist_eq] at hyd
  rcases le_or_gt y x with hyx | hxy
  · refine hl y hy hyx ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub] at hyd
    exact hyd.trans_le (min_le_left _ _)
  · refine hr y hy hxy.le ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at hyd
    exact hyd.trans_le (min_le_right _ _)

private noncomputable def liftCircleRaw (σ : UnitAddCircle ≃ₜ UnitAddCircle) (t : ℝ) : ℝ :=
  if t = 0 then 0 else if t = 1 then 1
  else (AddCircle.equivIco (1 : ℝ) 0 (σ (t : UnitAddCircle)) : ℝ)

private noncomputable def liftCircleIsPres (σ : UnitAddCircle ≃ₜ UnitAddCircle) : Bool :=
  decide (liftCircleRaw σ (1 / 3) < liftCircleRaw σ (2 / 3))

/-- Strictly increasing homeomorphism lift on `[0, 1]` of a circle homeomorphism fixing `0`. -/
noncomputable def liftCircleHomeoZero (σ : UnitAddCircle ≃ₜ UnitAddCircle) (h0 : σ 0 = 0) :
    Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 := by
  have hψ_mem : MapsTo (liftCircleRaw σ) (Icc 0 1) (Icc 0 1) := by
    intro t _
    dsimp [liftCircleRaw]
    split_ifs
    · exact left_mem_Icc.mpr zero_le_one
    · exact right_mem_Icc.mpr zero_le_one
    · have h := (AddCircle.equivIco (1 : ℝ) 0 (σ (t : UnitAddCircle))).2
      exact ⟨h.1, by linarith [h.2]⟩
  have hψ_coe : ∀ t ∈ Icc (0 : ℝ) 1,
      (liftCircleRaw σ t : UnitAddCircle) = σ (t : UnitAddCircle) := by
    intro t _
    dsimp [liftCircleRaw]
    split_ifs with h1 h2
    · subst h1; simp [h0]
    · subst h2; simp [AddCircle.coe_period, h0]
    · exact AddCircle.coe_equivIco
  have hψ_inj : InjOn (liftCircleRaw σ) (Icc 0 1) := by
    intro x hx y hy hxy
    have hcoe : σ (x : UnitAddCircle) = σ (y : UnitAddCircle) := by
      rw [← hψ_coe x hx, ← hψ_coe y hy, hxy]
    have hxy_circ : (x : UnitAddCircle) = (y : UnitAddCircle) := σ.injective hcoe
    have hcoe_eq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        (u : UnitAddCircle) = (v : UnitAddCircle) →
        u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
      intro u hu v hv huv
      rcases hu with ⟨hu0, hu1⟩
      rcases hv with ⟨hv0, hv1⟩
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at huv
      rcases huv with ⟨k, hk⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      have hk_gt : (-2 : ℤ) < k := by
        have : (-2 : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast this
      have hk_lt : k < 2 := by
        have : (k : ℝ) < 2 := by linarith
        exact_mod_cast this
      interval_cases k
      · norm_num at hk
        exact Or.inr (Or.inl ⟨by linarith [hu0, hu1, hv0, hv1, hk],
          by linarith [hu0, hu1, hv0, hv1, hk]⟩)
      · norm_num at hk; exact Or.inl (by linarith)
      · norm_num at hk
        exact Or.inr (Or.inr ⟨by linarith [hu0, hu1, hv0, hv1, hk],
          by linarith [hu0, hu1, hv0, hv1, hk]⟩)
    rcases hcoe_eq x hx y hy hxy_circ with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp [liftCircleRaw] at hxy
    · simp [liftCircleRaw] at hxy
  have hψ_cont_Ioo : ContinuousOn (liftCircleRaw σ) (Ioo 0 1) := by
    refine ContinuousOn.congr
      (f := fun t : ℝ ↦ (AddCircle.equivIco (1 : ℝ) 0 (σ (t : UnitAddCircle)) : ℝ)) ?_ ?_
    · intro t ht
      have hne : σ (t : UnitAddCircle) ≠ 0 := by
        intro hzero
        have ht0 : (t : UnitAddCircle) = 0 := σ.injective (hzero.trans h0.symm)
        have htid : t = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
          ⟨ht.1.le, ht.2⟩).mp ht0
        linarith [ht.1]
      have h1 : ContinuousAt (fun x : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 x : ℝ))
          (σ (t : UnitAddCircle)) :=
        continuous_subtype_val.continuousAt.comp
          (AddCircle.continuousAt_equivIco (p := (1 : ℝ)) (a := 0) hne)
      have h2 : ContinuousAt (fun r : ℝ ↦ σ (r : UnitAddCircle)) t :=
        (σ.continuous.continuousAt (x := (t : UnitAddCircle))).comp
          ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt (x := t))
      exact (ContinuousAt.comp
        (g := fun x : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 x : ℝ))
        (f := fun r : ℝ ↦ σ (r : UnitAddCircle)) h1 h2).continuousWithinAt
    · intro t ht
      simp [liftCircleRaw, ht.1.ne', ht.2.ne]
  have hψ_surj : SurjOn (liftCircleRaw σ) (Icc 0 1) (Icc 0 1) := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with rfl | hw0
    · exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [liftCircleRaw]⟩
    · rcases eq_or_lt_of_le hw.2 with rfl | hw1
      · exact ⟨1, right_mem_Icc.mpr zero_le_one, by simp [liftCircleRaw]⟩
      · obtain ⟨x, hx⟩ := σ.surjective (w : UnitAddCircle)
        obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) x
        have ht0 : t ≠ 0 := by
          rintro rfl
          rw [AddCircle.coe_zero, h0] at hx
          have hwz : w = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
            ⟨hw0.le, hw1⟩).mp hx.symm
          linarith
        refine ⟨t, Ico_subset_Icc_self ht, ?_⟩
        simp only [liftCircleRaw, ht0, ht.2.ne, ↓reduceIte, hx]
        exact AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using ⟨hw0.le, hw1⟩)
  let θ : ℝ → ℝ := fun t ↦
    if t = 0 then 0 else if t = 1 then 1
    else if liftCircleIsPres σ then liftCircleRaw σ t else 1 - liftCircleRaw σ t
  have hθ_mem : MapsTo θ (Icc 0 1) (Icc 0 1) := by
    intro t ht
    dsimp [θ]
    split_ifs
    · exact left_mem_Icc.mpr zero_le_one
    · exact right_mem_Icc.mpr zero_le_one
    · exact hψ_mem ht
    · exact ⟨sub_nonneg.mpr (hψ_mem ht).2, sub_le_self 1 (hψ_mem ht).1⟩
  have hθ_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, θ t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    have hne : σ (t : UnitAddCircle) ≠ 0 := by
      intro hzero
      have ht0 : (t : UnitAddCircle) = 0 := σ.injective (hzero.trans h0.symm)
      have htid : t = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
        ⟨ht.1.le, ht.2⟩).mp ht0
      linarith [ht.1]
    have hψ_pos : 0 < liftCircleRaw σ t := by
      simp only [liftCircleRaw, ht.1.ne', ht.2.ne, ↓reduceIte]
      have hge := (AddCircle.equivIco (1 : ℝ) 0 (σ (t : UnitAddCircle))).2.1
      refine lt_of_le_of_ne hge fun hzero ↦ hne ?_
      have hcoe0 :
          ((AddCircle.equivIco (1 : ℝ) 0 (σ (t : UnitAddCircle)) : ℝ) : UnitAddCircle) = 0 := by
        rw [← hzero, AddCircle.coe_zero]
      rwa [AddCircle.coe_equivIco] at hcoe0
    have hψ_lt1 : liftCircleRaw σ t < 1 := by
      simp only [liftCircleRaw, ht.1.ne', ht.2.ne, ↓reduceIte]
      simpa using (AddCircle.equivIco (1 : ℝ) 0 (σ (t : UnitAddCircle))).2.2
    dsimp [θ]
    simp only [ht.1.ne', ht.2.ne, ↓reduceIte]
    split_ifs
    · exact ⟨hψ_pos, hψ_lt1⟩
    · exact ⟨by linarith, by linarith⟩
  have hθ_inj : InjOn θ (Icc 0 1) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp only [θ, ↓reduceIte] at hxy
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · rfl
      · rcases eq_or_lt_of_le hy.2 with rfl | hy1
        · simp at hxy
        · linarith [(hθ_Ioo y ⟨hy0, hy1⟩).1]
    · rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · simp only [θ, ↓reduceIte] at hxy
        rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · simp at hxy
        · linarith [(hθ_Ioo x ⟨hx0, hx1⟩).1]
      · rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · simp only [θ, one_ne_zero, ↓reduceIte] at hxy
          rcases eq_or_lt_of_le hy.2 with rfl | hy1
          · rfl
          · linarith [(hθ_Ioo y ⟨hy0, hy1⟩).2]
        · rcases eq_or_lt_of_le hy.2 with rfl | hy1
          · simp only [θ, one_ne_zero, ↓reduceIte] at hxy
            linarith [(hθ_Ioo x ⟨hx0, hx1⟩).2]
          · have hx_eq : θ x =
                if liftCircleIsPres σ then liftCircleRaw σ x else 1 - liftCircleRaw σ x := by
              simp [θ, hx0.ne', hx1.ne]
            have hy_eq : θ y =
                if liftCircleIsPres σ then liftCircleRaw σ y else 1 - liftCircleRaw σ y := by
              simp [θ, hy0.ne', hy1.ne]
            rw [hx_eq, hy_eq] at hxy
            split_ifs at hxy
            · exact hψ_inj hx hy hxy
            · exact hψ_inj hx hy (by linarith)
  have hθ_surj : SurjOn θ (Icc 0 1) (Icc 0 1) := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with rfl | hw0
    · exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [θ]⟩
    · rcases eq_or_lt_of_le hw.2 with rfl | hw1
      · exact ⟨1, right_mem_Icc.mpr zero_le_one, by simp [θ]⟩
      · by_cases hp : liftCircleIsPres σ = true
        · obtain ⟨t, ht, htw⟩ := hψ_surj hw
          have ht0 : t ≠ 0 := by rintro rfl; simp [liftCircleRaw] at htw; linarith
          have ht1 : t ≠ 1 := by rintro rfl; simp [liftCircleRaw] at htw; linarith
          exact ⟨t, ht, by simp [θ, ht0, ht1, hp, htw]⟩
        · obtain ⟨t, ht, htw⟩ := hψ_surj ⟨sub_nonneg.mpr hw.2, sub_le_self 1 hw.1⟩
          have ht0 : t ≠ 0 := by rintro rfl; simp [liftCircleRaw] at htw; linarith
          have ht1 : t ≠ 1 := by rintro rfl; simp [liftCircleRaw] at htw; linarith
          refine ⟨t, ht, ?_⟩
          simp only [θ, ht0, ht1, hp, Bool.false_eq_true, ↓reduceIte]
          linarith
  have hθ_mono_Ioo : StrictMonoOn θ (Ioo 0 1) := by
    rcases strictMonoOn_or_strictAntiOn_Ioo hψ_cont_Ioo (hψ_inj.mono Ioo_subset_Icc_self) with
      hm | ha
    · have hdir : liftCircleIsPres σ = true := decide_eq_true (hm ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num))
      intro x hx y hy hxy
      have h1 := hm hx hy hxy
      simpa [θ, hx.1.ne', hx.2.ne, hy.1.ne', hy.2.ne, hdir] using h1
    · have hdir : liftCircleIsPres σ = false := decide_eq_false (not_lt.mpr (ha
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)).le)
      intro x hx y hy hxy
      have h1 := ha hx hy hxy
      simp only [θ, hx.1.ne', hx.2.ne, hy.1.ne', hy.2.ne, hdir, Bool.false_eq_true, ↓reduceIte]
      linarith
  have hθ_mono : StrictMonoOn θ (Icc 0 1) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp only [θ, ↓reduceIte]
      rcases eq_or_lt_of_le hy.2 with rfl | hy1
      · simp
      · exact (hθ_Ioo y ⟨hxy, hy1⟩).1
    · rcases eq_or_lt_of_le hy.2 with rfl | hy1
      · simp only [θ, one_ne_zero, ↓reduceIte]
        exact (hθ_Ioo x ⟨hx0, hxy⟩).2
      · exact hθ_mono_Ioo ⟨hx0, hxy.trans hy1⟩ ⟨hx0.trans hxy, hy1⟩ hxy
  have hθ_cont : ContinuousOn θ (Icc 0 1) :=
    continuousOn_Icc_of_strictMonoOn_surjOn hθ_mono hθ_surj hθ_mem
  let g : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t ↦ ⟨θ t.1, hθ_mem t.2⟩
  have hg_cont : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hθ_cont).codRestrict fun t ↦ hθ_mem t.2
  have hg_bij : Function.Bijective g := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hθ_inj x.2 y.2 (congrArg Subtype.val hxy)), fun w ↦ ?_⟩
    obtain ⟨t, ht, htw⟩ := hθ_surj w.2
    exact ⟨⟨t, ht⟩, Subtype.ext htw⟩
  exact hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)

private theorem liftCircleHomeoZero_apply (σ : UnitAddCircle ≃ₜ UnitAddCircle) (h0 : σ 0 = 0)
    (t : Icc (0 : ℝ) 1) :
    (liftCircleHomeoZero σ h0 t).1 =
      if t.1 = 0 then 0 else if t.1 = 1 then 1
      else if liftCircleIsPres σ then liftCircleRaw σ t.1 else 1 - liftCircleRaw σ t.1 :=
  rfl

theorem liftCircleHomeoZero_strictMono (σ : UnitAddCircle ≃ₜ UnitAddCircle) (h0 : σ 0 = 0) :
    StrictMono (liftCircleHomeoZero σ h0) := by
  have h0_eq : liftCircleHomeoZero σ h0 ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    ext; simp [liftCircleHomeoZero_apply]
  have h1_eq : liftCircleHomeoZero σ h0 ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
    ext; simp [liftCircleHomeoZero_apply]
  let clamp : ℝ → Icc (0 : ℝ) 1 := fun t ↦
    ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let f : ℝ → ℝ := fun t ↦ (liftCircleHomeoZero σ h0 (clamp t)).1
  have hf_cont : Continuous f :=
    continuous_subtype_val.comp ((liftCircleHomeoZero σ h0).continuous.comp
      (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _))
  have hf_inj : InjOn f (Ioo 0 1) := by
    intro x hx y hy hxy
    have hsub : clamp x = clamp y := (liftCircleHomeoZero σ h0).injective (Subtype.ext hxy)
    have hx_eq : (clamp x).1 = x := by simp [clamp, max_eq_right hx.1.le, min_eq_right hx.2.le]
    have hy_eq : (clamp y).1 = y := by simp [clamp, max_eq_right hy.1.le, min_eq_right hy.2.le]
    linarith [congrArg Subtype.val hsub]
  have hf_mono : StrictMonoOn f (Ioo 0 1) := by
    rcases strictMonoOn_or_strictAntiOn_Ioo hf_cont.continuousOn hf_inj with hm | ha
    · exact hm
    · exfalso
      have h13 : (1 / 3 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
      have h23 : (2 / 3 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
      have hlt : f (2 / 3) < f (1 / 3) := ha h13 h23 (by norm_num)
      have hc1 : clamp 1 = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by ext; simp [clamp]
      have hc13 : clamp (1 / 3) = ⟨1 / 3, by norm_num, by norm_num⟩ := by ext; norm_num [clamp]
      have hmid : f (1 / 3) ∈ Icc (f (2 / 3)) (f 1) := by
        refine ⟨hlt.le, ?_⟩
        dsimp [f]; rw [hc1, h1_eq]
        exact (liftCircleHomeoZero σ h0 (clamp (1 / 3))).2.2
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc (by norm_num : (2 / 3 : ℝ) ≤ 1)
        hf_cont.continuousOn hmid
      have hz_sub : clamp z = clamp (1 / 3) :=
        (liftCircleHomeoZero σ h0).injective (Subtype.ext hfz)
      have hz_val : z = 1 / 3 := by
        have h1 : (clamp z).1 = (clamp (1 / 3)).1 := congrArg Subtype.val hz_sub
        rw [hc13] at h1
        dsimp [clamp] at h1
        have hmin1 : min 1 z = z := min_eq_right hz.2
        rw [hmin1, max_eq_right ((by norm_num : (0 : ℝ) ≤ 2 / 3).trans hz.1)] at h1
        exact h1
      linarith [hz.1]
  intro x y hxy
  rw [← Subtype.coe_lt_coe] at hxy ⊢
  rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
  · have hx_sub : x = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hx0.symm
    rw [hx_sub, h0_eq]
    have h0y : (0 : ℝ) < y.1 := by linarith [hx0, hxy]
    have hne : liftCircleHomeoZero σ h0 y ≠ ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
      intro h
      rw [← h0_eq] at h
      exact h0y.ne (congrArg Subtype.val ((liftCircleHomeoZero σ h0).injective h)).symm
    exact lt_of_le_of_ne (liftCircleHomeoZero σ h0 y).2.1
      (fun h ↦ hne (Subtype.ext h.symm))
  · rcases eq_or_lt_of_le y.2.2 with hy1 | hy1
    · have hy_sub : y = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hy1
      rw [hy_sub, h1_eq]
      have hx1 : x.1 < (1 : ℝ) := by linarith [hy1, hxy]
      have hne : liftCircleHomeoZero σ h0 x ≠ ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
        intro h
        rw [← h1_eq] at h
        exact hx1.ne (congrArg Subtype.val ((liftCircleHomeoZero σ h0).injective h))
      exact lt_of_le_of_ne (liftCircleHomeoZero σ h0 x).2.2
        (fun h ↦ hne (Subtype.ext h))
    · have hcx : clamp x.1 = x := by
        ext; dsimp only [clamp]; rw [min_eq_right x.2.2, max_eq_right x.2.1]
      have hcy : clamp y.1 = y := by
        ext; dsimp only [clamp]; rw [min_eq_right y.2.2, max_eq_right y.2.1]
      have h1 := hf_mono ⟨hx0, hxy.trans hy1⟩ ⟨hx0.trans hxy, hy1⟩ hxy
      simpa [f, hcx, hcy] using h1

theorem liftCircleHomeoZero_coe (σ : UnitAddCircle ≃ₜ UnitAddCircle) (h0 : σ 0 = 0) :
    (∀ t : Icc (0 : ℝ) 1,
      (((liftCircleHomeoZero σ h0 t).1 : ℝ) : UnitAddCircle) = σ (t.1 : UnitAddCircle)) ∨
    (∀ t : Icc (0 : ℝ) 1,
      ((1 - (liftCircleHomeoZero σ h0 t).1 : ℝ) : UnitAddCircle) = σ (t.1 : UnitAddCircle)) := by
  have hψ_coe : ∀ t : Icc (0 : ℝ) 1,
      (liftCircleRaw σ t.1 : UnitAddCircle) = σ (t.1 : UnitAddCircle) := by
    intro t
    dsimp [liftCircleRaw]
    split_ifs with h1 h2
    · rw [h1]; simp [h0]
    · rw [h2]; simp [AddCircle.coe_period, h0]
    · exact AddCircle.coe_equivIco
  by_cases hdir : liftCircleIsPres σ = true
  · left
    intro t
    simp only [liftCircleHomeoZero_apply, hdir, ↓reduceIte]
    split_ifs with h1 h2
    · rw [h1]; simp [h0]
    · rw [h2]; simp [AddCircle.coe_period, h0]
    · exact hψ_coe t
  · right
    intro t
    simp only [liftCircleHomeoZero_apply, hdir, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · rw [h1]; simp [AddCircle.coe_period, h0]
    · rw [h2]; simp [AddCircle.coe_period, h0]
    · rw [sub_sub_cancel]; exact hψ_coe t

/-- **Time-change invariance of the real tree $\mathcal{T}(f)$**: for every continuous circle map
$f \in C(\mathbb{S}^1)$ and every homeomorphism $\tau \in \mathrm{Homeo}(\mathbb{S}^1)$, the trees
$\mathcal{T}(f \circ \tau)$ and $\mathcal{T}(f)$ are isometric. -/
noncomputable def circleTree_timeChange_isometry (f : C(UnitAddCircle, ℝ))
    (τ : UnitAddCircle ≃ₜ UnitAddCircle) :
    CircleTree (f.comp ⟨τ, τ.continuous⟩) ≃ᵢ CircleTree f := by
  classical
  let g : C(UnitAddCircle, ℝ) := f.comp ⟨τ, τ.continuous⟩
  let a₀ := circleMinPoint g
  let b₀ := circleMinPoint f
  have hmin_eq : f (τ a₀) = f b₀ := by
    refine le_antisymm ?_ (circleMinPoint_le f (τ a₀))
    simpa [g] using circleMinPoint_le g (τ.symm b₀)
  let σ : UnitAddCircle ≃ₜ UnitAddCircle :=
    (Homeomorph.addLeft a₀).trans (τ.trans (Homeomorph.addLeft (-τ a₀)))
  have hσ0 : σ 0 = 0 := by simp [σ]
  let φ := liftCircleHomeoZero σ hσ0
  have hφ_mono : StrictMono φ := liftCircleHomeoZero_strictMono σ hσ0
  have hφ_coe := liftCircleHomeoZero_coe σ hσ0
  let isPres : Bool :=
    decide (∀ t : Icc (0 : ℝ) 1, ((φ t).1 : UnitAddCircle) = σ (t.1 : UnitAddCircle))
  let ψ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t ↦
    if isPres then φ t
    else ⟨(1 : ℝ) - (φ t).1, sub_nonneg.mpr (φ t).2.2, sub_le_self (1 : ℝ) (φ t).2.1⟩
  have hψ_coe : ∀ t : Icc (0 : ℝ) 1, ((ψ t).1 : UnitAddCircle) = σ (t.1 : UnitAddCircle) := by
    intro t
    dsimp [ψ]
    by_cases hp : isPres = true
    · simp only [hp, ↓reduceIte]
      exact (of_decide_eq_true hp) t
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rcases hφ_coe with hl | hr
      · exact False.elim (hp (decide_eq_true hl))
      · exact hr t
  have hψ_surj : Function.Surjective ψ := by
    intro w
    dsimp [ψ]
    by_cases hp : isPres = true
    · simp only [hp, ↓reduceIte]
      exact φ.surjective w
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨t, ht⟩ := φ.surjective
        ⟨(1 : ℝ) - w.1, sub_nonneg.mpr w.2.2, sub_le_self (1 : ℝ) w.2.1⟩
      refine ⟨t, Subtype.ext ?_⟩
      have : (φ t).1 = 1 - w.1 := congrArg Subtype.val ht
      linarith
  have hψ_image : ∀ u v : Icc (0 : ℝ) 1,
      (fun t : Icc (0 : ℝ) 1 ↦ (ψ t).1) '' Icc (min u v) (max u v) =
        Icc (min (ψ u).1 (ψ v).1) (max (ψ u).1 (ψ v).1) := by
    intro u v
    dsimp [ψ]
    by_cases hp : isPres = true
    · simp only [hp, ↓reduceIte]
      ext z
      simp only [mem_image, mem_Icc, min_le_iff, le_max_iff]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rcases ht1 with h1 | h1
          · exact Or.inl (hφ_mono.monotone h1)
          · exact Or.inr (hφ_mono.monotone h1)
        · rcases ht2 with h2 | h2
          · exact Or.inl (hφ_mono.monotone h2)
          · exact Or.inr (hφ_mono.monotone h2)
      · rintro ⟨hz1, hz2⟩
        have hz_mem : z ∈ Icc (0 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rcases hz1 with h1 | h1
            · exact (φ u).2.1.trans h1
            · exact (φ v).2.1.trans h1
          · rcases hz2 with h2 | h2
            · exact h2.trans (φ u).2.2
            · exact h2.trans (φ v).2.2
        obtain ⟨t, ht⟩ := φ.surjective ⟨z, hz_mem⟩
        have ht_val : (φ t).1 = z := congrArg Subtype.val ht
        refine ⟨t, ⟨?_, ?_⟩, ht_val⟩
        · rcases hz1 with h1 | h1
          · exact Or.inl (hφ_mono.le_iff_le.mp (by rw [← Subtype.coe_le_coe, ht_val]; exact h1))
          · exact Or.inr (hφ_mono.le_iff_le.mp (by rw [← Subtype.coe_le_coe, ht_val]; exact h1))
        · rcases hz2 with h2 | h2
          · exact Or.inl (hφ_mono.le_iff_le.mp (by rw [← Subtype.coe_le_coe, ht_val]; exact h2))
          · exact Or.inr (hφ_mono.le_iff_le.mp (by rw [← Subtype.coe_le_coe, ht_val]; exact h2))
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      ext z
      simp only [mem_image, mem_Icc, min_le_iff, le_max_iff]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rcases ht2 with h2 | h2
          · exact Or.inl (sub_le_sub_left (Subtype.coe_le_coe.mpr (hφ_mono.monotone h2)) (1 : ℝ))
          · exact Or.inr (sub_le_sub_left (Subtype.coe_le_coe.mpr (hφ_mono.monotone h2)) (1 : ℝ))
        · rcases ht1 with h1 | h1
          · exact Or.inl (sub_le_sub_left (Subtype.coe_le_coe.mpr (hφ_mono.monotone h1)) (1 : ℝ))
          · exact Or.inr (sub_le_sub_left (Subtype.coe_le_coe.mpr (hφ_mono.monotone h1)) (1 : ℝ))
      · rintro ⟨hz1, hz2⟩
        have hz_mem : z ∈ Icc (0 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rcases hz1 with h1 | h1
            · exact (sub_nonneg.mpr (φ u).2.2).trans h1
            · exact (sub_nonneg.mpr (φ v).2.2).trans h1
          · rcases hz2 with h2 | h2
            · exact h2.trans (sub_le_self (1 : ℝ) (φ u).2.1)
            · exact h2.trans (sub_le_self (1 : ℝ) (φ v).2.1)
        obtain ⟨t, ht⟩ := φ.surjective
          ⟨(1 : ℝ) - z, sub_nonneg.mpr hz_mem.2, sub_le_self (1 : ℝ) hz_mem.1⟩
        have ht_val : 1 - (φ t).1 = z := by
          have : (φ t).1 = 1 - z := congrArg Subtype.val ht
          linarith
        refine ⟨t, ⟨?_, ?_⟩, ht_val⟩
        · rcases hz2 with h2 | h2
          · exact Or.inl (hφ_mono.le_iff_le.mp (by rw [← Subtype.coe_le_coe]; linarith))
          · exact Or.inr (hφ_mono.le_iff_le.mp (by rw [← Subtype.coe_le_coe]; linarith))
        · rcases hz1 with h1 | h1
          · exact Or.inl (hφ_mono.le_iff_le.mp (by rw [← Subtype.coe_le_coe]; linarith))
          · exact Or.inr (hφ_mono.le_iff_le.mp (by rw [← Subtype.coe_le_coe]; linarith))
  let s₀_circ : UnitAddCircle := τ a₀ - b₀
  let s₀ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 s₀_circ : ℝ)
  have hs₀_ico : s₀ ∈ Ico (0 : ℝ) 1 := by
    simpa [s₀] using (AddCircle.equivIco (1 : ℝ) 0 s₀_circ).2
  have hs₀_coe : (s₀ : UnitAddCircle) = s₀_circ := AddCircle.coe_equivIco
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs₀_ico
  have hf_s₀ : circleExcursion f s₀ = 0 := by
    rw [circleExcursion_def, hs₀_coe]
    dsimp only [b₀, s₀_circ]
    rw [add_sub_cancel, hmin_eq, sub_self]
  have hval_eq : ∀ t : Icc (0 : ℝ) 1,
      circleExcursion g t.1 =
        cyclicShift (circleExcursion f) s₀ (ψ t).1 := by
    intro t
    have h1 : circleExcursion g t.1 =
        f (b₀ + (s₀ : UnitAddCircle) + ((ψ t).1 : UnitAddCircle)) - f b₀ := by
      simp only [circleExcursion_def, g, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        hψ_coe, hs₀_coe, s₀_circ, σ, Homeomorph.trans_apply, Homeomorph.coe_addLeft]
      congr 2
      abel
    rw [h1]
    dsimp [cyclicShift, b₀]
    split_ifs
    · simp [circleExcursion_def, add_assoc]
    · have hper : ((s₀ + (ψ t).1 - 1 : ℝ) : UnitAddCircle) =
          (s₀ : UnitAddCircle) + ((ψ t).1 : UnitAddCircle) := by
        calc ((s₀ + (ψ t).1 - 1 : ℝ) : UnitAddCircle)
            = ((s₀ + (ψ t).1 - 1 + 1 : ℝ) : UnitAddCircle) := by
              rw [AddCircle.coe_add (p := (1 : ℝ)) (s₀ + (ψ t).1 - 1) 1,
                AddCircle.coe_period, add_zero]
          _ = ((s₀ + (ψ t).1 : ℝ) : UnitAddCircle) := by ring_nf
          _ = (s₀ : UnitAddCircle) + ((ψ t).1 : UnitAddCircle) :=
              AddCircle.coe_add (p := (1 : ℝ)) s₀ (ψ t).1
      simp [circleExcursion_def, hper, add_assoc]
  have hdist_ψ : ∀ u v : Icc (0 : ℝ) 1,
      dist (Metric.contourTreeMk
          (isExcursion_cyclicShift (isExcursion_circleExcursion f) hs₀ hf_s₀).continuousOn (ψ u))
        (Metric.contourTreeMk
          (isExcursion_cyclicShift (isExcursion_circleExcursion f) hs₀ hf_s₀).continuousOn (ψ v)) =
      dist (circleTreeProj g u) (circleTreeProj g v) := by
    intro u v
    rw [Metric.dist_contourTreeMk, dist_circleTreeProj, Metric.contourDist_def,
      Metric.contourDist_def, hval_eq u, hval_eq v]
    congr 2
    simp only [Metric.contourInf_def]
    congr 1
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw_mem : w ∈ Icc (0 : ℝ) 1 :=
        ⟨(le_min (ψ u).2.1 (ψ v).2.1).trans hw.1, hw.2.trans (max_le (ψ u).2.2 (ψ v).2.2)⟩
      have hw_img : w ∈ (fun t : Icc (0 : ℝ) 1 ↦ (ψ t).1) '' Icc (min u v) (max u v) := by
        rw [hψ_image u v]
        exact hw
      rcases hw_img with ⟨t, ht, htw⟩
      dsimp only at htw
      exact ⟨t.1, ht, by rw [hval_eq t, htw]⟩
    · rintro ⟨r, hr, rfl⟩
      have hr_mem : r ∈ Icc (0 : ℝ) 1 :=
        ⟨(le_min u.2.1 v.2.1).trans hr.1, hr.2.trans (max_le u.2.2 v.2.2)⟩
      refine ⟨(ψ ⟨r, hr_mem⟩).1, ?_, (hval_eq ⟨r, hr_mem⟩).symm⟩
      rw [← hψ_image u v]
      exact ⟨⟨r, hr_mem⟩, hr, rfl⟩
  let hcs_tree := contourTree_cyclicShift_isometry (isExcursion_circleExcursion f) hs₀ hf_s₀
  let fwd : CircleTree g →
      Metric.ContourTree (cyclicShift (circleExcursion f) s₀)
        (isExcursion_cyclicShift (isExcursion_circleExcursion f) hs₀ hf_s₀).continuousOn :=
    fun x ↦ Metric.contourTreeMk _ (ψ (Classical.choose (Metric.surjective_contourTreeMk _ x)))
  have hfwd_mk : ∀ u : Icc (0 : ℝ) 1,
      fwd (circleTreeProj g u) = Metric.contourTreeMk _ (ψ u) := by
    intro u
    have hu := Classical.choose_spec (Metric.surjective_contourTreeMk _ (circleTreeProj g u))
    rw [← dist_eq_zero, hdist_ψ]
    exact dist_eq_zero.mpr hu
  have hfwd_isom : Isometry fwd := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    obtain ⟨u, rfl⟩ := Metric.surjective_contourTreeMk _ x
    obtain ⟨v, rfl⟩ := Metric.surjective_contourTreeMk _ y
    change dist (fwd (circleTreeProj g u)) (fwd (circleTreeProj g v)) =
      dist (circleTreeProj g u) (circleTreeProj g v)
    rw [hfwd_mk u, hfwd_mk v]
    exact hdist_ψ u v
  have hfwd_surj : Function.Surjective fwd := by
    intro y
    obtain ⟨w, rfl⟩ := Metric.surjective_contourTreeMk _ y
    obtain ⟨u, rfl⟩ := hψ_surj w
    exact ⟨circleTreeProj g u, hfwd_mk u⟩
  exact IsometryEquiv.trans
    { toEquiv := Equiv.ofBijective fwd ⟨hfwd_isom.injective, hfwd_surj⟩
      isometry_toFun := hfwd_isom }
    hcs_tree

/-! ### 3. Proposition 2.6(1): Hölder Continuity Implies Finite $(1/\alpha)$-Variation -/

/-- A continuous circle mapping $f \in C(\mathbb{S}^1)$ has finite $p$-variation if its shifted
excursion has finite $p$-variation on $[0, 1]$. -/
def HasFiniteCirclePVariation (p : ℝ) (f : C(UnitAddCircle, ℝ)) : Prop :=
  HasFinitePVariationOn p (circleExcursion f) (Icc 0 1)

theorem hasFiniteCirclePVariation_def (p : ℝ) (f : C(UnitAddCircle, ℝ)) :
    HasFiniteCirclePVariation p f = HasFinitePVariationOn p (circleExcursion f) (Icc 0 1) := by
  unfold HasFiniteCirclePVariation
  rfl

@[simp]
theorem hasFiniteCirclePVariation_iff {p : ℝ} {f : C(UnitAddCircle, ℝ)} :
    HasFiniteCirclePVariation p f ↔ HasFinitePVariationOn p (circleExcursion f) (Icc 0 1) := by
  unfold HasFiniteCirclePVariation
  rfl

/-- **Proposition 2.6(1)**: if $f \in C(\mathbb{S}^1)$ is
$\alpha$-Hölder ($0 < \alpha$), then $f \circ \tau$ has finite $(1/\alpha)$-variation for
every homeomorphism $\tau \colon \mathbb{S}^1 \to \mathbb{S}^1$. -/
theorem holder_circlePVariation_invariant {C : ℝ≥0} {α : ℝ≥0} (hα0 : 0 < α)
    {f : C(UnitAddCircle, ℝ)} (hf : HolderWith C α f) (τ : UnitAddCircle ≃ₜ UnitAddCircle) :
    HasFiniteCirclePVariation (1 / (α : ℝ)) (f.comp ⟨τ, τ.continuous⟩) := by
  classical
  let g : C(UnitAddCircle, ℝ) := f.comp ⟨τ, τ.continuous⟩
  let a₀ := circleMinPoint g
  let σ : UnitAddCircle ≃ₜ UnitAddCircle :=
    (Homeomorph.addLeft a₀).trans (τ.trans (Homeomorph.addLeft (-τ a₀)))
  have hσ0 : σ 0 = 0 := by simp [σ]
  let φ := liftCircleHomeoZero σ hσ0
  have hφ_mono : StrictMono φ := liftCircleHomeoZero_strictMono σ hσ0
  have hφ_coe := liftCircleHomeoZero_coe σ hσ0
  let k : ℝ → ℝ := fun s ↦ f (τ a₀ + (s : UnitAddCircle)) - f (τ a₀)
  have hk_holder : HolderOnWith C α k (Icc 0 1) := by
    intro s _ t _
    dsimp [k]
    rw [edist_dist, dist_sub_right, ← edist_dist]
    refine (hf (τ a₀ + (s : UnitAddCircle)) (τ a₀ + (t : UnitAddCircle))).trans ?_
    gcongr
    rw [edist_add_left]
    have hle : dist (s : UnitAddCircle) (t : UnitAddCircle) ≤ |s - t| := by
      rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      simpa using round_le (s - t) 0
    simpa [edist_dist, Real.dist_eq] using ENNReal.ofReal_le_ofReal hle
  have hk_fv : HasFinitePVariationOn (1 / (α : ℝ)) k (Icc 0 1) :=
    hk_holder.hasFinitePVariationOn_Icc hα0
  let clamp : ℝ → Icc (0 : ℝ) 1 := fun t ↦
    ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let isPres : Bool :=
    decide (∀ t : Icc (0 : ℝ) 1, ((φ t).1 : UnitAddCircle) = σ (t.1 : UnitAddCircle))
  have hcongr : EqOn (circleExcursion g)
      (fun t ↦ k (if isPres then (φ (clamp t)).1 else (1 : ℝ) - (φ (clamp t)).1)) (Icc 0 1) := by
    intro t ht
    have hclamp : clamp t = ⟨t, ht⟩ := by
      ext
      dsimp only [clamp]
      rw [min_eq_right ht.2, max_eq_right ht.1]
    dsimp only
    rw [hclamp]
    have h1 : circleExcursion g t = f (τ a₀ + σ (t : UnitAddCircle)) - f (τ a₀) := by
      simp only [circleExcursion_def, g, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        σ, Homeomorph.trans_apply, Homeomorph.coe_addLeft]
      congr 2
      abel
    rw [h1]
    dsimp [k]
    by_cases hp : isPres = true
    · simp only [hp, ↓reduceIte, (of_decide_eq_true hp) ⟨t, ht⟩]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rcases hφ_coe with hl | hr
      · exact False.elim (hp (decide_eq_true hl))
      · rw [hr ⟨t, ht⟩]
  rw [hasFiniteCirclePVariation_iff, hasFinitePVariationOn_congr hcongr]
  by_cases hp : isPres = true
  · simp only [hp, ↓reduceIte]
    let m : ℝ → ℝ := fun t ↦ (φ (clamp t)).1
    have hm_mono : MonotoneOn m (Icc 0 1) := by
      intro x _ y _ hxy
      have hle : clamp x ≤ clamp y := by
        rw [← Subtype.coe_le_coe]
        exact max_le_max_left 0 (min_le_min_left 1 hxy)
      exact hφ_mono.monotone hle
    have hm_maps : MapsTo m (Icc 0 1) (Icc 0 1) := fun x _ ↦ (φ (clamp x)).2
    rw [hasFinitePVariationOn_iff]
    exact ne_of_lt
      (lt_of_le_of_lt (ePVariationOn.comp_le_of_monotoneOn k m hm_mono hm_maps) hk_fv.lt_top)
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    let m : ℝ → ℝ := fun t ↦ (1 : ℝ) - (φ (clamp t)).1
    have hm_anti : AntitoneOn m (Icc 0 1) := by
      intro x _ y _ hxy
      have hle : clamp x ≤ clamp y := by
        rw [← Subtype.coe_le_coe]
        exact max_le_max_left 0 (min_le_min_left 1 hxy)
      exact sub_le_sub_left (Subtype.coe_le_coe.mpr (hφ_mono.monotone hle)) (1 : ℝ)
    have hm_maps : MapsTo m (Icc 0 1) (Icc 0 1) := fun x _ ↦ by
      have hp' := (φ (clamp x)).2
      exact ⟨sub_nonneg.mpr hp'.2, sub_le_self (1 : ℝ) hp'.1⟩
    rw [hasFinitePVariationOn_iff]
    exact ne_of_lt
      (lt_of_le_of_lt (ePVariationOn.comp_le_of_antitoneOn k m hm_anti hm_maps) hk_fv.lt_top)

end Papers.arxiv_2401_08479
