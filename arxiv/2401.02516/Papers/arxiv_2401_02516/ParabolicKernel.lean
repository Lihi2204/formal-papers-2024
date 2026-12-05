/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Yuanyuan Shi, Iasson Karafyllis,
   Miroslav Krstic, James B. Rawlings, "Moving-Horizon Estimators for Hyperbolic and Parabolic
   PDEs in 1-D", arXiv:2401.02516 (v1), https://arxiv.org/abs/2401.02516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2401_02516.Defs

import PaperLib.Analysis.Calculus.PlanarPartial
import PaperLib.Analysis.IntegralEquation.Volterra.Regularity
import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
import PaperLib.Analysis.IntegralEquation.Volterra.TriangularInversion
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2401_02516.ParabolicGoursat
import Papers.arxiv_2401_02516.ParabolicGoursatHelpers
import Papers.arxiv_2401_02516.ParabolicGoursatUnique

/-!
# Parabolic Backstepping Kernel and Dual Inverse Kernel PDE (`arXiv:2401.02516`)

This module proves Theorem 4 (`existsUnique_parabolicKernel`) for the parabolic backstepping
kernel $k(x, y)$ on $\mathcal{T} = \{(x, y) : 0 \le y \le x \le 1\}$, and establishes the $C^2$,
a priori bound, dual Goursat PDE, and boundary derivative identity for its Volterra resolvent
inverse kernel $l(x, y) = \mathrm{scalarVolterraResolvent}\ k\ x\ y$.

## Main declarations

* `Papers.arxiv_2401_02516.parabolicKernel`,
  `Papers.arxiv_2401_02516.parabolicKernel_spec`,
  `Papers.arxiv_2401_02516.parabolicKernel_eq`,
  `Papers.arxiv_2401_02516.parabolicKernel_abs_le`,
  `Papers.arxiv_2401_02516.parabolicKernel_abs_le_one`,
  `Papers.arxiv_2401_02516.existsUnique_parabolicKernel` (**Theorem 4**).
* `Papers.arxiv_2401_02516.parabolicInvKernel`,
  `Papers.arxiv_2401_02516.parabolicInvKernel_def`,
  `Papers.arxiv_2401_02516.parabolicInvKernel_apply`,
  `Papers.arxiv_2401_02516.contDiffOn_two_parabolicInvKernel`,
  `Papers.arxiv_2401_02516.parabolicInvKernel_abs_le`,
  `Papers.arxiv_2401_02516.parabolicInvKernel_pde`,
  `Papers.arxiv_2401_02516.parabolicInvKernel_at_one_eq`,
  `Papers.arxiv_2401_02516.parabolicInvKernel_fst_at_one_eq`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v1`, Section III):
  * Goursat PDE `\label{eq:parabolicKernelCond1}`--`\label{eq:parabolicKernelCond3}`,
    Theorem 4 (`\label{eq:parabolicKernelBound}`, L389-395).
  * Inverse kernel and bound (`\label{eq:parabolicInvKernelBound}`, L398-405).

## Formalization Notes

* `parabolicInvKernel_fst_at_one_eq` proves $l_x(1, 1) = k_x(1, 1) + k(1, 1)^2$, whereas
  `\eqref{eq:parabolicTarget1}` (L492) writes $-k(1, 1) l(1, x) U(t)$ instead of
  $-l_x(1, x) U(t)$ (formalized in `Papers.arxiv_2401_02516.ParabolicBackstepping`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ContDiff Real

/-! ### 1. Parabolic Backstepping Kernel and Theorem 4 -/

section ParabolicKernelThm4

/-- Canonical parabolic backstepping kernel $k(x, y)$ solving `IsParabolicKernelPDE lam k` on
$\mathcal{T} = \{(x, y) : 0 \le y \le x \le 1\}$ when $\lambda \in C^1([0, 1])$ (and taking the
totalized fallback `0` otherwise). -/
def parabolicKernel (lam : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  @dite (ℝ → ℝ → ℝ) (ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) (Classical.propDecidable _)
    (fun h ↦ goursatSquarePullback (fun _ ↦ 0) (Classical.choose (exists_c1_extension_unit h))
      (Classical.choose (exists_c1_extension_unit h)))
    (fun _ _ _ ↦ 0)

/-- The canonical kernel `parabolicKernel lam` satisfies `IsParabolicKernelPDE lam` whenever
$\lambda \in C^1([0, 1])$. -/
theorem parabolicKernel_spec {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    IsParabolicKernelPDE lam (parabolicKernel lam) := by
  classical
  have hdef : parabolicKernel lam =
      goursatSquarePullback (fun _ ↦ 0) (Classical.choose (exists_c1_extension_unit hlam))
        (Classical.choose (exists_c1_extension_unit hlam)) := by
    dsimp only [parabolicKernel]; split_ifs; rfl
  rw [hdef]
  obtain ⟨hext, hlamExt⟩ := Classical.choose_spec (exists_c1_extension_unit hlam)
  obtain ⟨hK_c2, hK_pde, hK_zero, hK_diag⟩ :=
    goursatSquarePullback_props contDiff_const hlamExt hlamExt
  refine ⟨hK_c2.mono triangleIcc_subset_goursatSquare, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hx, hy⟩ := fderivWithin_second_triangleIcc_eq_partial hK_c2 hp
    rw [hx, hy, hK_pde p (triangleIcc_subset_goursatSquare hp)]
    have hp2 : p.2 ∈ Icc (0 : ℝ) 1 := (triangleIcc_subset_prod 0 1 hp).2
    rw [zero_add, hext hp2]
  · intro x hx
    exact hK_zero x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    rw [hK_diag x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    congr 1
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    exact hext ⟨hy.1, hy.2.trans hx.2⟩

/-- Any $C^2(\mathcal{T})$ solution of `IsParabolicKernelPDE lam k` agrees with
`parabolicKernel lam` on $\mathcal{T}$. -/
theorem parabolicKernel_eq {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    {k : ℝ → ℝ → ℝ} (hk : IsParabolicKernelPDE lam k) :
    ∀ p ∈ triangleIcc (0 : ℝ) 1, k p.1 p.2 = parabolicKernel lam p.1 p.2 :=
  isParabolicKernelPDE_unique lam hlam.continuousOn hk (parabolicKernel_spec hlam)

/-- Sharp a priori kernel bound (`eq:parabolicKernelBound`): for all $(x, y) \in \mathcal{T}$,
$|k(x, y)| \le \bar{\lambda} \mathrm{e}^{2 \bar{\lambda} x}$. -/
theorem parabolicKernel_abs_le {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    {p : ℝ × ℝ} (hp : p ∈ triangleIcc (0 : ℝ) 1) :
    |parabolicKernel lam p.1 p.2| ≤ lamBar lam * Real.exp (2 * lamBar lam * p.1) := by
  classical
  have hdef : parabolicKernel lam =
      goursatSquarePullback (fun _ ↦ 0) (Classical.choose (exists_c1_extension_unit hlam))
        (Classical.choose (exists_c1_extension_unit hlam)) := by
    dsimp only [parabolicKernel]; split_ifs; rfl
  rw [hdef]
  obtain ⟨hext, hlamExt⟩ := Classical.choose_spec (exists_c1_extension_unit hlam)
  exact goursatKernel_sharp_bound hlam.continuousOn hlamExt hext p hp

/-- Uniform bound $|k(x, y)| \le \bar{\lambda} \mathrm{e}^{2 \bar{\lambda}}$ on $\mathcal{T}$. -/
theorem parabolicKernel_abs_le_one {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    {p : ℝ × ℝ} (hp : p ∈ triangleIcc (0 : ℝ) 1) :
    |parabolicKernel lam p.1 p.2| ≤ lamBar lam * Real.exp (2 * lamBar lam) := by
  have hp1 := (mem_triangleIcc.1 hp).2.2
  have hL := lamBar_nonneg hlam.continuousOn
  calc |parabolicKernel lam p.1 p.2|
      ≤ lamBar lam * Real.exp (2 * lamBar lam * p.1) := parabolicKernel_abs_le hlam hp
    _ ≤ lamBar lam * Real.exp (2 * lamBar lam) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hL
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ 2 * lamBar lam)

/-- **Theorem 4** (`eq:parabolicKernelBound`, L389-395): for every $\lambda \in C^1([0, 1])$,
the Goursat PDE problem `IsParabolicKernelPDE lam k` has a unique $C^2(\mathcal{T})$ solution,
and it obeys $|k(x, y)| \le \bar{\lambda} e^{2 \bar{\lambda} x}$ on $\mathcal{T}$. -/
theorem existsUnique_parabolicKernel {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    ∃ k : ℝ → ℝ → ℝ, IsParabolicKernelPDE lam k ∧
      (∀ p ∈ triangleIcc (0 : ℝ) 1, |k p.1 p.2| ≤ lamBar lam * Real.exp (2 * lamBar lam * p.1)) ∧
      (∀ k' : ℝ → ℝ → ℝ, IsParabolicKernelPDE lam k' →
        ∀ p ∈ triangleIcc (0 : ℝ) 1, k' p.1 p.2 = k p.1 p.2) :=
  ⟨parabolicKernel lam, parabolicKernel_spec hlam,
    fun _ hp ↦ parabolicKernel_abs_le hlam hp,
    fun _ hk' p hp ↦ parabolicKernel_eq hlam hk' p hp⟩

end ParabolicKernelThm4

/-! ### 2. Inverse Backstepping Kernel, Dual Goursat PDE, and Boundary Derivative -/

section InverseKernelAndDualPDE

/-- Canonical inverse parabolic backstepping kernel $l(x, y)$, defined as the scalar Volterra
resolvent of `parabolicKernel lam` on $\mathcal{T}$. -/
def parabolicInvKernel (lam : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  scalarVolterraResolvent (parabolicKernel lam)

/-- Definitional formula for `parabolicInvKernel`. -/
theorem parabolicInvKernel_def (lam : ℝ → ℝ) :
    parabolicInvKernel lam = scalarVolterraResolvent (parabolicKernel lam) := by rfl

/-- Pointwise evaluation formula for `parabolicInvKernel`. -/
@[simp, grind =]
theorem parabolicInvKernel_apply (lam : ℝ → ℝ) (x y : ℝ) :
    parabolicInvKernel lam x y = scalarVolterraResolvent (parabolicKernel lam) x y := by rfl

/-- $C^2(\mathcal{T})$ regularity of the inverse kernel `parabolicInvKernel lam`. -/
theorem contDiffOn_two_parabolicInvKernel {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (parabolicInvKernel lam).uncurry (triangleIcc 0 1) :=
  contDiffOn_two_scalarVolterraResolvent zero_lt_one (parabolicKernel_spec hlam).c2

/-- Exponential a priori bound (`eq:parabolicInvKernelBound`) on $\mathcal{T}$:
$|l(x, y)| \le (\bar{\lambda} \mathrm{e}^{2 \bar{\lambda}})
\exp(\bar{\lambda} \mathrm{e}^{2 \bar{\lambda}})$. -/
theorem parabolicInvKernel_abs_le {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1))
    {p : ℝ × ℝ} (hp : p ∈ triangleIcc (0 : ℝ) 1) :
    |parabolicInvKernel lam p.1 p.2| ≤
      (lamBar lam * Real.exp (2 * lamBar lam)) *
        Real.exp (lamBar lam * Real.exp (2 * lamBar lam)) := by
  let K : ℝ := lamBar lam * Real.exp (2 * lamBar lam)
  have hK0 : 0 ≤ K := mul_nonneg (lamBar_nonneg hlam.continuousOn) (Real.exp_pos _).le
  have h1 := abs_scalarVolterraResolvent_le (parabolicKernel_spec hlam).c2.continuousOn
    (fun _ hq ↦ parabolicKernel_abs_le_one hlam hq) hp
  have hdiff : p.1 - p.2 ≤ 1 := by
    have hm := mem_triangleIcc.1 hp; linarith
  calc |parabolicInvKernel lam p.1 p.2|
      ≤ K * Real.exp (K * (p.1 - p.2)) := h1
    _ ≤ K * Real.exp K := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiff hK0)) hK0

/-- Boundary derivative identity at $(1, 1)$:
$l_x(1, 1) = k_x(1, 1) + k(1, 1)^2$. -/
theorem parabolicInvKernel_fst_at_one_eq {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, 1) (1, 0) =
      fderivWithin ℝ (parabolicKernel lam).uncurry (triangleIcc 0 1) (1, 1) (1, 0) +
        parabolicKernel lam 1 1 ^ 2 := by
  have h11 : ((1 : ℝ), (1 : ℝ)) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2 (by norm_num)
  have hk := parabolicKernel_spec hlam
  have hfd := fderivWithin_scalarVolterraResolvent_fst zero_lt_one (hk.c2.of_le one_le_two) h11
  have hsub := scalarVolterraResolvent_sub_eq_right hk.c2.continuousOn h11
  simp only [intervalIntegral.integral_same] at hfd hsub
  have hl11 : scalarVolterraResolvent (parabolicKernel lam) 1 1 = parabolicKernel lam 1 1 :=
    sub_eq_zero.1 hsub
  rw [parabolicInvKernel_def, hfd, hl11, add_zero, sq]

/-- Resolvent action on the boundary gain $p_1(x) = k(1, x)$:
$l(1, x) = k(1, x) + \int_x^1 l(y, x) k(1, y)\,dy$ for $x \in [0, 1]$. -/
theorem parabolicInvKernel_at_one_eq {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    parabolicInvKernel lam 1 x =
      parabolicObsGain (parabolicKernel lam) x +
        volterraUpperIntegral (parabolicInvKernel lam) 1
          (parabolicObsGain (parabolicKernel lam)) x := by
  have h1x : (1, x) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  have hsub := scalarVolterraResolvent_sub_eq_right (parabolicKernel_spec hlam).c2.continuousOn h1x
  rw [parabolicInvKernel_def, parabolicObsGain_apply, volterraUpperIntegral_apply]
  have hint : (∫ τ in x..1, parabolicKernel lam 1 τ *
      scalarVolterraResolvent (parabolicKernel lam) τ x) =
      ∫ y in x..1, scalarVolterraResolvent (parabolicKernel lam) y x * parabolicKernel lam 1 y :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  simp only [parabolicObsGain_apply]
  linarith [hsub, hint]

private lemma mem_thick_iff {δ x y : ℝ} :
    (x, y) ∈ Metric.thickening δ (triangleIcc (0 : ℝ) 1) ↔
      ∃ q ∈ triangleIcc (0 : ℝ) 1, |x - q.1| < δ ∧ |y - q.2| < δ := by
  simp only [Metric.mem_thickening_iff, Prod.dist_eq, Real.dist_eq, sup_lt_iff]

private lemma exists_thick_triangle :
    ∃ δ > 0, δ ≤ 1 / 8 ∧ Metric.thickening δ (triangleIcc (0 : ℝ) 1) ⊆ goursatSquare := by
  obtain ⟨δ', hδ', hsub⟩ := (isCompact_triangleIcc (0 : ℝ) 1).exists_thickening_subset_open
    isOpen_goursatSquare triangleIcc_subset_goursatSquare
  exact ⟨min δ' (1 / 8), lt_min hδ' (by norm_num), min_le_right _ _,
    (Metric.thickening_mono (min_le_left _ _) _).trans hsub⟩

private lemma exists_thick_box {δ x y : ℝ}
    (hp : (x, y) ∈ Metric.thickening δ (triangleIcc (0 : ℝ) 1)) :
    ∃ r > 0, ∃ A B : ℝ, Icc (x - r) (x + r) ⊆ Icc A B ∧ Icc (y - r) (y + r) ⊆ Icc A B ∧
      Icc A B ∈ 𝓝 x ∧ Icc A B ∈ 𝓝 y ∧
      (∀ t ∈ Icc (x - r) (x + r), ∀ s ∈ Icc (y - r) (y + r), ∀ τ ∈ Icc A B,
        (t, τ) ∈ Metric.thickening δ (triangleIcc (0 : ℝ) 1) ∧
          (τ, s) ∈ Metric.thickening δ (triangleIcc (0 : ℝ) 1)) := by
  obtain ⟨q, hq, hx, hy⟩ := mem_thick_iff.1 hp
  have hqm := mem_triangleIcc.1 hq
  let r : ℝ := min (δ - |x - q.1|) (δ - |y - q.2|) / 2
  have hr : 0 < r := by
    have h1 : 0 < δ - |x - q.1| := sub_pos.2 hx
    have h2 : 0 < δ - |y - q.2| := sub_pos.2 hy
    dsimp only [r]; positivity
  let A : ℝ := min x y - r; let B : ℝ := max x y + r
  have hrx : r < δ - |x - q.1| := by
    dsimp only [r]; linarith [min_le_left (δ - |x - q.1|) (δ - |y - q.2|)]
  have hry : r < δ - |y - q.2| := by
    dsimp only [r]; linarith [min_le_right (δ - |x - q.1|) (δ - |y - q.2|)]
  have hx_lt : ∀ t ∈ Icc (x - r) (x + r), |t - q.1| < δ := fun t ht ↦ by
    rw [abs_lt]; constructor <;>
      linarith [ht.1, ht.2, le_abs_self (x - q.1), neg_le_abs (x - q.1), hrx]
  have hy_lt : ∀ s ∈ Icc (y - r) (y + r), |s - q.2| < δ := fun s hs ↦ by
    rw [abs_lt]; constructor <;>
      linarith [hs.1, hs.2, le_abs_self (y - q.2), neg_le_abs (y - q.2), hry]
  have hτ_mem : ∀ τ ∈ Icc A B, ∃ τ₀, q.2 ≤ τ₀ ∧ τ₀ ≤ q.1 ∧ |τ - τ₀| < δ := fun τ hτ ↦ by
    let τ₀ : ℝ := (projIcc q.2 q.1 hqm.2.1 τ : ℝ)
    refine ⟨τ₀, (projIcc q.2 q.1 hqm.2.1 τ).2.1, (projIcc q.2 q.1 hqm.2.1 τ).2.2, ?_⟩
    rw [abs_lt]
    rcases lt_or_ge τ q.2 with h1 | h1
    · have hτ0 : τ₀ = q.2 := by simp [τ₀, projIcc_of_le_left hqm.2.1 h1.le]
      have hmin : q.2 - δ + r < min x y := lt_min
        (by linarith [hqm.2.1, neg_le_abs (x - q.1), hrx])
        (by linarith [neg_le_abs (y - q.2), hry])
      rw [hτ0]; dsimp only [A] at hτ; constructor <;> linarith [hτ.1]
    · rcases lt_or_ge q.1 τ with h2 | h2
      · have hτ0 : τ₀ = q.1 := by simp [τ₀, projIcc_of_right_le hqm.2.1 h2.le]
        have hmax : max x y < q.1 + δ - r := max_lt
          (by linarith [le_abs_self (x - q.1), hrx])
          (by linarith [hqm.2.1, le_abs_self (y - q.2), hry])
        rw [hτ0]; dsimp only [B] at hτ; constructor <;> linarith [hτ.2]
      · have hτ0 : τ₀ = τ := by simp [τ₀, projIcc_of_mem hqm.2.1 ⟨h1, h2⟩]
        rw [hτ0, sub_self]; constructor <;> linarith [abs_nonneg (x - q.1)]
  refine ⟨r, hr, A, B,
    fun t ht ↦ ⟨by dsimp only [A]; linarith [ht.1, min_le_left x y],
      by dsimp only [B]; linarith [ht.2, le_max_left x y]⟩,
    fun s hs ↦ ⟨by dsimp only [A]; linarith [hs.1, min_le_right x y],
      by dsimp only [B]; linarith [hs.2, le_max_right x y]⟩,
    Icc_mem_nhds (by dsimp only [A]; linarith [min_le_left x y])
      (by dsimp only [B]; linarith [le_max_left x y]),
    Icc_mem_nhds (by dsimp only [A]; linarith [min_le_right x y])
      (by dsimp only [B]; linarith [le_max_right x y]),
    fun t ht s hs τ hτ ↦ ?_⟩
  obtain ⟨τ₀, hτ1, hτ2, hτd⟩ := hτ_mem τ hτ
  have hq1 : (q.1, τ₀) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2 ⟨hqm.1.trans hτ1, hτ2, hqm.2.2⟩
  have hq2 : (τ₀, q.2) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2 ⟨hqm.1, hτ1, hτ2.trans hqm.2.2⟩
  exact ⟨mem_thick_iff.2 ⟨(q.1, τ₀), hq1, hx_lt t ht, hτd⟩,
    mem_thick_iff.2 ⟨(τ₀, q.2), hq2, hτd, hy_lt s hs⟩⟩

private lemma thick_diag {δ x y : ℝ}
    (hp : (x, y) ∈ Metric.thickening δ (triangleIcc (0 : ℝ) 1)) :
    (x, x) ∈ Metric.thickening δ (triangleIcc (0 : ℝ) 1) ∧
      (y, y) ∈ Metric.thickening δ (triangleIcc (0 : ℝ) 1) := by
  obtain ⟨q, hq, hx, hy⟩ := mem_thick_iff.1 hp
  have hqm := mem_triangleIcc.1 hq
  exact ⟨mem_thick_iff.2 ⟨(q.1, q.1), mem_triangleIcc.2 ⟨hqm.1.trans hqm.2.1, le_rfl, hqm.2.2⟩,
      hx, hx⟩,
    mem_thick_iff.2 ⟨(q.2, q.2), mem_triangleIcc.2 ⟨hqm.1, le_rfl, hqm.2.1.trans hqm.2.2⟩,
      hy, hy⟩⟩

private lemma hasDerivAt_partialFst_thick {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F U) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun x ↦ F (x, p.2)) (partialFst F p) p.1 :=
  (hF.hasFDerivAt_of_partial_real hU hp).hasDerivAt_fst.congr_deriv (by simp [smul_eq_mul])

private lemma hasDerivAt_partialSnd_thick {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F U) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun y ↦ F (p.1, y)) (partialSnd F p) p.2 :=
  (hF.hasFDerivAt_of_partial_real hU hp).hasDerivAt_snd.congr_deriv (by simp [smul_eq_mul])

private lemma hasDerivAt_diag_thick {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F U) {x : ℝ} (hx : (x, x) ∈ U) :
    HasDerivAt (fun t ↦ F (t, t)) (partialFst F (x, x) + partialSnd F (x, x)) x :=
  ((hF.hasFDerivAt_of_partial_real hU hx).comp_hasDerivAt (f := fun t : ℝ ↦ (t, t)) x
    ((hasDerivAt_id x).prodMk (hasDerivAt_id x))).congr_deriv (by simp [smul_eq_mul])

private lemma hasDerivAt_integral_upper_thick {δ : ℝ} {A B : ℝ × ℝ → ℝ}
    (hA : ContDiffOn ℝ 1 A (Metric.thickening δ (triangleIcc (0 : ℝ) 1)))
    (hB : ContDiffOn ℝ 1 B (Metric.thickening δ (triangleIcc (0 : ℝ) 1)))
    {x y : ℝ} (hp : (x, y) ∈ Metric.thickening δ (triangleIcc (0 : ℝ) 1)) :
    HasDerivAt (fun t ↦ ∫ τ in y..t, A (t, τ) * B (τ, y))
      (A (x, x) * B (x, y) + ∫ τ in y..x, partialFst A (x, τ) * B (τ, y)) x := by
  let U := Metric.thickening δ (triangleIcc (0 : ℝ) 1)
  have hU : IsOpen U := Metric.isOpen_thickening
  obtain ⟨r, hr, C, D, htC, hsC, hx_nhds, _, hmem⟩ := exists_thick_box hp
  have hx_self : x ∈ Icc (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have hy_self : y ∈ Icc (y - r) (y + r) := ⟨by linarith, by linarith⟩
  have hAx_c : ContinuousOn (partialFst A) U :=
    ((show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) A U from hA).partialFst hU).continuousOn
  let F : ℝ → ℝ → ℝ := fun τ t ↦ A (t, τ) * B (τ, y)
  let Ft : ℝ → ℝ → ℝ := fun τ t ↦ partialFst A (t, τ) * B (τ, y)
  let box := Icc C D ×ˢ Icc (x - r) (x + r)
  have hF_c : ContinuousOn F.uncurry box :=
    (hA.continuousOn.comp (s := box) continuous_swap.continuousOn
      fun ⟨τ, t⟩ ⟨hτ, ht⟩ ↦ (hmem t ht y hy_self τ hτ).1).mul
      (hB.continuousOn.comp (s := box) (continuous_fst.prodMk continuous_const).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ (hmem x hx_self y hy_self τ hτ).2)
  have hFt_c : ContinuousOn Ft.uncurry box :=
    (hAx_c.comp (s := box) continuous_swap.continuousOn
      fun ⟨τ, t⟩ ⟨hτ, ht⟩ ↦ (hmem t ht y hy_self τ hτ).1).mul
      (hB.continuousOn.comp (s := box) (continuous_fst.prodMk continuous_const).continuousOn
        fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ (hmem x hx_self y hy_self τ hτ).2)
  exact (intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hr hF_c hFt_c
    (fun τ hτ t ht ↦
      (hasDerivAt_partialFst_thick hU hA (hmem t ht y hy_self τ hτ).1).mul_const (B (τ, y)))
    (hsC hy_self) (by filter_upwards [hx_nhds] with t ht; exact ht)
    (hasDerivAt_id x)).congr_deriv (by dsimp only [F, Ft]; simp)

private lemma hasDerivAt_integral_lower_thick {δ : ℝ} {A B : ℝ × ℝ → ℝ}
    (hA : ContDiffOn ℝ 1 A (Metric.thickening δ (triangleIcc (0 : ℝ) 1)))
    (hB : ContDiffOn ℝ 1 B (Metric.thickening δ (triangleIcc (0 : ℝ) 1)))
    {x y : ℝ} (hp : (x, y) ∈ Metric.thickening δ (triangleIcc (0 : ℝ) 1)) :
    HasDerivAt (fun s ↦ ∫ τ in s..x, A (x, τ) * B (τ, s))
      (-(A (x, y) * B (y, y)) + ∫ τ in y..x, A (x, τ) * partialSnd B (τ, y)) y := by
  let U := Metric.thickening δ (triangleIcc (0 : ℝ) 1)
  have hU : IsOpen U := Metric.isOpen_thickening
  obtain ⟨r, hr, C, D, htC, hsC, _, hy_nhds, hmem⟩ := exists_thick_box hp
  have hx_self : x ∈ Icc (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have hy_self : y ∈ Icc (y - r) (y + r) := ⟨by linarith, by linarith⟩
  have hBy_c : ContinuousOn (partialSnd B) U :=
    ((show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) B U from hB).partialSnd hU).continuousOn
  let F : ℝ → ℝ → ℝ := fun τ s ↦ A (x, τ) * B (τ, s)
  let Ft : ℝ → ℝ → ℝ := fun τ s ↦ A (x, τ) * partialSnd B (τ, s)
  let box := Icc C D ×ˢ Icc (y - r) (y + r)
  have hF_c : ContinuousOn F.uncurry box :=
    (hA.continuousOn.comp (s := box) (continuous_const.prodMk continuous_fst).continuousOn
      fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ (hmem x hx_self y hy_self τ hτ).1).mul
      (hB.continuousOn.mono fun ⟨τ, s⟩ ⟨hτ, hs⟩ ↦ (hmem x hx_self s hs τ hτ).2)
  have hFt_c : ContinuousOn Ft.uncurry box :=
    (hA.continuousOn.comp (s := box) (continuous_const.prodMk continuous_fst).continuousOn
      fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ (hmem x hx_self y hy_self τ hτ).1).mul
      (hBy_c.mono fun ⟨τ, s⟩ ⟨hτ, hs⟩ ↦ (hmem x hx_self s hs τ hτ).2)
  exact (intervalIntegral.hasDerivAt_integral_lower_of_continuousOn hr hF_c hFt_c
    (fun τ hτ s hs ↦
      (hasDerivAt_partialSnd_thick hU hB (hmem x hx_self s hs τ hτ).2).const_mul (A (x, τ)))
    (htC hx_self) (by filter_upwards [hy_nhds] with s hs; exact hs)
    (hasDerivAt_id y)).congr_deriv (by dsimp only [F, Ft]; simp)

private lemma continuousOn_integral_prod_thick {δ : ℝ} {A B : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (Metric.thickening δ (triangleIcc (0 : ℝ) 1)))
    (hB : ContinuousOn B (Metric.thickening δ (triangleIcc (0 : ℝ) 1))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, A (p.1, τ) * B (τ, p.2))
      (Metric.thickening δ (triangleIcc (0 : ℝ) 1)) := by
  intro ⟨x, y⟩ hp
  obtain ⟨r, hr, C, D, htC, hsC, _, _, hmem⟩ := exists_thick_box hp
  have hx_self : x ∈ Icc (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have hCD : C ≤ D := (htC hx_self).1.trans (htC hx_self).2
  let K : Set (ℝ × ℝ) := Icc (x - r) (x + r) ×ˢ Icc (y - r) (y + r)
  have hK_nhds : K ∈ 𝓝 (x, y) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith : x - r < x) (by linarith : x < x + r))
      (Icc_mem_nhds (by linarith : y - r < y) (by linarith : y < y + r))
  have hcK : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, A (p.1, τ) * B (τ, p.2)) K :=
    continuousOn_intervalIntegral_box (by linarith : x - r ≤ x + r)
      (by linarith : y - r ≤ y + r) hCD continuousOn_snd continuousOn_fst
      ((hA.comp (s := K ×ˢ Icc C D)
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun ⟨⟨a, b⟩, c⟩ ⟨⟨ha, hb⟩, hc⟩ ↦ (hmem a ha b hb c hc).1).mul
        (hB.comp (s := K ×ˢ Icc C D)
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
          fun ⟨⟨a, b⟩, c⟩ ⟨⟨ha, hb⟩, hc⟩ ↦ (hmem a ha b hb c hc).2))
      (fun _ hp' ↦ hsC hp'.2) (fun _ hp' ↦ htC hp'.1)
  exact (hcK.continuousAt hK_nhds).continuousWithinAt

private lemma partialFst_partialFst_sub {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hG : ContDiffOn ℝ 2 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (partialFst (fun q ↦ F q - G q)) p =
      partialFst (partialFst F) p - partialFst (partialFst G) p := by
  have hEq : EqOn (partialFst (fun q ↦ F q - G q)) (fun q ↦ partialFst F q - partialFst G q) Ω :=
    fun q hq ↦ partialFst_sub ((hF.of_le one_le_two).differentiableAt_fst hΩ le_rfl hq)
      ((hG.of_le one_le_two).differentiableAt_fst hΩ le_rfl hq)
  rw [partialFst_congrOn hΩ hp hEq]
  exact partialFst_sub (((show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) _ Ω from
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) F Ω from hF).partialFst hΩ)).differentiableAt_fst
      hΩ le_rfl hp)
    (((show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) _ Ω from
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) G Ω from hG).partialFst hΩ)).differentiableAt_fst
      hΩ le_rfl hp)

private lemma partialSnd_partialSnd_sub {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F Ω) (hG : ContDiffOn ℝ 2 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (partialSnd (fun q ↦ F q - G q)) p =
      partialSnd (partialSnd F) p - partialSnd (partialSnd G) p := by
  have hEq : EqOn (partialSnd (fun q ↦ F q - G q)) (fun q ↦ partialSnd F q - partialSnd G q) Ω :=
    fun q hq ↦ partialSnd_sub ((hF.of_le one_le_two).differentiableAt_snd hΩ le_rfl hq)
      ((hG.of_le one_le_two).differentiableAt_snd hΩ le_rfl hq)
  rw [partialSnd_congrOn hΩ hp hEq]
  exact partialSnd_sub (((show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) _ Ω from
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) F Ω from hF).partialSnd hΩ)).differentiableAt_snd
      hΩ le_rfl hp)
    (((show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) _ Ω from
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) G Ω from hG).partialSnd hΩ)).differentiableAt_snd
      hΩ le_rfl hp)

private lemma diag_partial_sum_eq {δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ → ℝ} {lamExt : ℝ → ℝ}
    (hlam : Continuous lamExt)
    (hF : ContDiffOn ℝ 1 F.uncurry (Metric.thickening δ (triangleIcc (0 : ℝ) 1)))
    (hdiag : ∀ x ∈ Ioo (-1 / 4 : ℝ) (5 / 4), F x x = -(1 / 2 : ℝ) * ∫ r in (0 : ℝ)..x, lamExt r)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    partialFst F.uncurry (x, x) + partialSnd F.uncurry (x, x) = -(1 / 2 : ℝ) * lamExt x := by
  have hxx : (x, x) ∈ Metric.thickening δ (triangleIcc (0 : ℝ) 1) :=
    Metric.self_subset_thickening hδ _ (mem_triangleIcc.2 ⟨hx.1, le_rfl, hx.2⟩)
  have h1 := hasDerivAt_diag_thick Metric.isOpen_thickening hF hxx
  have h2 : HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * ∫ r in (0 : ℝ)..t, lamExt r)
      (-(1 / 2 : ℝ) * lamExt x) x := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hlam.intervalIntegrable 0 x)
      (hlam.stronglyMeasurableAtFilter volume (𝓝 x)) hlam.continuousAt).const_mul (-(1 / 2 : ℝ))
  have hev : (fun t ↦ F t t) =ᶠ[𝓝 x] fun t ↦ -(1 / 2 : ℝ) * ∫ r in (0 : ℝ)..t, lamExt r := by
    filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : (-1 / 4 : ℝ) < x)
      (by linarith [hx.2] : x < 5 / 4)] with t ht
    exact hdiag t ht
  exact h1.unique (h2.congr_of_eventuallyEq hev)

private lemma fderivWithin_second_triangleIcc_eq_partial_open {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : triangleIcc (0 : ℝ) 1 ⊆ U) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U)
    {p : ℝ × ℝ} (hp : p ∈ triangleIcc (0 : ℝ) 1) :
    fderivWithin ℝ (fun q : ℝ × ℝ ↦ fderivWithin ℝ F (triangleIcc 0 1) q (1, 0))
        (triangleIcc 0 1) p (1, 0) = partialFst (partialFst F) p ∧
    fderivWithin ℝ (fun q : ℝ × ℝ ↦ fderivWithin ℝ F (triangleIcc 0 1) q (0, 1))
        (triangleIcc 0 1) p (0, 1) = partialSnd (partialSnd F) p := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := one_le_two
  have hu : UniqueDiffOn ℝ (triangleIcc (0 : ℝ) 1) := uniqueDiffOn_triangleIcc zero_lt_one
  have hEq1 : EqOn (fun q ↦ fderivWithin ℝ F (triangleIcc 0 1) q (1, 0)) (partialFst F)
      (triangleIcc 0 1) := fun q hq ↦ by
    have hqU := hsub hq
    have hfd : HasFDerivAt F (fderiv ℝ F q) q :=
      ((hF.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by norm_num)).hasFDerivAt
    dsimp only
    rw [hfd.hasFDerivWithinAt.fderivWithin (hu q hq), ← hF.partialFst_eq_fderiv hU h12 hqU]
  have hEq2 : EqOn (fun q ↦ fderivWithin ℝ F (triangleIcc 0 1) q (0, 1)) (partialSnd F)
      (triangleIcc 0 1) := fun q hq ↦ by
    have hqU := hsub hq
    have hfd : HasFDerivAt F (fderiv ℝ F q) q :=
      ((hF.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by norm_num)).hasFDerivAt
    dsimp only
    rw [hfd.hasFDerivWithinAt.fderivWithin (hu q hq), ← hF.partialSnd_eq_fderiv hU h12 hqU]
  have hpU := hsub hp
  have hFx_c1 : ContDiffOn ℝ 1 (partialFst F) U :=
    (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) F U from hF).partialFst hU
  have hFy_c1 : ContDiffOn ℝ 1 (partialSnd F) U :=
    (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) F U from hF).partialSnd hU
  have hfd_x : HasFDerivAt (partialFst F) (fderiv ℝ (partialFst F) p) p :=
    ((hFx_c1.contDiffAt (hU.mem_nhds hpU)).differentiableAt one_ne_zero).hasFDerivAt
  have hfd_y : HasFDerivAt (partialSnd F) (fderiv ℝ (partialSnd F) p) p :=
    ((hFy_c1.contDiffAt (hU.mem_nhds hpU)).differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨by rw [fderivWithin_congr hEq1 (hEq1 hp), hfd_x.hasFDerivWithinAt.fderivWithin (hu p hp),
      ← hFx_c1.partialFst_eq_fderiv hU le_rfl hpU],
    by rw [fderivWithin_congr hEq2 (hEq2 hp), hfd_y.hasFDerivWithinAt.fderivWithin (hu p hp),
      ← hFy_c1.partialSnd_eq_fderiv hU le_rfl hpU]⟩

private lemma resolvent_eq_dualGoursat {lamExt : ℝ → ℝ} (hlamExt : ContDiff ℝ 1 lamExt) :
    let k := goursatSquarePullback (fun _ ↦ 0) lamExt lamExt
    let m := goursatSquarePullback (fun x ↦ -lamExt x) (fun _ ↦ 0) lamExt
    ∀ p ∈ triangleIcc (0 : ℝ) 1,
      m p.1 p.2 - k p.1 p.2 = ∫ τ in p.2..p.1, k p.1 τ * m τ p.2 := by
  intro k m
  obtain ⟨δ, hδ, _, hU_sub⟩ := exists_thick_triangle
  let U := Metric.thickening δ (triangleIcc (0 : ℝ) 1)
  have hU : IsOpen U := Metric.isOpen_thickening
  have hT_U : triangleIcc (0 : ℝ) 1 ⊆ U := Metric.self_subset_thickening hδ _
  obtain ⟨hk_c2', hk_pde, hk_zero, hk_diag⟩ :=
    goursatSquarePullback_props contDiff_const hlamExt hlamExt
  obtain ⟨hm_c2', hm_pde, hm_zero, hm_diag⟩ :=
    goursatSquarePullback_props hlamExt.neg contDiff_const hlamExt
  have hk_c2 : ContDiffOn ℝ 2 k.uncurry U := hk_c2'.mono hU_sub
  have hm_c2 : ContDiffOn ℝ 2 m.uncurry U := hm_c2'.mono hU_sub
  have hk_c1 : ContDiffOn ℝ 1 k.uncurry U := hk_c2.of_le one_le_two
  have hm_c1 : ContDiffOn ℝ 1 m.uncurry U := hm_c2.of_le one_le_two
  let kx := partialFst k.uncurry; let ky := partialSnd k.uncurry
  let mx := partialFst m.uncurry; let my := partialSnd m.uncurry
  let kxx := partialFst kx; let kyy := partialSnd ky
  let mxx := partialFst mx; let myy := partialSnd my
  have hkx_c1 : ContDiffOn ℝ 1 kx U :=
    (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) _ U from hk_c2).partialFst hU
  have hky_c1 : ContDiffOn ℝ 1 ky U :=
    (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) _ U from hk_c2).partialSnd hU
  have hmx_c1 : ContDiffOn ℝ 1 mx U :=
    (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) _ U from hm_c2).partialFst hU
  have hmy_c1 : ContDiffOn ℝ 1 my U :=
    (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) _ U from hm_c2).partialSnd hU
  have hkxx_c0 : ContinuousOn kxx U :=
    ((show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) kx U from hkx_c1).partialFst hU).continuousOn
  have hmyy_c0 : ContinuousOn myy U :=
    ((show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) my U from hmy_c1).partialSnd hU).continuousOn
  let I : ℝ → ℝ → ℝ := fun x y ↦ ∫ τ in y..x, k x τ * m τ y
  let Ix : ℝ × ℝ → ℝ := fun p ↦
    k p.1 p.1 * m p.1 p.2 + ∫ τ in p.2..p.1, kx (p.1, τ) * m τ p.2
  let Iy : ℝ × ℝ → ℝ := fun p ↦
    -(k p.1 p.2 * m p.2 p.2) + ∫ τ in p.2..p.1, k p.1 τ * my (τ, p.2)
  let Ixx : ℝ × ℝ → ℝ := fun p ↦
    (kx (p.1, p.1) + ky (p.1, p.1)) * m p.1 p.2 + k p.1 p.1 * mx (p.1, p.2) +
      kx (p.1, p.1) * m p.1 p.2 + ∫ τ in p.2..p.1, kxx (p.1, τ) * m τ p.2
  let Ixy : ℝ × ℝ → ℝ := fun p ↦
    k p.1 p.1 * my (p.1, p.2) - kx (p.1, p.2) * m p.2 p.2 +
      ∫ τ in p.2..p.1, kx (p.1, τ) * my (τ, p.2)
  let Iyx : ℝ × ℝ → ℝ := fun p ↦
    -(kx (p.1, p.2) * m p.2 p.2) + k p.1 p.1 * my (p.1, p.2) +
      ∫ τ in p.2..p.1, kx (p.1, τ) * my (τ, p.2)
  let Iyy : ℝ × ℝ → ℝ := fun p ↦
    -(ky (p.1, p.2) * m p.2 p.2 + k p.1 p.2 * (mx (p.2, p.2) + my (p.2, p.2))) -
      k p.1 p.2 * my (p.2, p.2) + ∫ τ in p.2..p.1, k p.1 τ * myy (τ, p.2)
  have hd1 : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F U →
      ContinuousOn (fun p : ℝ × ℝ ↦ F (p.1, p.1)) U := fun hF ↦
    hF.comp (continuous_fst.prodMk continuous_fst).continuousOn fun _ hp ↦ (thick_diag hp).1
  have hd2 : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F U →
      ContinuousOn (fun p : ℝ × ℝ ↦ F (p.2, p.2)) U := fun hF ↦
    hF.comp (continuous_snd.prodMk continuous_snd).continuousOn fun _ hp ↦ (thick_diag hp).2
  have hIx_fst : ∀ p ∈ U, HasDerivAt (fun x ↦ I.uncurry (x, p.2)) (Ix p) p.1 := fun ⟨_, _⟩ hp ↦
    hasDerivAt_integral_upper_thick hk_c1 hm_c1 hp
  have hIy_snd : ∀ p ∈ U, HasDerivAt (fun y ↦ I.uncurry (p.1, y)) (Iy p) p.2 := fun ⟨_, _⟩ hp ↦
    hasDerivAt_integral_lower_thick hk_c1 hm_c1 hp
  have hIx_fst2 : ∀ p ∈ U, HasDerivAt (fun x ↦ Ix (x, p.2)) (Ixx p) p.1 := fun ⟨_, _⟩ hp ↦
    ((hasDerivAt_diag_thick hU hk_c1 (thick_diag hp).1).mul
      (hasDerivAt_partialFst_thick hU hm_c1 hp)).add
      (hasDerivAt_integral_upper_thick hkx_c1 hm_c1 hp) |>.congr_deriv
      (by dsimp only [Function.uncurry, Ixx, kx, ky, mx, kxx]; ring)
  have hIx_snd : ∀ p ∈ U, HasDerivAt (fun y ↦ Ix (p.1, y)) (Ixy p) p.2 := fun ⟨x, _⟩ hp ↦
    (((hasDerivAt_partialSnd_thick hU hm_c1 hp).const_mul (k x x)).add
      (hasDerivAt_integral_lower_thick hkx_c1 hm_c1 hp)).congr_deriv
      (by dsimp only [Function.uncurry, Ixy, kx, my]; ring)
  have hIy_fst : ∀ p ∈ U, HasDerivAt (fun x ↦ Iy (x, p.2)) (Iyx p) p.1 := fun ⟨_, y⟩ hp ↦
    ((((hasDerivAt_partialFst_thick hU hk_c1 hp).mul_const (m y y)).neg).add
      (hasDerivAt_integral_upper_thick hk_c1 hmy_c1 hp)).congr_deriv
      (by dsimp only [Function.uncurry, Iyx, kx, my]; ring)
  have hIy_snd2 : ∀ p ∈ U, HasDerivAt (fun y ↦ Iy (p.1, y)) (Iyy p) p.2 := fun ⟨_, _⟩ hp ↦
    ((((hasDerivAt_partialSnd_thick hU hk_c1 hp).mul
      (hasDerivAt_diag_thick hU hm_c1 (thick_diag hp).2)).neg).add
      (hasDerivAt_integral_lower_thick hk_c1 hmy_c1 hp)).congr_deriv
      (by dsimp only [Function.uncurry, Iyy, ky, mx, my, myy]; ring)
  have hIx_c1 : ContDiffOn ℝ 1 Ix U :=
    contDiffOn_one_of_partials_open hU
      (contDiffOn_zero.2 (((((hd1 hkx_c1.continuousOn).add (hd1 hky_c1.continuousOn)).mul
        hm_c1.continuousOn).add ((hd1 hk_c1.continuousOn).mul hmx_c1.continuousOn)).add
        ((hd1 hkx_c1.continuousOn).mul hm_c1.continuousOn) |>.add
        (continuousOn_integral_prod_thick hkxx_c0 hm_c1.continuousOn)))
      (contDiffOn_zero.2 ((((hd1 hk_c1.continuousOn).mul hmy_c1.continuousOn).sub
        (hkx_c1.continuousOn.mul (hd2 hm_c1.continuousOn))).add
        (continuousOn_integral_prod_thick hkx_c1.continuousOn hmy_c1.continuousOn)))
      hIx_fst2 hIx_snd
  have hIy_c1 : ContDiffOn ℝ 1 Iy U :=
    contDiffOn_one_of_partials_open hU
      (contDiffOn_zero.2 (((hkx_c1.continuousOn.mul (hd2 hm_c1.continuousOn)).neg.add
        ((hd1 hk_c1.continuousOn).mul hmy_c1.continuousOn)).add
        (continuousOn_integral_prod_thick hkx_c1.continuousOn hmy_c1.continuousOn)))
      (contDiffOn_zero.2 ((((hky_c1.continuousOn.mul (hd2 hm_c1.continuousOn)).add
        (hk_c1.continuousOn.mul ((hd2 hmx_c1.continuousOn).add (hd2 hmy_c1.continuousOn)))).neg.sub
        (hk_c1.continuousOn.mul (hd2 hmy_c1.continuousOn))).add
        (continuousOn_integral_prod_thick hk_c1.continuousOn hmyy_c0)))
      hIy_fst hIy_snd2
  have hI_c2 : ContDiffOn ℝ 2 I.uncurry U :=
    contDiffOn_two_of_partials_open hU hIx_c1 hIy_c1 hIx_fst hIy_snd
  have hIx_eq : EqOn (partialFst I.uncurry) Ix U := fun q hq ↦ (hIx_fst q hq).deriv
  have hIy_eq : EqOn (partialSnd I.uncurry) Iy U := fun q hq ↦ (hIy_snd q hq).deriv
  have hIxx_eq : ∀ p ∈ U, partialFst (partialFst I.uncurry) p = Ixx p := fun p hp ↦ by
    rw [partialFst_congrOn hU hp hIx_eq]; exact (hIx_fst2 p hp).deriv
  have hIyy_eq : ∀ p ∈ U, partialSnd (partialSnd I.uncurry) p = Iyy p := fun p hp ↦ by
    rw [partialSnd_congrOn hU hp hIy_eq]; exact (hIy_snd2 p hp).deriv
  let D : ℝ → ℝ → ℝ := fun x y ↦ m x y - k x y - I x y
  have hD_c2 : ContDiffOn ℝ 2 D.uncurry U := (hm_c2.sub hk_c2).sub hI_c2
  have hD_pde : IsParabolicKernelPDE (fun _ ↦ 0) D := by
    refine ⟨hD_c2.mono hT_U, fun ⟨x, y⟩ hp ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hxU : (x, y) ∈ U := hT_U hp
      have hp_mem := mem_triangleIcc.1 hp
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hp_mem.1.trans hp_mem.2.1, hp_mem.2.2⟩
      have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hp_mem.1, hp_mem.2.1.trans hp_mem.2.2⟩
      obtain ⟨hDxx, hDyy⟩ := fderivWithin_second_triangleIcc_eq_partial_open hU hT_U hD_c2 hp
      rw [hDxx, hDyy, zero_mul]
      have hD_eq : D.uncurry = fun q ↦ (m.uncurry q - k.uncurry q) - I.uncurry q := rfl
      rw [hD_eq, partialFst_partialFst_sub hU (hm_c2.sub hk_c2) hI_c2 hxU,
        partialFst_partialFst_sub hU hm_c2 hk_c2 hxU,
        partialSnd_partialSnd_sub hU (hm_c2.sub hk_c2) hI_c2 hxU,
        partialSnd_partialSnd_sub hU hm_c2 hk_c2 hxU,
        hIxx_eq (x, y) hxU, hIyy_eq (x, y) hxU]
      have hτ_mem : ∀ τ ∈ uIcc y x, (x, τ) ∈ U ∧ (τ, y) ∈ U := fun τ hτ ↦ by
        rw [uIcc_of_le hp_mem.2.1] at hτ
        exact ⟨hT_U (mem_triangleIcc.2 ⟨hp_mem.1.trans hτ.1, hτ.2, hp_mem.2.2⟩),
          hT_U (mem_triangleIcc.2 ⟨hp_mem.1, hτ.1, hτ.2.trans hp_mem.2.2⟩)⟩
      have hInt : (∫ τ in y..x, kxx (x, τ) * m τ y - k x τ * myy (τ, y)) =
          (ky (x, x) * m x y - k x x * mx (x, y)) - (ky (x, y) * m y y - k x y * mx (y, y)) := by
        let G : ℝ → ℝ := fun τ ↦ ky (x, τ) * m τ y - k x τ * mx (τ, y)
        let G' : ℝ → ℝ := fun τ ↦ kxx (x, τ) * m τ y - k x τ * myy (τ, y)
        have hG_deriv : ∀ τ ∈ uIcc y x, HasDerivAt G (G' τ) τ := fun τ hτ ↦ by
          have hxτ := (hτ_mem τ hτ).1; have hτy := (hτ_mem τ hτ).2
          have hd1 := (hasDerivAt_partialSnd_thick hU hky_c1 hxτ).mul
            (hasDerivAt_partialFst_thick hU hm_c1 hτy)
          have hd2 := (hasDerivAt_partialSnd_thick hU hk_c1 hxτ).mul
            (hasDerivAt_partialFst_thick hU hmx_c1 hτy)
          have hk_p := hk_pde (x, τ) (hU_sub hxτ); have hm_p := hm_pde (τ, y) (hU_sub hτy)
          rw [zero_add] at hk_p; rw [add_zero] at hm_p
          refine (hd1.sub hd2).congr_deriv ?_
          dsimp only [Function.uncurry, G', kxx, kyy, mxx, myy, kx, ky, mx, my, k, m] at hk_p hm_p ⊢
          linear_combination -m τ y * hk_p - k x τ * hm_p
        have hG'_int : IntervalIntegrable G' volume y x :=
          (((hkxx_c0.comp (continuousOn_const.prodMk continuousOn_id)
              fun τ hτ ↦ (hτ_mem τ hτ).1).mul
            (hm_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun τ hτ ↦ (hτ_mem τ hτ).2)).sub
            ((hk_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
              fun τ hτ ↦ (hτ_mem τ hτ).1).mul
              (hmyy_c0.comp (continuousOn_id.prodMk continuousOn_const)
                fun τ hτ ↦ (hτ_mem τ hτ).2))).intervalIntegrable
        simpa [G, G'] using intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG'_int
      have hint_sub : (∫ τ in y..x, kxx (x, τ) * m τ y) - ∫ τ in y..x, k x τ * myy (τ, y) =
          ∫ τ in y..x, kxx (x, τ) * m τ y - k x τ * myy (τ, y) := by
        have h1 : IntervalIntegrable (fun τ ↦ kxx (x, τ) * m τ y) volume y x :=
          ((hkxx_c0.comp (continuousOn_const.prodMk continuousOn_id)
              fun τ hτ ↦ (hτ_mem τ hτ).1).mul
            (hm_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun τ hτ ↦ (hτ_mem τ hτ).2)).intervalIntegrable
        have h2 : IntervalIntegrable (fun τ ↦ k x τ * myy (τ, y)) volume y x :=
          ((hk_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
              fun τ hτ ↦ (hτ_mem τ hτ).1).mul
            (hmyy_c0.comp (continuousOn_id.prodMk continuousOn_const)
              fun τ hτ ↦ (hτ_mem τ hτ).2)).intervalIntegrable
        exact (intervalIntegral.integral_sub h1 h2).symm
      have hk_p := hk_pde (x, y) (hU_sub hxU); have hm_p := hm_pde (x, y) (hU_sub hxU)
      rw [zero_add] at hk_p; rw [add_zero] at hm_p
      have hdk := diag_partial_sum_eq hδ hlamExt.continuous hk_c1 hk_diag hxI
      have hdm := diag_partial_sum_eq hδ hlamExt.continuous hm_c1 hm_diag hyI
      dsimp only [Function.uncurry, Ixx, Iyy, kxx, kyy, mxx, myy, kx, ky, mx, my, k, m] at *
      linear_combination -(hint_sub.trans hInt) + hm_p - hk_p - 2 * m x y * hdk - 2 * k x y * hdm
    · have hm0 : m x 0 = 0 := hm_zero x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hk0 : k x 0 = 0 := hk_zero x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hI0 : I x 0 = 0 := by
        dsimp only [I]
        rw [intervalIntegral.integral_congr (fun τ hτ ↦ by
          rw [uIcc_of_le hx.1] at hτ
          have hmz := hm_zero τ ⟨by linarith [hτ.1], by linarith [hτ.2, hx.2]⟩
          dsimp only [m] at *; rw [hmz, mul_zero] :
            ∀ τ ∈ uIcc 0 x, k x τ * m τ 0 = 0), intervalIntegral.integral_zero]
      dsimp only [D]; linarith
    · dsimp only [D, I]
      rw [intervalIntegral.integral_same, sub_zero]
      have hx_box : x ∈ Ioo (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hmd := hm_diag x hx_box; have hkd := hk_diag x hx_box
      dsimp only [k, m] at *; rw [hmd, hkd, sub_self]; simp
  have hZ_pde : IsParabolicKernelPDE (fun _ ↦ 0) (fun _ _ ↦ 0) :=
    ⟨contDiffOn_const, fun _ _ ↦ by
      rw [show (Function.uncurry fun _ _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from rfl]; simp,
      fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  intro p hp
  have hD0 := isParabolicKernelPDE_unique (fun _ ↦ 0) continuousOn_const hD_pde hZ_pde p hp
  dsimp only [D, I] at hD0; linarith

private lemma parabolicInvKernel_eq_dualGoursat {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    let lamExt := Classical.choose (exists_c1_extension_unit hlam)
    let m := goursatSquarePullback (fun x ↦ -lamExt x) (fun _ ↦ 0) lamExt
    ∀ p ∈ triangleIcc (0 : ℝ) 1, parabolicInvKernel lam p.1 p.2 = m p.1 p.2 := by
  classical
  intro lamExt m ⟨x, y⟩ hp
  obtain ⟨_, hlamExt⟩ := Classical.choose_spec (exists_c1_extension_unit hlam)
  let k := goursatSquarePullback (fun _ ↦ 0) lamExt lamExt
  have hk_def : parabolicKernel lam = k := by dsimp only [parabolicKernel]; split_ifs; rfl
  have hp_mem := mem_triangleIcc.1 hp
  have hk_c2 := (parabolicKernel_spec hlam).c2
  have hm_c2 := (goursatSquarePullback_props hlamExt.neg (contDiff_const (c := (0 : ℝ))) hlamExt).1
  have hsubT : triangleIcc y 1 ⊆ triangleIcc (0 : ℝ) 1 := fun q hq ↦
    mem_triangleIcc.2 ⟨hp_mem.1.trans (mem_triangleIcc.1 hq).1, (mem_triangleIcc.1 hq).2.1,
      (mem_triangleIcc.1 hq).2.2⟩
  have hk_cont_y : ContinuousOn k.uncurry (triangleIcc y 1) := by
    rw [← hk_def]; exact hk_c2.continuousOn.mono hsubT
  have hm_cont_y : ContinuousOn (fun t ↦ m t y) (Icc y 1) :=
    (hm_c2.continuousOn.mono triangleIcc_subset_goursatSquare).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ mem_triangleIcc.2 ⟨hp_mem.1, ht.1, ht.2⟩
  have hres := resolvent_eq_dualGoursat hlamExt
  have hm_inv := eq_add_volterraLowerIntegral_of_eq_sub hk_cont_y (w := fun t ↦ k t y) hm_cont_y
    (fun t ht ↦ by
      rw [volterraLowerIntegral_apply]
      linarith [hres (t, y) (mem_triangleIcc.2 ⟨hp_mem.1, ht.1, ht.2⟩)])
    ⟨hp_mem.2.1, hp_mem.2.2⟩
  rw [volterraLowerIntegral_apply] at hm_inv
  have hsub_left := scalarVolterraResolvent_sub_eq_left (k := parabolicKernel lam)
    hk_c2.continuousOn hp
  rw [hk_def] at hsub_left; dsimp only at hm_inv ⊢; rw [parabolicInvKernel_def, hk_def]
  linarith [hm_inv, hsub_left]

/-- Dual Goursat PDE satisfied by the inverse backstepping kernel
$l = \mathrm{parabolicInvKernel}\ \lambda$ on $\mathcal{T}$:
$l_{xx} - l_{yy} = -\lambda(x) l(x, y)$,
$l(x, 0) = 0$, and $l(x, x) = -\frac{1}{2} \int_0^x \lambda(y)\,dy$. -/
theorem parabolicInvKernel_pde {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    (∀ p ∈ triangleIcc (0 : ℝ) 1,
      fderivWithin ℝ (fun q : ℝ × ℝ ↦
          fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) q (1, 0))
        (triangleIcc 0 1) p (1, 0) -
      fderivWithin ℝ (fun q : ℝ × ℝ ↦
          fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) q (0, 1))
        (triangleIcc 0 1) p (0, 1) = -lam p.1 * parabolicInvKernel lam p.1 p.2) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, parabolicInvKernel lam x 0 = 0) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      parabolicInvKernel lam x x = -(1 / 2 : ℝ) * ∫ y in (0 : ℝ)..x, lam y) := by
  classical
  let lamExt := Classical.choose (exists_c1_extension_unit hlam)
  obtain ⟨hext, hlamExt⟩ := Classical.choose_spec (exists_c1_extension_unit hlam)
  let m := goursatSquarePullback (fun x ↦ -lamExt x) (fun _ ↦ 0) lamExt
  obtain ⟨hm_c2, hm_pde, hm_zero, hm_diag⟩ :=
    goursatSquarePullback_props hlamExt.neg contDiff_const hlamExt
  have heq : EqOn (parabolicInvKernel lam).uncurry m.uncurry (triangleIcc 0 1) :=
    fun p hp ↦ parabolicInvKernel_eq_dualGoursat hlam p hp
  refine ⟨fun p hp ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hEq1 : EqOn
        (fun q : ℝ × ℝ ↦ fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) q (1, 0))
        (fun q : ℝ × ℝ ↦ fderivWithin ℝ m.uncurry (triangleIcc 0 1) q (1, 0)) (triangleIcc 0 1) :=
      fun q hq ↦ by dsimp only; rw [fderivWithin_congr heq (heq hq)]
    have hEq2 : EqOn
        (fun q : ℝ × ℝ ↦ fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) q (0, 1))
        (fun q : ℝ × ℝ ↦ fderivWithin ℝ m.uncurry (triangleIcc 0 1) q (0, 1)) (triangleIcc 0 1) :=
      fun q hq ↦ by dsimp only; rw [fderivWithin_congr heq (heq hq)]
    rw [fderivWithin_congr hEq1 (hEq1 hp), fderivWithin_congr hEq2 (hEq2 hp)]
    obtain ⟨h1, h2⟩ := fderivWithin_second_triangleIcc_eq_partial hm_c2 hp
    rw [h1, h2, hm_pde p (triangleIcc_subset_goursatSquare hp), add_zero,
      hext (triangleIcc_subset_prod 0 1 hp).1]
    change _ = -lam p.1 * (parabolicInvKernel lam).uncurry p
    rw [show goursatSquarePullback (fun x ↦ -lamExt x) (fun _ ↦ 0) lamExt p.1 p.2 =
      m.uncurry p from rfl, ← heq hp]
  · change (parabolicInvKernel lam).uncurry (x, 0) = 0
    rw [heq (mem_triangleIcc.2 ⟨le_rfl, hx.1, hx.2⟩)]
    exact hm_zero x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · change (parabolicInvKernel lam).uncurry (x, x) = _
    rw [heq (mem_triangleIcc.2 ⟨hx.1, le_rfl, hx.2⟩)]
    dsimp only [Function.uncurry, m]
    rw [hm_diag x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    congr 1
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    exact hext ⟨hy.1, hy.2.trans hx.2⟩

end InverseKernelAndDualPDE

end Papers.arxiv_2401_02516

end
