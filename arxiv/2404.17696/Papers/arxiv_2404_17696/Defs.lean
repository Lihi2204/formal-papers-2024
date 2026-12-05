/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ouyang, Jane Ye, Binbin Zhang, "New
   Second-Order Optimality Conditions for Directional Optimality of a General Set-Constrained
   Optimization Problem", arXiv:2404.17696, https://arxiv.org/abs/2404.17696, DOI:
   https://doi.org/10.1137/24m1657493. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.QuasiFejer.MetricSubregularity
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderTangent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Directional Second-Order Optimality Conditions

This module defines the directional variational-analytic objects and constraint qualifications used
throughout the formalization of Ouyang, Ye, and Zhang (`arXiv:2404.17696`), built directly on the
canonical shared carriers `posTangentConeAt`, `VariationalAnalysis.secondOrderTangentSet`,
`VariationalAnalysis.innerFrechetNormalCone`, `VariationalAnalysis.innerLimitingNormalCone`,
`VariationalAnalysis.supportFun`, and `Optimization.polarCone`.

## Main declarations

- `Papers.arxiv_2404_17696.dirNbhd`: directional neighborhood $V_{\rho, \delta}(d)$.
- `Papers.arxiv_2404_17696.dirLimitingNormalCone`: directional limiting normal cone
  $N_S(\bar x; d)$.
- `Papers.arxiv_2404_17696.dirClarkeTangentCone`: directional regular/Clarke tangent cone
  $\hat T_S(\bar x; d)$.
- `Papers.arxiv_2404_17696.dirClarkeNormalCone`: directional Clarke normal cone
  $N_S^c(\bar x; d) = \mathrm{cl}\,\mathrm{co}(N_S(\bar x; d))$.
- `Papers.arxiv_2404_17696.asympSecondOrderTangentCone`: asymptotic second-order tangent cone
  $T_S''(\bar x; d)$.
- `Papers.arxiv_2404_17696.IsDirMetricallySubregularWith`,
  `Papers.arxiv_2404_17696.dirSubregModulus`,
  `Papers.arxiv_2404_17696.HasDirMSCQWith`, `Papers.arxiv_2404_17696.HasDirMSCQ`:
  directional metric subregularity and directional MSCQ for $g(x) \in K$.
- `Papers.arxiv_2404_17696.IsDirLocalMinOn`,
  `Papers.arxiv_2404_17696.HasDirSecondOrderGrowth`,
  `Papers.arxiv_2404_17696.HasSecondOrderGrowth`: directional local optimality and
  second-order growth conditions.
- `Papers.arxiv_2404_17696.supportFn`, `Papers.arxiv_2404_17696.lowerGenSupportFun`:
  inner-product support function $\sigma_S$ and lower generalized support function
  $\hat \sigma_{S,A}$.
- `Papers.arxiv_2404_17696.lagrangian`, `Papers.arxiv_2404_17696.lagrangianHess`,
  `Papers.arxiv_2404_17696.criticalCone`, `Papers.arxiv_2404_17696.dirMMultiplierSet`,
  `Papers.arxiv_2404_17696.dirClarkeMultiplierSet`, `Papers.arxiv_2404_17696.HasDirFOSCMS`,
  `Papers.arxiv_2404_17696.HasDirRCQ`, `Papers.arxiv_2404_17696.HasDirNondegeneracy`.
- `Papers.arxiv_2404_17696.taylor_second_order_norm_le`,
  `Papers.arxiv_2404_17696.inner_gradient_eq_fderiv`,
  `Papers.arxiv_2404_17696.gradient_lagrangian`: second-order Taylor remainder estimate and
  Lagrangian gradient identities for smooth mappings between normed spaces.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.17696`):
- Section 1 (`main.tex:72-86`): `criticalCone`, `lagrangian`, `lagrangianHess`.
- Section 2.1 (`main.tex:231-303`): `dirLimitingNormalCone`, `dirClarkeTangentCone`,
  `dirClarkeNormalCone`, `asympSecondOrderTangentCone`.
- Section 2.2 (`main.tex:387-417`): `dirNbhd`, `IsDirMetricallySubregularWith`, `dirSubregModulus`,
  `HasDirMSCQWith`, `HasDirMSCQ`.
- Section 3 (`main.tex:529-533`): `IsDirLocalMinOn`.
- Section 4 (`main.tex:704-706`, `main.tex:871-877`): `dirMMultiplierSet`, `lowerGenSupportFun`,
  `dirClarkeMultiplierSet`,
  `HasDirFOSCMS`, `HasDirRCQ`, `HasDirNondegeneracy`, `HasDirSecondOrderGrowth`.

## Formalization Notes

None in the core definitions; the minor notational slip $\mathbb{R}^n$ for $\mathbb{R}^m$ in the
multiplier sets (`main.tex:705`, `main.tex:872`) is typed cleanly on the codomain space $F$.
-/

public section

open Filter Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2404_17696

/-! ### Directional Neighborhoods -/

section DirNbhd

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The directional neighborhood $V_{\rho, \delta}(d)$ of direction $d$ with angular parameter
$\rho$ and radius $\delta$, defined by
$\{w \in E \mid \|w\| \le \delta \land \|\|d\| w - \|w\| d\| \le \rho \|w\| \|d\|\}$. -/
def dirNbhd (d : E) (ρ δ : ℝ) : Set E :=
  {w : E | ‖w‖ ≤ δ ∧ ‖‖d‖ • w - ‖w‖ • d‖ ≤ ρ * ‖w‖ * ‖d‖}

/-- Definitional unfolding of `dirNbhd`. -/
theorem dirNbhd_def (d : E) (ρ δ : ℝ) :
    dirNbhd d ρ δ = {w : E | ‖w‖ ≤ δ ∧ ‖‖d‖ • w - ‖w‖ • d‖ ≤ ρ * ‖w‖ * ‖d‖} := by
  rfl

/-- Membership characterization for `dirNbhd`. -/
@[simp]
theorem mem_dirNbhd_iff {d w : E} {ρ δ : ℝ} :
    w ∈ dirNbhd d ρ δ ↔ ‖w‖ ≤ δ ∧ ‖‖d‖ • w - ‖w‖ • d‖ ≤ ρ * ‖w‖ * ‖d‖ := by
  rw [dirNbhd_def, mem_ofPred_eq]

/-- At $d = 0$, the directional neighborhood $V_{\rho, \delta}(0)$ is the closed ball of radius
$\delta$ centered at $0$. -/
@[simp]
theorem dirNbhd_zero (ρ δ : ℝ) : dirNbhd (0 : E) ρ δ = Metric.closedBall 0 δ := by
  ext w
  simp [Metric.mem_closedBall, dist_zero_right]

/-- Zero belongs to $V_{\rho, \delta}(d)$ whenever $0 \le \delta$. -/
theorem zero_mem_dirNbhd {d : E} {ρ δ : ℝ} (hδ : 0 ≤ δ) : (0 : E) ∈ dirNbhd d ρ δ := by
  simp [hδ]

end DirNbhd

section DirNbhdNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $d \ne 0$ and $w \ne 0$, membership in $V_{\rho, \delta}(d)$ is equivalent to
$\|w\| \le \delta$ and $\|\|w\|^{-1} w - \|d\|^{-1} d\| \le \rho$. -/
theorem mem_dirNbhd_iff_unit
    {d w : E} {ρ δ : ℝ} (hd : d ≠ 0) (hw : w ≠ 0) :
    w ∈ dirNbhd d ρ δ ↔ ‖w‖ ≤ δ ∧ ‖‖w‖⁻¹ • w - ‖d‖⁻¹ • d‖ ≤ ρ := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hmul_pos : 0 < ‖w‖ * ‖d‖ := mul_pos hw_pos hd_pos
  rw [mem_dirNbhd_iff]
  refine and_congr_right fun _ ↦ ?_
  have hsmul : ‖d‖ • w - ‖w‖ • d = (‖w‖ * ‖d‖) • (‖w‖⁻¹ • w - ‖d‖⁻¹ • d) := by
    rw [smul_sub, smul_smul, smul_smul]
    have h1 : ‖w‖ * ‖d‖ * ‖w‖⁻¹ = ‖d‖ := by field_simp [hw_pos.ne']
    have h2 : ‖w‖ * ‖d‖ * ‖d‖⁻¹ = ‖w‖ := by field_simp [hd_pos.ne']
    rw [h1, h2]
  rw [hsmul, norm_smul, Real.norm_of_nonneg hmul_pos.le, mul_assoc]
  constructor
  · intro h
    exact le_of_mul_le_mul_right (by linarith) hmul_pos
  · intro h
    nlinarith

/-- Normalized difference bound: $\| \|u\|^{-1} u - \|v\|^{-1} v \| \le 2 \|u - v\| / \|u\|$
for nonzero vectors $u, v$. -/
theorem norm_unit_sub_unit_le
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), Real.norm_eq_abs]
  have h2 : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ = |‖v‖ - ‖u‖| / ‖u‖ := by
    have hsub : ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hu_pos hv_pos)]
    field_simp [hu_pos.ne', hv_pos.ne']
  rw [h2]
  have htri : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le u v
  have hnum : ‖u - v‖ + |‖v‖ - ‖u‖| ≤ 2 * ‖u - v‖ := by linarith
  have h1 : ‖u‖⁻¹ * ‖u - v‖ = ‖u - v‖ / ‖u‖ := by ring
  rw [h1, ← add_div]
  exact div_le_div_of_nonneg_right hnum hu_pos.le

/-- If $t_k > 0$, $t_k \to 0$, and $(x_k - \bar x) / t_k \to d$, then eventually
$x_k - \bar x \in V_{\rho, \delta}(d)$ for every $\rho > 0$ and $\delta > 0$. -/
theorem eventually_sub_mem_dirNbhd
    {xBar d : E} {x : ℕ → E} {t : ℕ → ℝ} {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (ht_pos : ∀ k, 0 < t k) (ht₀ : Tendsto t atTop (𝓝 0))
    (hlim : Tendsto (fun k ↦ (t k)⁻¹ • (x k - xBar)) atTop (𝓝 d)) :
    ∀ᶠ k in atTop, x k - xBar ∈ dirNbhd d ρ δ := by
  have hx_sub : Tendsto (fun k ↦ x k - xBar) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ t k • ((t k)⁻¹ • (x k - xBar))) atTop (𝓝 ((0 : ℝ) • d)) :=
      ht₀.smul hlim
    rw [zero_smul] at h1
    refine h1.congr fun k ↦ ?_
    rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul]
  have hnorm_le : ∀ᶠ k in atTop, ‖x k - xBar‖ ≤ δ := by
    filter_upwards [(tendsto_norm_zero.comp hx_sub).eventually (Iio_mem_nhds hδ)] with k hk
    exact hk.le
  by_cases hd : d = 0
  · subst hd
    filter_upwards [hnorm_le] with k hk
    simp [hk]
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
    have hnorm_lim : Tendsto (fun k ↦ ‖(t k)⁻¹ • (x k - xBar)‖) atTop (𝓝 ‖d‖) :=
      hlim.norm
    have hunit_lim : Tendsto (fun k ↦ ‖x k - xBar‖⁻¹ • (x k - xBar)) atTop (𝓝 (‖d‖⁻¹ • d)) := by
      have hdiv : Tendsto (fun k ↦ ‖(t k)⁻¹ • (x k - xBar)‖⁻¹ • ((t k)⁻¹ • (x k - xBar)))
          atTop (𝓝 (‖d‖⁻¹ • d)) :=
        (hnorm_lim.inv₀ hd_pos.ne').smul hlim
      refine hdiv.congr' ?_
      filter_upwards [hnorm_lim.eventually (Ioi_mem_nhds (half_lt_self hd_pos))] with k _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le), mul_inv, inv_inv,
        smul_smul]
      congr 1
      field_simp [(ht_pos k).ne']
    have hne : ∀ᶠ k in atTop, x k - xBar ≠ 0 := by
      filter_upwards [hnorm_lim.eventually (Ioi_mem_nhds (half_lt_self hd_pos))] with k hk
      intro h0
      simp only [h0, smul_zero, norm_zero] at hk
      linarith [half_pos hd_pos]
    have hunit_close : ∀ᶠ k in atTop, ‖‖x k - xBar‖⁻¹ • (x k - xBar) - ‖d‖⁻¹ • d‖ ≤ ρ := by
      filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hunit_lim).eventually
        (Iio_mem_nhds hρ)] with k hk
      exact hk.le
    filter_upwards [hnorm_le, hne, hunit_close] with k hk hne_k huc
    exact (mem_dirNbhd_iff_unit hd hne_k).2 ⟨hk, huc⟩

end DirNbhdNormed

/-! ### Directional Tangent and Normal Cones -/

section Cones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The directional limiting normal cone $N_S(\bar x; d)$ of $S$ at $\bar x$ in direction $d$:
limits of Fréchet normals $v_k \in \hat N_S(\bar x + t_k d_k)$ along $t_k \downarrow 0$,
$d_k \to d$. -/
def dirLimitingNormalCone (S : Set E) (xBar d : E) : Set E :=
  {v : E | ∃ (t : ℕ → ℝ) (dk vk : ℕ → E),
    (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto dk atTop (𝓝 d) ∧ Tendsto vk atTop (𝓝 v) ∧
    ∀ k, vk k ∈ VariationalAnalysis.innerFrechetNormalCone S (xBar + t k • dk k)}

/-- Definitional unfolding of `dirLimitingNormalCone`. -/
theorem dirLimitingNormalCone_def (S : Set E) (xBar d : E) :
    dirLimitingNormalCone S xBar d =
      {v : E | ∃ (t : ℕ → ℝ) (dk vk : ℕ → E),
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto dk atTop (𝓝 d) ∧ Tendsto vk atTop (𝓝 v) ∧
        ∀ k, vk k ∈ VariationalAnalysis.innerFrechetNormalCone S (xBar + t k • dk k)} := by
  rfl

/-- Membership characterization for `dirLimitingNormalCone`. -/
@[simp]
theorem mem_dirLimitingNormalCone_iff {S : Set E} {xBar d v : E} :
    v ∈ dirLimitingNormalCone S xBar d ↔
      ∃ (t : ℕ → ℝ) (dk vk : ℕ → E),
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto dk atTop (𝓝 d) ∧ Tendsto vk atTop (𝓝 v) ∧
        ∀ k, vk k ∈ VariationalAnalysis.innerFrechetNormalCone S (xBar + t k • dk k) := by
  rw [dirLimitingNormalCone_def, mem_ofPred_eq]

/-- The directional regular/Clarke tangent cone $\hat T_S(\bar x; d)$ of $S$ at $\bar x$ in
direction $d$, defined as the Painlevé–Kuratowski lower limit of $T_S(\bar x + t d')$ along
$t \downarrow 0$, $d' \to d$, $\bar x + t d' \in S$. -/
def dirClarkeTangentCone (S : Set E) (xBar d : E) : Set E :=
  {v : E | ∀ (t : ℕ → ℝ) (dk : ℕ → E),
    (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto dk atTop (𝓝 d) →
    (∀ k, xBar + t k • dk k ∈ S) →
    ∃ vk : ℕ → E, Tendsto vk atTop (𝓝 v) ∧
      ∀ᶠ k in atTop, vk k ∈ posTangentConeAt S (xBar + t k • dk k)}

/-- Definitional unfolding of `dirClarkeTangentCone`. -/
theorem dirClarkeTangentCone_def (S : Set E) (xBar d : E) :
    dirClarkeTangentCone S xBar d =
      {v : E | ∀ (t : ℕ → ℝ) (dk : ℕ → E),
        (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto dk atTop (𝓝 d) →
        (∀ k, xBar + t k • dk k ∈ S) →
        ∃ vk : ℕ → E, Tendsto vk atTop (𝓝 v) ∧
          ∀ᶠ k in atTop, vk k ∈ posTangentConeAt S (xBar + t k • dk k)} := by
  rfl

/-- Membership characterization for `dirClarkeTangentCone`. -/
@[simp]
theorem mem_dirClarkeTangentCone_iff {S : Set E} {xBar d v : E} :
    v ∈ dirClarkeTangentCone S xBar d ↔
      ∀ (t : ℕ → ℝ) (dk : ℕ → E),
        (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto dk atTop (𝓝 d) →
        (∀ k, xBar + t k • dk k ∈ S) →
        ∃ vk : ℕ → E, Tendsto vk atTop (𝓝 v) ∧
          ∀ᶠ k in atTop, vk k ∈ posTangentConeAt S (xBar + t k • dk k) := by
  rw [dirClarkeTangentCone_def, mem_ofPred_eq]

/-- The directional Clarke normal cone
$N_S^c(\bar x; d) := \mathrm{cl}\,\mathrm{co}(N_S(\bar x; d))$. -/
def dirClarkeNormalCone (S : Set E) (xBar d : E) : Set E :=
  closure (convexHull ℝ (dirLimitingNormalCone S xBar d))

/-- Definitional unfolding of `dirClarkeNormalCone`. -/
theorem dirClarkeNormalCone_def (S : Set E) (xBar d : E) :
    dirClarkeNormalCone S xBar d = closure (convexHull ℝ (dirLimitingNormalCone S xBar d)) := by
  rfl

/-- Membership characterization for `dirClarkeNormalCone`. -/
@[simp]
theorem mem_dirClarkeNormalCone_iff {S : Set E} {xBar d v : E} :
    v ∈ dirClarkeNormalCone S xBar d ↔
      v ∈ closure (convexHull ℝ (dirLimitingNormalCone S xBar d)) := by
  rw [dirClarkeNormalCone_def]

/-- The asymptotic second-order tangent cone $T_S''(\bar x; d)$ (Penot, 1998): vectors $w$
approached by $w_k \to w$ along positive sequences $t_k, r_k \downarrow 0$ with $t_k / r_k \to 0$
and $\bar x + t_k d + \frac{1}{2} t_k r_k w_k \in S$. -/
def asympSecondOrderTangentCone (S : Set E) (xBar d : E) : Set E :=
  {w : E | ∃ (t r : ℕ → ℝ) (wk : ℕ → E),
    (∀ k, 0 < t k) ∧ (∀ k, 0 < r k) ∧
    Tendsto t atTop (𝓝 0) ∧ Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun k ↦ t k / r k) atTop (𝓝 0) ∧
    Tendsto wk atTop (𝓝 w) ∧
    ∀ k, xBar + t k • d + ((1 / 2 : ℝ) * t k * r k) • wk k ∈ S}

/-- Definitional unfolding of `asympSecondOrderTangentCone`. -/
theorem asympSecondOrderTangentCone_def (S : Set E) (xBar d : E) :
    asympSecondOrderTangentCone S xBar d =
      {w : E | ∃ (t r : ℕ → ℝ) (wk : ℕ → E),
        (∀ k, 0 < t k) ∧ (∀ k, 0 < r k) ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun k ↦ t k / r k) atTop (𝓝 0) ∧
        Tendsto wk atTop (𝓝 w) ∧
        ∀ k, xBar + t k • d + ((1 / 2 : ℝ) * t k * r k) • wk k ∈ S} := by
  rfl

/-- Membership characterization for `asympSecondOrderTangentCone`. -/
@[simp]
theorem mem_asympSecondOrderTangentCone_iff {S : Set E} {xBar d w : E} :
    w ∈ asympSecondOrderTangentCone S xBar d ↔
      ∃ (t r : ℕ → ℝ) (wk : ℕ → E),
        (∀ k, 0 < t k) ∧ (∀ k, 0 < r k) ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun k ↦ t k / r k) atTop (𝓝 0) ∧
        Tendsto wk atTop (𝓝 w) ∧
        ∀ k, xBar + t k • d + ((1 / 2 : ℝ) * t k * r k) • wk k ∈ S := by
  rw [asympSecondOrderTangentCone_def, mem_ofPred_eq]

end Cones

/-! ### Support Functions -/

section SupportFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The classical inner-product support function
$\sigma_S(\lambda) = \sup_{u \in S} \langle \lambda, u \rangle$ taking values in
$\overline{\mathbb{R}}$ (`EReal`), with $\sigma_\emptyset(\lambda) = -\infty$, specialized from
`VariationalAnalysis.supportFun`. -/
noncomputable def supportFn (S : Set E) (lam : E) : EReal :=
  VariationalAnalysis.supportFun (innerₗ E) S lam

/-- Definitional unfolding of `supportFn`. -/
theorem supportFn_def (S : Set E) (lam : E) :
    supportFn S lam = VariationalAnalysis.supportFun (innerₗ E) S lam := by
  rfl

/-- Pointwise supremum formula for `supportFn`. -/
theorem supportFn_eq_iSup (S : Set E) (lam : E) :
    supportFn S lam = ⨆ u ∈ S, (⟪lam, u⟫_ℝ : EReal) := by
  rw [supportFn_def, VariationalAnalysis.supportFun_apply]
  refine iSup_congr fun u ↦ iSup_congr fun _ ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- The support function of the empty set is $-\infty$. -/
@[simp]
theorem supportFn_empty (lam : E) : supportFn (∅ : Set E) lam = ⊥ :=
  VariationalAnalysis.supportFun_empty (innerₗ E) lam

/-- Every element of $S$ bounds `supportFn S lam` from below. -/
theorem le_supportFn {S : Set E} {u : E} (hu : u ∈ S) (lam : E) :
    (⟪lam, u⟫_ℝ : EReal) ≤ supportFn S lam := by
  simpa [supportFn_def, innerₗ_apply_apply, real_inner_comm] using
    VariationalAnalysis.le_supportFun (innerₗ E) hu lam

/-- Upper-bound characterization for `supportFn`. -/
theorem supportFn_le_iff {S : Set E} {lam : E} {a : EReal} :
    supportFn S lam ≤ a ↔ ∀ u ∈ S, (⟪lam, u⟫_ℝ : EReal) ≤ a := by
  simp only [supportFn_def, VariationalAnalysis.supportFun_le_iff, innerₗ_apply_apply,
    real_inner_comm]

/-- Monotonicity of `supportFn` in the set argument. -/
theorem supportFn_mono {S T : Set E} (hST : S ⊆ T) (lam : E) :
    supportFn S lam ≤ supportFn T lam :=
  VariationalAnalysis.supportFun_mono (innerₗ E) hST lam

/-- The lower generalized support function $\hat \sigma_{S, A}(\lambda)$ of a set $S$ with respect
to $A$ (Gfrerer–Ye–Zhou, 2022, Definition 7): $-\infty$ when $S = \emptyset$, and otherwise
$\liminf_{\lambda' \to \lambda} \inf \{ \langle \lambda', u \rangle \mid u \in N_S^{-1}(\lambda')
\cap A \}$. -/
noncomputable def lowerGenSupportFun (S A : Set E) (lam : E) : EReal :=
  ⨆ (_ : S.Nonempty),
    Filter.liminf
      (fun lam' : E ↦
        ⨅ u ∈ {u : E | lam' ∈ VariationalAnalysis.innerLimitingNormalCone S u} ∩ A,
          (⟪lam', u⟫_ℝ : EReal))
      (𝓝 lam)

/-- Definitional unfolding of `lowerGenSupportFun`. -/
theorem lowerGenSupportFun_def (S A : Set E) (lam : E) :
    lowerGenSupportFun S A lam =
      ⨆ (_ : S.Nonempty),
        Filter.liminf
          (fun lam' : E ↦
            ⨅ u ∈ {u : E | lam' ∈ VariationalAnalysis.innerLimitingNormalCone S u} ∩ A,
              (⟪lam', u⟫_ℝ : EReal))
          (𝓝 lam) := by
  rfl

/-- For the empty set, `lowerGenSupportFun ∅ A lam = ⊥`. -/
@[simp]
theorem lowerGenSupportFun_empty (A : Set E) (lam : E) :
    lowerGenSupportFun (∅ : Set E) A lam = ⊥ := by
  rw [lowerGenSupportFun_def]
  simp

/-- Evaluation of `lowerGenSupportFun` for a nonempty set $S$. -/
theorem lowerGenSupportFun_of_nonempty {S : Set E} (hS : S.Nonempty) (A : Set E) (lam : E) :
    lowerGenSupportFun S A lam =
      Filter.liminf
        (fun lam' : E ↦
          ⨅ u ∈ {u : E | lam' ∈ VariationalAnalysis.innerLimitingNormalCone S u} ∩ A,
            (⟪lam', u⟫_ℝ : EReal))
        (𝓝 lam) := by
  rw [lowerGenSupportFun_def, ciSup_pos hS]

/-- Antitonicity of `lowerGenSupportFun` in the set $A$: $A \subseteq B$ implies
$\hat \sigma_{S, B}(\lambda) \le \hat \sigma_{S, A}(\lambda)$. -/
theorem lowerGenSupportFun_anti {S A B : Set E} (hAB : A ⊆ B) (lam : E) :
    lowerGenSupportFun S B lam ≤ lowerGenSupportFun S A lam := by
  by_cases hS : S.Nonempty
  · rw [lowerGenSupportFun_of_nonempty hS, lowerGenSupportFun_of_nonempty hS]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun lam' ↦ ?_)
    exact iInf_le_iInf_of_subset fun u hu ↦ ⟨hu.1, hAB hu.2⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hS, lowerGenSupportFun_empty, lowerGenSupportFun_empty]

/-- Unconstrained lower generalized support function bounds the restricted one from below:
$\hat \sigma_S(\lambda) \le \hat \sigma_{S, A}(\lambda)$. -/
theorem lowerGenSupportFun_univ_le (S A : Set E) (lam : E) :
    lowerGenSupportFun S Set.univ lam ≤ lowerGenSupportFun S A lam :=
  lowerGenSupportFun_anti (Set.subset_univ A) lam

end SupportFunctions

/-! ### Directional Metric Subregularity and MSCQ -/

section DirectionalMSCQ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- A set-valued mapping $M : E \to \mathrm{Set}\, F$ is metrically subregular at $(\bar x, \bar y)$
in direction $d$ with constant $\kappa > 0$ if $\bar y \in M(\bar x)$ and there exist
$\rho, \delta > 0$ such that $d(x, M^{-1}(\bar y)) \le \kappa d(\bar y, M(x))$ for all
$x \in \bar x + V_{\rho, \delta}(d)$ with $M(x)$ nonempty. -/
def IsDirMetricallySubregularWith (M : E → Set F) (xBar : E) (yBar : F) (d : E) (κ : ℝ) : Prop :=
  yBar ∈ M xBar ∧ 0 < κ ∧ ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x : E, x - xBar ∈ dirNbhd d ρ δ → (M x).Nonempty →
      Metric.infDist x {z : E | yBar ∈ M z} ≤ κ * Metric.infDist yBar (M x)

/-- Definitional unfolding of `IsDirMetricallySubregularWith`. -/
theorem isDirMetricallySubregularWith_def (M : E → Set F) (xBar : E) (yBar : F) (d : E) (κ : ℝ) :
    IsDirMetricallySubregularWith M xBar yBar d κ =
      (yBar ∈ M xBar ∧ 0 < κ ∧ ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x : E, x - xBar ∈ dirNbhd d ρ δ → (M x).Nonempty →
          Metric.infDist x {z : E | yBar ∈ M z} ≤ κ * Metric.infDist yBar (M x)) := by
  rfl

/-- Logical characterization of `IsDirMetricallySubregularWith`. -/
@[simp]
theorem isDirMetricallySubregularWith_iff {M : E → Set F} {xBar : E} {yBar : F} {d : E} {κ : ℝ} :
    IsDirMetricallySubregularWith M xBar yBar d κ ↔
      yBar ∈ M xBar ∧ 0 < κ ∧ ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x : E, x - xBar ∈ dirNbhd d ρ δ → (M x).Nonempty →
          Metric.infDist x {z : E | yBar ∈ M z} ≤ κ * Metric.infDist yBar (M x) := by
  rw [isDirMetricallySubregularWith_def]

/-- Monotonicity of `IsDirMetricallySubregularWith` in the constant $\kappa$. -/
theorem IsDirMetricallySubregularWith.mono_const {M : E → Set F} {xBar : E} {yBar : F} {d : E}
    {κ₁ κ₂ : ℝ} (h : IsDirMetricallySubregularWith M xBar yBar d κ₁) (hκ : κ₁ ≤ κ₂) :
    IsDirMetricallySubregularWith M xBar yBar d κ₂ := by
  obtain ⟨hy, hκ₁, ρ, hρ, δ, hδ, hreg⟩ := h
  exact ⟨hy, lt_of_lt_of_le hκ₁ hκ, ρ, hρ, δ, hδ, fun x hx hMx ↦
    (hreg x hx hMx).trans (mul_le_mul_of_nonneg_right hκ Metric.infDist_nonneg)⟩

/-- The modulus of directional metric subregularity of $M$ at $(\bar x, \bar y)$ in direction $d$:
the infimum of `ENNReal.ofReal κ` over all valid directional subregularity constants $\kappa$. -/
noncomputable def dirSubregModulus (M : E → Set F) (xBar : E) (yBar : F) (d : E) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ κ : ℝ, IsDirMetricallySubregularWith M xBar yBar d κ ∧ q = ENNReal.ofReal κ}

/-- Definitional unfolding of `dirSubregModulus`. -/
theorem dirSubregModulus_def (M : E → Set F) (xBar : E) (yBar : F) (d : E) :
    dirSubregModulus M xBar yBar d =
      sInf {q : ℝ≥0∞ |
        ∃ κ : ℝ, IsDirMetricallySubregularWith M xBar yBar d κ ∧ q = ENNReal.ofReal κ} := by
  rfl

/-- Directional MSCQ with modulus bound $\kappa \ge 0$ for the constraint system $g(x) \in K$ at
$\bar x$ in direction $d$: $g(\bar x) \in K$ and for every $\kappa' > \kappa$, the multifunction
$M(x) = g(x) - K$ is metrically subregular at $(\bar x, 0)$ in direction $d$ with constant
$\kappa'$. This subsumes both any concrete constant $\kappa > 0$ and the exact infimum modulus. -/
def HasDirMSCQWith (g : E → F) (K : Set F) (xBar d : E) (κ : ℝ) : Prop :=
  g xBar ∈ K ∧ 0 ≤ κ ∧
    ∀ κ' > κ, IsDirMetricallySubregularWith (fun x ↦ (fun y ↦ g x - y) '' K) xBar 0 d κ'

/-- Definitional unfolding of `HasDirMSCQWith`. -/
theorem hasDirMSCQWith_def (g : E → F) (K : Set F) (xBar d : E) (κ : ℝ) :
    HasDirMSCQWith g K xBar d κ =
      (g xBar ∈ K ∧ 0 ≤ κ ∧
        ∀ κ' > κ, IsDirMetricallySubregularWith (fun x ↦ (fun y ↦ g x - y) '' K) xBar 0 d κ') := by
  rfl

/-- Logical characterization of `HasDirMSCQWith`. -/
@[simp]
theorem hasDirMSCQWith_iff {g : E → F} {K : Set F} {xBar d : E} {κ : ℝ} :
    HasDirMSCQWith g K xBar d κ ↔
      g xBar ∈ K ∧ 0 ≤ κ ∧
        ∀ κ' > κ, IsDirMetricallySubregularWith (fun x ↦ (fun y ↦ g x - y) '' K) xBar 0 d κ' := by
  rw [hasDirMSCQWith_def]

/-- Any concrete directional metric subregularity constant $\kappa > 0$ for $g(\cdot) - K$ implies
`HasDirMSCQWith g K xBar d κ`. -/
theorem hasDirMSCQWith_of_isDirMetricallySubregularWith {g : E → F} {K : Set F} {xBar d : E}
    {κ : ℝ} (hx : g xBar ∈ K)
    (h : IsDirMetricallySubregularWith (fun x ↦ (fun y ↦ g x - y) '' K) xBar 0 d κ) :
    HasDirMSCQWith g K xBar d κ :=
  ⟨hx, h.2.1.le, fun _ hκ' ↦ h.mono_const hκ'.le⟩

private lemma infDist_zero_sub_image_eq {K : Set F} (hK : K.Nonempty) (y : F) :
    Metric.infDist (0 : F) ((fun z ↦ y - z) '' K) = Metric.infDist y K := by
  have hne : ((fun z ↦ y - z) '' K).Nonempty := hK.image _
  refine le_antisymm ?_ ?_
  · refine Metric.le_infDist hK |>.2 fun z hz ↦ ?_
    calc Metric.infDist (0 : F) ((fun z ↦ y - z) '' K)
        ≤ dist (0 : F) (y - z) := Metric.infDist_le_dist_of_mem ⟨z, hz, rfl⟩
      _ = dist y z := by rw [dist_zero_left, norm_sub_rev, ← dist_eq_norm, dist_comm]
  · refine Metric.le_infDist hne |>.2 fun w hw ↦ ?_
    rcases hw with ⟨z, hz, rfl⟩
    calc Metric.infDist y K
        ≤ dist y z := Metric.infDist_le_dist_of_mem hz
      _ = dist (0 : F) (y - z) := by rw [dist_zero_left, dist_eq_norm]

/-- Direct distance form of `HasDirMSCQWith`: for every $\kappa' > \kappa$, there exist
$\rho, \delta > 0$ such that $d(x, g^{-1}(K)) \le \kappa' d(g(x), K)$ for all
$x \in \bar x + V_{\rho, \delta}(d)$. -/
theorem HasDirMSCQWith.exists_dist_bound {g : E → F} {K : Set F} {xBar d : E} {κ : ℝ}
    (h : HasDirMSCQWith g K xBar d κ) {κ' : ℝ} (hκ' : κ < κ') :
    ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x : E, x - xBar ∈ dirNbhd d ρ δ →
        Metric.infDist x (g ⁻¹' K) ≤ κ' * Metric.infDist (g x) K := by
  obtain ⟨hx, _, hall⟩ := h
  obtain ⟨_, _, ρ, hρ, δ, hδ, hreg⟩ := hall κ' hκ'
  refine ⟨ρ, hρ, δ, hδ, fun x hxnb ↦ ?_⟩
  have hne : ((fun y ↦ g x - y) '' K).Nonempty := ⟨g x - g xBar, g xBar, hx, rfl⟩
  have h1 := hreg x hxnb hne
  have hpre : {z : E | (0 : F) ∈ (fun y ↦ g z - y) '' K} = g ⁻¹' K := by
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, hzy⟩; rwa [sub_eq_zero.1 hzy]
    · intro hz; exact ⟨g z, hz, sub_self _⟩
  rwa [hpre, infDist_zero_sub_image_eq ⟨g xBar, hx⟩] at h1

/-- Direct distance form implies `HasDirMSCQWith`. -/
theorem hasDirMSCQWith_of_exists_dist_bound {g : E → F} {K : Set F} {xBar d : E} {κ : ℝ}
    (hx : g xBar ∈ K) (hκ : 0 < κ) (ρ : ℝ) (hρ : 0 < ρ) (δ : ℝ) (hδ : 0 < δ)
    (hreg : ∀ x : E, x - xBar ∈ dirNbhd d ρ δ →
      Metric.infDist x (g ⁻¹' K) ≤ κ * Metric.infDist (g x) K) :
    HasDirMSCQWith g K xBar d κ := by
  refine hasDirMSCQWith_of_isDirMetricallySubregularWith hx ?_
  refine ⟨⟨g xBar, hx, sub_self _⟩, hκ, ρ, hρ, δ, hδ, fun x hxnb _ ↦ ?_⟩
  have hpre : {z : E | (0 : F) ∈ (fun y ↦ g z - y) '' K} = g ⁻¹' K := by
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, hzy⟩; rwa [sub_eq_zero.1 hzy]
    · intro hz; exact ⟨g z, hz, sub_self _⟩
  rw [hpre, infDist_zero_sub_image_eq ⟨g xBar, hx⟩]
  exact hreg x hxnb

/-- Directional MSCQ holds at $\bar x$ in direction $d$ for $g(x) \in K$ if it holds with some
modulus $\kappa$. -/
def HasDirMSCQ (g : E → F) (K : Set F) (xBar d : E) : Prop :=
  ∃ κ : ℝ, HasDirMSCQWith g K xBar d κ

/-- Definitional unfolding of `HasDirMSCQ`. -/
theorem hasDirMSCQ_def (g : E → F) (K : Set F) (xBar d : E) :
    HasDirMSCQ g K xBar d = ∃ κ : ℝ, HasDirMSCQWith g K xBar d κ := by
  rfl

/-- Logical characterization of `HasDirMSCQ`. -/
@[simp]
theorem hasDirMSCQ_iff {g : E → F} {K : Set F} {xBar d : E} :
    HasDirMSCQ g K xBar d ↔ ∃ κ : ℝ, HasDirMSCQWith g K xBar d κ := by
  rw [hasDirMSCQ_def]

end DirectionalMSCQ

/-! ### Directional Optimality and Growth Conditions -/

section OptimalityGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional local optimality (Definition 3.1): $\bar x \in C$ is a local optimal solution of
$\min_{x \in C} f(x)$ in direction $d$ if there exist $\rho, \delta > 0$ such that
$f(x) \ge f(\bar x)$ for all $x \in C \cap (\bar x + V_{\rho, \delta}(d))$. -/
def IsDirLocalMinOn (f : E → ℝ) (C : Set E) (xBar d : E) : Prop :=
  xBar ∈ C ∧ ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x ∈ C, x - xBar ∈ dirNbhd d ρ δ → f xBar ≤ f x

/-- Definitional unfolding of `IsDirLocalMinOn`. -/
theorem isDirLocalMinOn_def (f : E → ℝ) (C : Set E) (xBar d : E) :
    IsDirLocalMinOn f C xBar d =
      (xBar ∈ C ∧ ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ C, x - xBar ∈ dirNbhd d ρ δ → f xBar ≤ f x) := by
  rfl

/-- Logical characterization of `IsDirLocalMinOn`. -/
@[simp]
theorem isDirLocalMinOn_iff {f : E → ℝ} {C : Set E} {xBar d : E} :
    IsDirLocalMinOn f C xBar d ↔
      xBar ∈ C ∧ ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ C, x - xBar ∈ dirNbhd d ρ δ → f xBar ≤ f x := by
  rw [isDirLocalMinOn_def]

/-- Directional second-order growth condition at $\bar x$ in direction $d$: there exist
$\kappa, \rho, \delta > 0$ such that $f(x) \ge f(\bar x) + \kappa \|x - \bar x\|^2$ for all
$x \in C \cap (\bar x + V_{\rho, \delta}(d))$. -/
def HasDirSecondOrderGrowth (f : E → ℝ) (C : Set E) (xBar d : E) : Prop :=
  xBar ∈ C ∧ ∃ κ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x ∈ C, x - xBar ∈ dirNbhd d ρ δ → f xBar + κ * ‖x - xBar‖ ^ 2 ≤ f x

/-- Definitional unfolding of `HasDirSecondOrderGrowth`. -/
theorem hasDirSecondOrderGrowth_def (f : E → ℝ) (C : Set E) (xBar d : E) :
    HasDirSecondOrderGrowth f C xBar d =
      (xBar ∈ C ∧ ∃ κ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ C, x - xBar ∈ dirNbhd d ρ δ → f xBar + κ * ‖x - xBar‖ ^ 2 ≤ f x) := by
  rfl

/-- Logical characterization of `HasDirSecondOrderGrowth`. -/
@[simp]
theorem hasDirSecondOrderGrowth_iff {f : E → ℝ} {C : Set E} {xBar d : E} :
    HasDirSecondOrderGrowth f C xBar d ↔
      xBar ∈ C ∧ ∃ κ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ C, x - xBar ∈ dirNbhd d ρ δ → f xBar + κ * ‖x - xBar‖ ^ 2 ≤ f x := by
  rw [hasDirSecondOrderGrowth_def]

/-- Directional second-order growth implies directional local optimality. -/
theorem HasDirSecondOrderGrowth.isDirLocalMinOn {f : E → ℝ} {C : Set E} {xBar d : E}
    (h : HasDirSecondOrderGrowth f C xBar d) : IsDirLocalMinOn f C xBar d := by
  obtain ⟨hx, κ, hκ, ρ, hρ, δ, hδ, hgrowth⟩ := h
  refine ⟨hx, ρ, hρ, δ, hδ, fun x hxC hxd ↦ ?_⟩
  have hsq : 0 ≤ κ * ‖x - xBar‖ ^ 2 := by positivity
  linarith [hgrowth x hxC hxd]

end OptimalityGrowth

section SecondOrderGrowth

variable {E : Type*} [NormedAddCommGroup E]

/-- Non-directional second-order growth condition at $\bar x$ on $C$: there exist
$\kappa, \delta > 0$ such that $f(x) \ge f(\bar x) + \kappa \|x - \bar x\|^2$ for all
$x \in C \cap B_\delta(\bar x)$. -/
def HasSecondOrderGrowth (f : E → ℝ) (C : Set E) (xBar : E) : Prop :=
  xBar ∈ C ∧ ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x ∈ C, ‖x - xBar‖ ≤ δ → f xBar + κ * ‖x - xBar‖ ^ 2 ≤ f x

/-- Definitional unfolding of `HasSecondOrderGrowth`. -/
theorem hasSecondOrderGrowth_def (f : E → ℝ) (C : Set E) (xBar : E) :
    HasSecondOrderGrowth f C xBar =
      (xBar ∈ C ∧ ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ C, ‖x - xBar‖ ≤ δ → f xBar + κ * ‖x - xBar‖ ^ 2 ≤ f x) := by
  rfl

/-- Logical characterization of `HasSecondOrderGrowth`. -/
@[simp]
theorem hasSecondOrderGrowth_iff {f : E → ℝ} {C : Set E} {xBar : E} :
    HasSecondOrderGrowth f C xBar ↔
      xBar ∈ C ∧ ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ C, ‖x - xBar‖ ≤ δ → f xBar + κ * ‖x - xBar‖ ^ 2 ≤ f x := by
  rw [hasSecondOrderGrowth_def]

/-- Standard second-order growth implies `IsLocalMinOn`. -/
theorem HasSecondOrderGrowth.isLocalMinOn {f : E → ℝ} {C : Set E} {xBar : E}
    (h : HasSecondOrderGrowth f C xBar) : IsLocalMinOn f C xBar := by
  obtain ⟨_, κ, hκ, δ, hδ, hgrowth⟩ := h
  rw [IsLocalMinOn, IsMinFilter, Metric.nhdsWithin_basis_ball.eventually_iff]
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hle : ‖x - xBar‖ ≤ δ := by
    have hx1 : x ∈ Metric.ball xBar δ := hx.1
    rw [Metric.mem_ball, dist_eq_norm] at hx1
    exact hx1.le
  have hsq : 0 ≤ κ * ‖x - xBar‖ ^ 2 := by positivity
  linarith [hgrowth x hx.2 hle]

end SecondOrderGrowth

/-! ### Lagrangians, Multipliers, and Constraint Qualifications -/

section LagrangianDefs

/-- The Lagrangian $L(x, \lambda) := f(x) + \langle \lambda, g(x) \rangle$. -/
def lagrangian {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E → ℝ) (g : E → F) (x : E) (lam : F) : ℝ :=
  f x + ⟪lam, g x⟫_ℝ

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E → ℝ) (g : E → F) (x : E) (lam : F) :
    lagrangian f g x lam = f x + ⟪lam, g x⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `lagrangian`. -/
@[simp]
theorem lagrangian_apply {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E → ℝ) (g : E → F) (x : E) (lam : F) :
    lagrangian f g x lam = f x + ⟪lam, g x⟫_ℝ := by
  rw [lagrangian_def]

/-- The second-order directional Lagrangian quadratic form
$\nabla_{xx}^2 L(\bar x, \lambda)(d, d) = \nabla^2 f(\bar x)(d, d) +
\langle \lambda, \nabla^2 g(\bar x)(d, d) \rangle$. -/
noncomputable def lagrangianHess {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E → ℝ) (g : E → F) (xBar : E) (lam : F) (d : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) xBar d d + ⟪lam, fderiv ℝ (fderiv ℝ g) xBar d d⟫_ℝ

/-- Definitional unfolding of `lagrangianHess`. -/
theorem lagrangianHess_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E → ℝ) (g : E → F) (xBar : E) (lam : F) (d : E) :
    lagrangianHess f g xBar lam d =
      fderiv ℝ (fderiv ℝ f) xBar d d + ⟪lam, fderiv ℝ (fderiv ℝ g) xBar d d⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `lagrangianHess`. -/
@[simp]
theorem lagrangianHess_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E → ℝ) (g : E → F) (xBar : E) (lam : F) (d : E) :
    lagrangianHess f g xBar lam d =
      fderiv ℝ (fderiv ℝ f) xBar d d + ⟪lam, fderiv ℝ (fderiv ℝ g) xBar d d⟫_ℝ := by
  rw [lagrangianHess_def]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The critical cone
$C(\bar x) := \{d \in E \mid \nabla g(\bar x) d \in T_K(g(\bar x)) \land
\langle \nabla f(\bar x), d \rangle \le 0\}$. -/
def criticalCone [CompleteSpace E] (f : E → ℝ) (g : E → F) (K : Set F) (xBar : E) : Set E :=
  {d : E | fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar) ∧ ⟪gradient f xBar, d⟫_ℝ ≤ 0}

/-- Definitional unfolding of `criticalCone`. -/
theorem criticalCone_def [CompleteSpace E] (f : E → ℝ) (g : E → F) (K : Set F) (xBar : E) :
    criticalCone f g K xBar =
      {d : E | fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar) ∧
        ⟪gradient f xBar, d⟫_ℝ ≤ 0} := by
  rfl

/-- Membership characterization for `criticalCone`. -/
@[simp]
theorem mem_criticalCone_iff [CompleteSpace E] {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E} :
    d ∈ criticalCone f g K xBar ↔
      fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar) ∧ ⟪gradient f xBar, d⟫_ℝ ≤ 0 := by
  rw [criticalCone_def, mem_ofPred_eq]

/-- The directional Mordukhovich (M-) multiplier set $\Lambda(\bar x; d)$:
multipliers $\lambda \in N_K(g(\bar x); \nabla g(\bar x) d)$ satisfying
$\nabla_x L(\bar x, \lambda) = 0$. -/
def dirMMultiplierSet [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : E → ℝ) (g : E → F) (K : Set F) (xBar d : E) : Set F :=
  {lam : F | lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) ∧
    gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0}

/-- Definitional unfolding of `dirMMultiplierSet`. -/
theorem dirMMultiplierSet_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : E → ℝ) (g : E → F) (K : Set F) (xBar d : E) :
    dirMMultiplierSet f g K xBar d =
      {lam : F | lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) ∧
        gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0} := by
  rfl

/-- Membership characterization for `dirMMultiplierSet`. -/
@[simp]
theorem mem_dirMMultiplierSet_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E} {lam : F} :
    lam ∈ dirMMultiplierSet f g K xBar d ↔
      lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) ∧
      gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 := by
  rw [dirMMultiplierSet_def, mem_ofPred_eq]

/-- The directional Clarke multiplier set $\Lambda^c(\bar x; d)$:
multipliers $\lambda \in N_K^c(g(\bar x); \nabla g(\bar x) d)$ satisfying
$\nabla_x L(\bar x, \lambda) = 0$. -/
def dirClarkeMultiplierSet [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : E → ℝ) (g : E → F) (K : Set F) (xBar d : E) : Set F :=
  {lam : F | lam ∈ dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) ∧
    gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0}

/-- Definitional unfolding of `dirClarkeMultiplierSet`. -/
theorem dirClarkeMultiplierSet_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : E → ℝ) (g : E → F) (K : Set F) (xBar d : E) :
    dirClarkeMultiplierSet f g K xBar d =
      {lam : F | lam ∈ dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) ∧
        gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0} := by
  rfl

/-- Membership characterization for `dirClarkeMultiplierSet`. -/
@[simp]
theorem mem_dirClarkeMultiplierSet_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E} {lam : F} :
    lam ∈ dirClarkeMultiplierSet f g K xBar d ↔
      lam ∈ dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) ∧
      gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 := by
  rw [dirClarkeMultiplierSet_def, mem_ofPred_eq]

/-- The directional first-order sufficient condition for metric subregularity (FOSCMS):
$\nabla g(\bar x)^T \lambda = 0$ and $\lambda \in N_K(g(\bar x); \nabla g(\bar x) d)$ imply
$\lambda = 0$. -/
def HasDirFOSCMS [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (g : E → F) (K : Set F) (xBar d : E) : Prop :=
  ∀ lam : F, (fderiv ℝ g xBar).adjoint lam = 0 →
    lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) → lam = 0

/-- Definitional unfolding of `HasDirFOSCMS`. -/
theorem hasDirFOSCMS_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (g : E → F) (K : Set F) (xBar d : E) :
    HasDirFOSCMS g K xBar d =
      (∀ lam : F, (fderiv ℝ g xBar).adjoint lam = 0 →
        lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) → lam = 0) := by
  rfl

/-- Logical characterization of `HasDirFOSCMS`. -/
@[simp]
theorem hasDirFOSCMS_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} :
    HasDirFOSCMS g K xBar d ↔
      ∀ lam : F, (fderiv ℝ g xBar).adjoint lam = 0 →
        lam ∈ dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) → lam = 0 := by
  rw [hasDirFOSCMS_def]

/-- Directional Robinson's constraint qualification (DirRCQ):
$\nabla g(\bar x)^T \lambda = 0$ and $\lambda \in N_K^c(g(\bar x); \nabla g(\bar x) d)$ imply
$\lambda = 0$. -/
def HasDirRCQ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (g : E → F) (K : Set F) (xBar d : E) : Prop :=
  ∀ lam : F, (fderiv ℝ g xBar).adjoint lam = 0 →
    lam ∈ dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) → lam = 0

/-- Definitional unfolding of `HasDirRCQ`. -/
theorem hasDirRCQ_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (g : E → F) (K : Set F) (xBar d : E) :
    HasDirRCQ g K xBar d =
      (∀ lam : F, (fderiv ℝ g xBar).adjoint lam = 0 →
        lam ∈ dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) → lam = 0) := by
  rfl

/-- Logical characterization of `HasDirRCQ`. -/
@[simp]
theorem hasDirRCQ_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} :
    HasDirRCQ g K xBar d ↔
      ∀ lam : F, (fderiv ℝ g xBar).adjoint lam = 0 →
        lam ∈ dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) → lam = 0 := by
  rw [hasDirRCQ_def]

/-- DirRCQ implies FOSCMS since
$N_K(g(\bar x); \nabla g(\bar x) d) \subseteq N_K^c(g(\bar x); \nabla g(\bar x) d)$. -/
theorem HasDirRCQ.hasDirFOSCMS [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} (h : HasDirRCQ g K xBar d) :
    HasDirFOSCMS g K xBar d := fun lam hadj hmem ↦
  h lam hadj (subset_closure (subset_convexHull ℝ _ hmem))

/-- The directional nondegeneracy condition:
$\nabla g(\bar x)^T \lambda = 0$ and $\lambda \in \mathrm{span}(N_K(g(\bar x); \nabla g(\bar x) d))$
imply $\lambda = 0$. -/
def HasDirNondegeneracy [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (g : E → F) (K : Set F) (xBar d : E) : Prop :=
  ∀ lam : F, (fderiv ℝ g xBar).adjoint lam = 0 →
    lam ∈ Submodule.span ℝ (dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d)) → lam = 0

/-- Definitional unfolding of `HasDirNondegeneracy`. -/
theorem hasDirNondegeneracy_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (g : E → F) (K : Set F) (xBar d : E) :
    HasDirNondegeneracy g K xBar d =
      (∀ lam : F, (fderiv ℝ g xBar).adjoint lam = 0 →
        lam ∈ Submodule.span ℝ (dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d)) →
        lam = 0) := by
  rfl

/-- Logical characterization of `HasDirNondegeneracy`. -/
@[simp]
theorem hasDirNondegeneracy_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} :
    HasDirNondegeneracy g K xBar d ↔
      ∀ lam : F, (fderiv ℝ g xBar).adjoint lam = 0 →
        lam ∈ Submodule.span ℝ (dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d)) →
        lam = 0 := by
  rw [hasDirNondegeneracy_def]

/-- Directional nondegeneracy implies DirRCQ in finite-dimensional spaces. -/
theorem HasDirNondegeneracy.hasDirRCQ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : E → F} {K : Set F} {xBar d : E} (h : HasDirNondegeneracy g K xBar d) :
    HasDirRCQ g K xBar d := by
  intro lam hadj hmem
  let S := Submodule.span ℝ (dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d))
  have hcl : IsClosed (S : Set F) := Submodule.isClosed_of_finiteDimensional S
  have hsub : dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) ⊆ (S : Set F) := by
    rw [dirClarkeNormalCone_def]
    exact closure_minimal (convexHull_min Submodule.subset_span S.convex) hcl
  exact h lam hadj (hsub hmem)

end LagrangianDefs

/-! ### Second-Order Taylor Remainder for $C^2$ Maps -/

section Taylor

/-- Second-order Taylor remainder estimate for a $C^2$ map $h : E \to F$ at $\bar x$:
for every $\varepsilon > 0$, there exists $\delta > 0$ such that for all $v$ with $\|v\| < \delta$,
$\|h(\bar x + v) - h(\bar x) - Dh(\bar x) v - \frac{1}{2} D^2 h(\bar x)(v, v)\|
\le \varepsilon \|v\|^2$. -/
theorem taylor_second_order_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F} {xBar : E}
    (hh : ContDiffAt ℝ 2 h xBar) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ v : E, ‖v‖ < δ →
      ‖h (xBar + v) - h xBar - fderiv ℝ h xBar v -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ h) xBar v v‖ ≤ ε * ‖v‖ ^ 2 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) xBar :=
    hh.fderiv_right (m := (1 : ℕ)) (by norm_num)
  have hcont_d2 : ContinuousAt (fderiv ℝ (fderiv ℝ h)) xBar :=
    h1.continuousAt_fderiv one_ne_zero
  have hdiff_d1 : ∀ᶠ y in 𝓝 xBar, DifferentiableAt ℝ (fderiv ℝ h) y :=
    (h1.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt one_ne_zero
  have hdiff_h : ∀ᶠ y in 𝓝 xBar, DifferentiableAt ℝ h y :=
    (hh.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hall := (hcont_d2.eventually (Metric.ball_mem_nhds _ hε)).and (hdiff_d1.and hdiff_h)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  let D1 := fderiv ℝ h xBar
  let D2 := fderiv ℝ (fderiv ℝ h) xBar
  let ψ : ℝ → F := fun t ↦
    h (xBar + t • v) - h xBar - t • D1 v - ((1 / 2 : ℝ) * t ^ 2) • D2 v v
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ h) (xBar + t • v) - D2‖ < ε ∧
      DifferentiableAt ℝ (fderiv ℝ h) (xBar + t • v) ∧
      DifferentiableAt ℝ h (xBar + t • v) := fun t ht ↦ by
    have hd : dist (xBar + t • v) xBar < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
    have hb := hball hd
    exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hb.1, hb.2.1, hb.2.2⟩
  have hη_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ h (xBar + t • v) - D1 - t • D2 v‖ ≤ ε * ‖v‖ := fun t ht ↦ by
    let η : ℝ → (E →L[ℝ] F) := fun s ↦ fderiv ℝ h (xBar + s • v) - D1 - s • D2 v
    have hη_deriv : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivAt η ((fderiv ℝ (fderiv ℝ h) (xBar + s • v) - D2) v) s := fun s hs ↦ by
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have hlin : HasDerivAt (fun u : ℝ ↦ xBar + u • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add xBar
      have hcomp : HasDerivAt (fun u : ℝ ↦ fderiv ℝ h (xBar + u • v))
          (fderiv ℝ (fderiv ℝ h) (xBar + s • v) v) s :=
        HasFDerivAt.comp_hasDerivAt s (hseg s hs1).2.1.hasFDerivAt hlin
      have hlin2 : HasDerivAt (fun u : ℝ ↦ u • D2 v) (D2 v) s := by
        simpa using (hasDerivAt_id s).smul_const (D2 v)
      have hsub := (hcomp.sub_const D1).sub hlin2
      convert hsub using 1
    have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := η) (s := Icc (0 : ℝ) t) (C := ε * ‖v‖)
      (fun s hs ↦ (hη_deriv s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        exact ((fderiv ℝ (fderiv ℝ h) (xBar + s • v) - D2).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hseg s hs1).1.le (norm_nonneg v)))
      (convex_Icc 0 t) (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
    have hη0 : η 0 = 0 := by simp [η, D1]
    rw [hη0, sub_zero, Real.norm_of_nonneg (sub_nonneg.2 ht.1), sub_zero] at hbd
    exact hbd.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ ((fderiv ℝ h (xBar + t • v) - D1 - t • D2 v) v) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ xBar + u • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add xBar
    have hcomp : HasDerivAt (fun u : ℝ ↦ h (xBar + u • v)) (fderiv ℝ h (xBar + t • v) v) t :=
      HasFDerivAt.comp_hasDerivAt t (hseg t ht).2.2.hasFDerivAt hlin
    have hlin1 : HasDerivAt (fun u : ℝ ↦ u • D1 v) (D1 v) t := by
      simpa using (hasDerivAt_id t).smul_const (D1 v)
    have hquad : HasDerivAt (fun u : ℝ ↦ ((1 / 2 : ℝ) * u ^ 2) • D2 v v) (t • D2 v v) t := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) t t := by
        have := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
        convert this using 1
        ring
      exact hsq.smul_const (D2 v v)
    have hcomb := ((hcomp.sub_const (h xBar)).sub hlin1).sub hquad
    convert hcomb using 1
  have hfinal := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ψ) (s := Icc (0 : ℝ) 1) (C := ε * ‖v‖ ^ 2)
    (fun t ht ↦ (hψ_deriv t ht).hasDerivWithinAt)
    (fun t ht ↦ by
      have h1 := ((fderiv ℝ h (xBar + t • v) - D1 - t • D2 v).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hη_bound t ht) (norm_nonneg v))
      simpa [sq, mul_assoc] using h1)
    (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = h (xBar + v) - h xBar - D1 v - (1 / 2 : ℝ) • D2 v v := by
    simp [ψ]
  rw [hψ0, hψ1, sub_zero, sub_zero, norm_one, mul_one] at hfinal
  exact hfinal

/-- Derivative identity relating `gradient` and `fderiv`:
$\langle \nabla f(x), v \rangle = Df(x) v$. -/
theorem inner_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (v : E) :
    ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v := by
  simp [gradient]

/-- Gradient identity for the Lagrangian: for differentiable $f, g$,
$\nabla_x L(\bar x, \lambda) = \nabla f(\bar x) + (\nabla g(\bar x))^T \lambda$. -/
theorem gradient_lagrangian {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → ℝ} {g : E → F} {xBar : E} (hf : DifferentiableAt ℝ f xBar)
    (hg : DifferentiableAt ℝ g xBar) (lam : F) :
    gradient (fun x ↦ lagrangian f g x lam) xBar =
      gradient f xBar + (fderiv ℝ g xBar).adjoint lam := by
  have hlin : HasFDerivAt (fun x ↦ ⟪lam, g x⟫_ℝ)
      ((innerSL ℝ lam).comp (fderiv ℝ g xBar)) xBar :=
    (innerSL ℝ lam).hasFDerivAt.comp xBar hg.hasFDerivAt
  have hL : HasFDerivAt (fun x ↦ lagrangian f g x lam)
      (fderiv ℝ f xBar + (innerSL ℝ lam).comp (fderiv ℝ g xBar)) xBar :=
    hf.hasFDerivAt.add hlin
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_eq_fderiv (f := fun x ↦ lagrangian f g x lam), hL.fderiv,
    add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_add_left, inner_gradient_eq_fderiv, ContinuousLinearMap.adjoint_inner_left]

end Taylor

end Papers.arxiv_2404_17696
