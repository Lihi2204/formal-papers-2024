module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/abs/2406.01773. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Papers.arxiv_2406_01773.NormalsAndActiveRegions
public import TauCeti.Geometry.Manifold.Instances.Sphere

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Parallel Body $P_\varepsilon$ and $C^1$ Radial Boundary Regularity

Parallel-body geometry and $C^1$ radial boundary regularity from Section 2
(`\label{SectionMorseTheor}`, lines 238–262) of Nasonov–Panina–Siersma,
*Concurrent normals problem for convex polytopes and Euclidean distance degree*
(`arXiv:2406.01773v2`), formalized under standard Lean axioms:

- **Parallel body and $C^1$ half-squared distance**: `parallelBody P ε`
  ($P + \varepsilon \overline B$), 1-Lipschitz nearest-point projection
  `lipschitzWith_nearestPointProj_of_isComplete`, $C^1$ half-squared distance
  `hasFDerivAt_halfDistSq_of_isComplete`, and frontier characterization
  `mem_frontier_parallelBody_iff_of_isComplete`.
- **Radial boundary and $C^1$ sphere regularity**: `radialBoundary P y ε`, `sqdRadial P y ε`,
  Fréchet differentiability of `radialAmbient` and `sqdHomog` off `0`, and $C^1$ manifold
  regularity `contMDiff_one_radialBoundary` and `contMDiff_one_sqdRadial`.

## Main declarations

- `Papers.arxiv_2406_01773.parallelBody`, `Papers.arxiv_2406_01773.halfDistSq`,
  `Papers.arxiv_2406_01773.lipschitzWith_nearestPointProj_of_isComplete`,
  `Papers.arxiv_2406_01773.hasFDerivAt_halfDistSq_of_isComplete`,
  `Papers.arxiv_2406_01773.mem_frontier_parallelBody_iff_of_isComplete`
- `Papers.arxiv_2406_01773.radialBoundary`, `Papers.arxiv_2406_01773.sqdRadial`,
  `Papers.arxiv_2406_01773.parallelNormalMap`,
  `Papers.arxiv_2406_01773.contMDiff_one_radialBoundary`,
  `Papers.arxiv_2406_01773.contMDiff_one_sqdRadial`

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v2`), Section 2:
- Lines 246–254: `parallelBody`, `halfDistSq`, `radialBoundary`, `sqdRadial`,
  `contMDiff_one_radialBoundary`, `contMDiff_one_sqdRadial`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff Manifold Topology

namespace Papers.arxiv_2406_01773

section ParallelBodyDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- The **parallel body** $P_\varepsilon = P + \varepsilon \overline{B}$ of a set $P \subseteq E$
at radius $\varepsilon$. -/
def parallelBody (P : Set E) (ε : ℝ) : Set E :=
  P + Metric.closedBall 0 ε

/-- Definitional unfolding of `parallelBody`. -/
theorem parallelBody_def (P : Set E) (ε : ℝ) :
    parallelBody P ε = P + Metric.closedBall 0 ε := by rfl

@[simp]
theorem mem_parallelBody_iff {P : Set E} {ε : ℝ} {x : E} :
    x ∈ parallelBody P ε ↔ ∃ p ∈ P, ‖x - p‖ ≤ ε := by
  rw [parallelBody_def, Set.mem_add]
  refine ⟨fun ⟨p, hp, b, hb, hpb⟩ ↦ ⟨p, hp, ?_⟩, fun ⟨p, hp, hnorm⟩ ↦ ⟨p, hp, x - p, ?_, ?_⟩⟩
  · rw [← hpb, add_sub_cancel_left]
    simpa [Metric.mem_closedBall, dist_zero_right] using hb
  · simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
  · exact add_sub_cancel p x

/-- The **half-squared distance** $\frac{1}{2}\|x - \pi_P(x)\|^2$ to a set $P \subseteq E$. -/
noncomputable def halfDistSq (P : Set E) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖x - Metric.nearestPointProj P x‖ ^ 2

/-- Definitional unfolding of `halfDistSq`. -/
theorem halfDistSq_def (P : Set E) (x : E) :
    halfDistSq P x = (1 / 2 : ℝ) * ‖x - Metric.nearestPointProj P x‖ ^ 2 := by rfl

@[simp]
theorem halfDistSq_apply (P : Set E) (x : E) :
    halfDistSq P x = (1 / 2 : ℝ) * ‖x - Metric.nearestPointProj P x‖ ^ 2 := by rfl

end ParallelBodyDefs

section RadialDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **radial boundary function** $r(\theta)$ of `parallelBody P ε` from $y$: the infimum
(unique positive root when $y \in \mathrm{int}(P)$ and $\varepsilon > 0$) of $t > 0$ such that
$y + t\theta \in \partial P_\varepsilon$. -/
noncomputable def radialBoundary (P : Set E) (y : E) (ε : ℝ) (θ : Metric.sphere (0 : E) 1) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ y + t • (θ : E) ∈ frontier (parallelBody P ε)}

/-- Definitional unfolding of `radialBoundary`. -/
theorem radialBoundary_def (P : Set E) (y : E) (ε : ℝ) (θ : Metric.sphere (0 : E) 1) :
    radialBoundary P y ε θ =
      sInf {t : ℝ | 0 < t ∧ y + t • (θ : E) ∈ frontier (parallelBody P ε)} := by rfl

/-- The **radial squared-distance function** $\mathrm{SQD}_{y,\varepsilon}$ pulled back to the
unit sphere via $\theta \mapsto r(\theta)^2 = \|(y + r(\theta)\theta) - y\|^2$. -/
noncomputable def sqdRadial (P : Set E) (y : E) (ε : ℝ) (θ : Metric.sphere (0 : E) 1) : ℝ :=
  (radialBoundary P y ε θ) ^ 2

/-- Definitional unfolding of `sqdRadial`. -/
theorem sqdRadial_def (P : Set E) (y : E) (ε : ℝ) (θ : Metric.sphere (0 : E) 1) :
    sqdRadial P y ε θ = (radialBoundary P y ε θ) ^ 2 := by rfl

@[simp]
theorem sqdRadial_apply (P : Set E) (y : E) (ε : ℝ) (θ : Metric.sphere (0 : E) 1) :
    sqdRadial P y ε θ = (radialBoundary P y ε θ) ^ 2 := by rfl

/-- Ambient radial boundary map on $E \setminus \{0\}$ (`0` at `0`), homogeneous of degree $-1$:
for $w \ne 0$, $y + \mathrm{radialAmbient}(w)\, w \in \partial P_\varepsilon$. -/
noncomputable def radialAmbient (P : Set E) (y : E) (ε : ℝ) (w : E) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ y + t • w ∈ frontier (parallelBody P ε)}

/-- Homogeneous degree-$0$ ambient extension of `sqdRadial` to $E$ (`0` at `0`). -/
noncomputable def sqdHomog (P : Set E) (y : E) (ε : ℝ) (w : E) : ℝ :=
  (radialAmbient P y ε w * ‖w‖) ^ 2

theorem radialAmbient_coe_sphere (P : Set E) (y : E) (ε : ℝ) (θ : Metric.sphere (0 : E) 1) :
    radialAmbient P y ε (θ : E) = radialBoundary P y ε θ := by rfl

theorem sqdHomog_coe_sphere (P : Set E) (y : E) (ε : ℝ) (θ : Metric.sphere (0 : E) 1) :
    sqdHomog P y ε (θ : E) = sqdRadial P y ε θ := by
  simp [sqdHomog, radialAmbient_coe_sphere]

/-- Forward bijection map sending a normal base $z \in \partial P$ from $y$ to its corresponding
point $z + \varepsilon \|z - y\|^{-1}(z - y) \in \partial P_\varepsilon$. -/
noncomputable def parallelNormalMap (y : E) (ε : ℝ) (z : E) : E :=
  z + ε • ‖z - y‖⁻¹ • (z - y)

/-- Definitional unfolding of `parallelNormalMap`. -/
theorem parallelNormalMap_def (y : E) (ε : ℝ) (z : E) :
    parallelNormalMap y ε z = z + ε • ‖z - y‖⁻¹ • (z - y) := by rfl

end RadialDefs

section ParallelBodyProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For convex $P$, `parallelBody P ε` is convex. -/
theorem convex_parallelBody {P : Set E} (hP_conv : Convex ℝ P) (ε : ℝ) :
    Convex ℝ (parallelBody P ε) :=
  hP_conv.add (convex_closedBall 0 ε)

/-- `sqdRadial P y ε θ` equals the squared distance $\|(y + r(\theta)\theta) - y\|^2$. -/
theorem sqdRadial_eq_norm_sub_sq (P : Set E) (y : E) (ε : ℝ) (θ : Metric.sphere (0 : E) 1) :
    sqdRadial P y ε θ = ‖(y + radialBoundary P y ε θ • (θ : E)) - y‖ ^ 2 := by
  rw [sqdRadial_def, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
    Real.norm_eq_abs, sq_abs]

/-- Variational inequality characterization of `Metric.nearestPointProj P x` for a nonempty
complete convex set $P$. -/
theorem nearestPointProj_eq_iff_of_isComplete {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) {x z : E} :
    Metric.nearestPointProj P x = z ↔ z ∈ P ∧ ∀ p ∈ P, ⟪x - z, p - z⟫ ≤ 0 := by
  have hunp : x ∈ Metric.unpSet P := by
    rw [Metric.unpSet_eq_univ_of_isComplete_convex hP_ne hP_comp hP_conv]
    exact Set.mem_univ x
  rw [← Metric.mem_metricProjSet_iff_inner_le_zero hP_conv,
    Metric.metricProjSet_eq_singleton_of_mem_unpSet hunp, Set.mem_singleton_iff, eq_comm]

theorem nearestPointProj_mem_of_isComplete_convex {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) (x : E) :
    Metric.nearestPointProj P x ∈ P :=
  ((nearestPointProj_eq_iff_of_isComplete hP_ne hP_comp hP_conv).mp rfl).1

theorem inner_sub_nearestPointProj_le_zero_of_isComplete {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) (x : E) {p : E} (hp : p ∈ P) :
    ⟪x - Metric.nearestPointProj P x, p - Metric.nearestPointProj P x⟫ ≤ 0 :=
  ((nearestPointProj_eq_iff_of_isComplete hP_ne hP_comp hP_conv).mp rfl).2 p hp

theorem norm_sub_nearestPointProj_le_of_isComplete {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) (x : E) {p : E} (hp : p ∈ P) :
    ‖x - Metric.nearestPointProj P x‖ ≤ ‖x - p‖ := by
  have hunp : x ∈ Metric.unpSet P := by
    rw [Metric.unpSet_eq_univ_of_isComplete_convex hP_ne hP_comp hP_conv]
    exact Set.mem_univ x
  have hne := Metric.metricProjSet_nonempty_of_mem_unpSet hunp
  simpa [dist_eq_norm] using Metric.dist_nearestPointProj_le hne hp

/-- Nearest-point projection onto a nonempty complete convex set is $1$-Lipschitz. -/
theorem lipschitzWith_nearestPointProj_of_isComplete {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) :
    LipschitzWith 1 (Metric.nearestPointProj P) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  set z₁ := Metric.nearestPointProj P x₁
  set z₂ := Metric.nearestPointProj P x₂
  have hz₁ : z₁ ∈ P := nearestPointProj_mem_of_isComplete_convex hP_ne hP_comp hP_conv x₁
  have hz₂ : z₂ ∈ P := nearestPointProj_mem_of_isComplete_convex hP_ne hP_comp hP_conv x₂
  have h₁ : ⟪x₁ - z₁, z₂ - z₁⟫ ≤ 0 :=
    inner_sub_nearestPointProj_le_zero_of_isComplete hP_ne hP_comp hP_conv x₁ hz₂
  have h₂ : ⟪x₂ - z₂, z₁ - z₂⟫ ≤ 0 :=
    inner_sub_nearestPointProj_le_zero_of_isComplete hP_ne hP_comp hP_conv x₂ hz₁
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ ⟪x₁ - x₂, z₁ - z₂⟫ := by
    have hid : ⟪x₁ - x₂, z₁ - z₂⟫ - ‖z₁ - z₂‖ ^ 2 =
        -⟪x₁ - z₁, z₂ - z₁⟫ - ⟪x₂ - z₂, z₁ - z₂⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have hx : x₁ - x₂ = (x₁ - z₁) - (x₂ - z₂) + (z₁ - z₂) := by abel
      have hz : z₂ - z₁ = -(z₁ - z₂) := by abel
      rw [hx, hz, inner_neg_right, inner_add_left, inner_sub_left]
      ring
    linarith
  have hcs : ⟪x₁ - x₂, z₁ - z₂⟫ ≤ ‖x₁ - x₂‖ * ‖z₁ - z₂‖ := real_inner_le_norm _ _
  by_cases h0 : ‖z₁ - z₂‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖z₁ - z₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Exact quadratic remainder bound for `halfDistSq P`. -/
private lemma abs_halfDistSq_sub_inner_le_of_isComplete {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) (x h : E) :
    |halfDistSq P (x + h) - halfDistSq P x - ⟪x - Metric.nearestPointProj P x, h⟫| ≤
      (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
  set z := Metric.nearestPointProj P x
  set z' := Metric.nearestPointProj P (x + h)
  have hz : z ∈ P := nearestPointProj_mem_of_isComplete_convex hP_ne hP_comp hP_conv x
  have hz' : z' ∈ P := nearestPointProj_mem_of_isComplete_convex hP_ne hP_comp hP_conv (x + h)
  have hle₁ : ‖x + h - z'‖ ≤ ‖x + h - z‖ :=
    norm_sub_nearestPointProj_le_of_isComplete hP_ne hP_comp hP_conv (x + h) hz
  have hle₂ : ‖x - z‖ ≤ ‖x - z'‖ :=
    norm_sub_nearestPointProj_le_of_isComplete hP_ne hP_comp hP_conv x hz'
  have hsq₁ : ‖x + h - z'‖ ^ 2 ≤ ‖x - z‖ ^ 2 + 2 * ⟪x - z, h⟫ + ‖h‖ ^ 2 := by
    have h1 : ‖x + h - z'‖ ^ 2 ≤ ‖(x - z) + h‖ ^ 2 := by
      have heq : x + h - z = (x - z) + h := by abel
      rw [← heq]
      exact pow_le_pow_left₀ (norm_nonneg _) hle₁ 2
    simpa [norm_add_sq_real] using h1
  have hsq₂ : ‖x - z‖ ^ 2 ≤ ‖x + h - z'‖ ^ 2 - 2 * ⟪x + h - z', h⟫ + ‖h‖ ^ 2 := by
    have h2 : ‖x - z‖ ^ 2 ≤ ‖(x + h - z') - h‖ ^ 2 := by
      have heq : x - z' = (x + h - z') - h := by abel
      rw [← heq]
      exact pow_le_pow_left₀ (norm_nonneg _) hle₂ 2
    rw [norm_sub_sq_real (x + h - z') h] at h2
    exact h2
  have hlip : ‖z' - z‖ ≤ ‖h‖ := by
    have := (lipschitzWith_nearestPointProj_of_isComplete hP_ne hP_comp hP_conv).dist_le_mul
      (x + h) x
    simpa [dist_eq_norm] using this
  have hcs : ⟪z' - z, h⟫ ≤ ‖h‖ ^ 2 := by
    calc ⟪z' - z, h⟫ ≤ ‖z' - z‖ * ‖h‖ := real_inner_le_norm _ _
      _ ≤ ‖h‖ * ‖h‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = ‖h‖ ^ 2 := (sq _).symm
  have hdiff_inner : ⟪x + h - z', h⟫ - ⟪x - z, h⟫ = ‖h‖ ^ 2 - ⟪z' - z, h⟫ := by
    rw [← inner_sub_left]
    have heq : (x + h - z') - (x - z) = h - (z' - z) := by abel
    rw [heq, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [halfDistSq_def, halfDistSq_def, abs_le]
  constructor <;> linarith

/-- Fréchet derivative of `halfDistSq P` for a nonempty complete convex set $P$. -/
theorem hasFDerivAt_halfDistSq_of_isComplete {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) (x : E) :
    HasFDerivAt (halfDistSq P) (innerSL ℝ (x - Metric.nearestPointProj P x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (mul_pos (by norm_num : (0 : ℝ) < 2) hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs]
  have h1 := abs_halfDistSq_sub_inner_le_of_isComplete hP_ne hP_comp hP_conv x h
  simp only [innerSL_apply_apply]
  have hnn : 0 ≤ ‖h‖ := norm_nonneg h
  nlinarith

theorem contDiff_one_halfDistSq_of_isComplete {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) :
    ContDiff ℝ 1 (halfDistSq P) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_halfDistSq_of_isComplete hP_ne hP_comp hP_conv x).differentiableAt,
    ?_⟩
  have hfeq : fderiv ℝ (halfDistSq P) = fun x ↦ innerSL ℝ (x - Metric.nearestPointProj P x) :=
    funext fun x ↦ (hasFDerivAt_halfDistSq_of_isComplete hP_ne hP_comp hP_conv x).fderiv
  rw [hfeq]
  exact (innerSL ℝ).continuous.comp
    (continuous_id.sub
      (lipschitzWith_nearestPointProj_of_isComplete hP_ne hP_comp hP_conv).continuous)

theorem mem_parallelBody_iff_norm_sub_nearestPointProj_le_of_isComplete {P : Set E}
    (hP_ne : P.Nonempty) (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) {ε : ℝ} {x : E} :
    x ∈ parallelBody P ε ↔ ‖x - Metric.nearestPointProj P x‖ ≤ ε := by
  rw [mem_parallelBody_iff]
  refine ⟨fun ⟨p, hp, hle⟩ ↦
      (norm_sub_nearestPointProj_le_of_isComplete hP_ne hP_comp hP_conv x hp).trans hle,
    fun hle ↦ ⟨Metric.nearestPointProj P x,
      nearestPointProj_mem_of_isComplete_convex hP_ne hP_comp hP_conv x, hle⟩⟩

theorem isClosed_parallelBody_of_isComplete {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) (ε : ℝ) :
    IsClosed (parallelBody P ε) := by
  have heq : parallelBody P ε = {x : E | ‖x - Metric.nearestPointProj P x‖ ≤ ε} :=
    Set.ext fun _ ↦
      mem_parallelBody_iff_norm_sub_nearestPointProj_le_of_isComplete hP_ne hP_comp hP_conv
  rw [heq]
  exact isClosed_le (continuous_norm.comp
    (continuous_id.sub
      (lipschitzWith_nearestPointProj_of_isComplete hP_ne hP_comp hP_conv).continuous))
    continuous_const

theorem mem_interior_parallelBody_iff_of_isComplete {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) {ε : ℝ} (hε : 0 < ε) {x : E} :
    x ∈ interior (parallelBody P ε) ↔ ‖x - Metric.nearestPointProj P x‖ < ε := by
  set φ : E → ℝ := fun w ↦ ‖w - Metric.nearestPointProj P w‖
  have hφ_cont : Continuous φ :=
    continuous_norm.comp (continuous_id.sub
      (lipschitzWith_nearestPointProj_of_isComplete hP_ne hP_comp hP_conv).continuous)
  refine ⟨fun hx ↦ ?_, fun hlt ↦ ?_⟩
  · have hx_le : φ x ≤ ε :=
      (mem_parallelBody_iff_norm_sub_nearestPointProj_le_of_isComplete hP_ne hP_comp hP_conv).mp
        (interior_subset hx)
    refine lt_of_le_of_ne hx_le fun heq ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    set z := Metric.nearestPointProj P x
    set v := x - z
    have hv_norm : ‖v‖ = ε := heq
    let t : ℝ := r / (2 * ε)
    have ht : 0 < t := div_pos hr (by positivity)
    have ht1 : 0 ≤ 1 + t := by linarith
    have hmem : x + t • v ∈ parallelBody P ε := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul t v,
        Real.norm_of_nonneg ht.le, hv_norm]
      dsimp [t]; field_simp; linarith
    have hproj_xt : Metric.nearestPointProj P (x + t • v) = z := by
      rw [nearestPointProj_eq_iff_of_isComplete hP_ne hP_comp hP_conv]
      refine ⟨nearestPointProj_mem_of_isComplete_convex hP_ne hP_comp hP_conv x, fun p hp ↦ ?_⟩
      have hsub : x + t • v - z = (1 + t : ℝ) • v := by simp [v]; module
      rw [hsub, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos ht1
        (inner_sub_nearestPointProj_le_zero_of_isComplete hP_ne hP_comp hP_conv x hp)
    have hle_xt : ‖x + t • v - z‖ ≤ ε := by
      rw [← hproj_xt]
      exact (mem_parallelBody_iff_norm_sub_nearestPointProj_le_of_isComplete
        hP_ne hP_comp hP_conv).mp hmem
    have hsub : x + t • v - z = (1 + t : ℝ) • v := by simp [v]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht1, hv_norm] at hle_xt
    nlinarith
  · exact mem_interior.mpr ⟨{w | φ w < ε}, fun w hw ↦
      (mem_parallelBody_iff_norm_sub_nearestPointProj_le_of_isComplete hP_ne hP_comp hP_conv).mpr
        (le_of_lt hw),
      isOpen_lt hφ_cont continuous_const, hlt⟩

theorem mem_frontier_parallelBody_iff_of_isComplete {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) {ε : ℝ} (hε : 0 < ε) {x : E} :
    x ∈ frontier (parallelBody P ε) ↔ ‖x - Metric.nearestPointProj P x‖ = ε := by
  rw [frontier, (isClosed_parallelBody_of_isComplete hP_ne hP_comp hP_conv ε).closure_eq,
    Set.mem_sdiff,
    mem_parallelBody_iff_norm_sub_nearestPointProj_le_of_isComplete hP_ne hP_comp hP_conv,
    mem_interior_parallelBody_iff_of_isComplete hP_ne hP_comp hP_conv hε, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

section CompleteSpaceAPI

variable [CompleteSpace E]

/-- Variational inequality characterization of `Metric.nearestPointProj P x` for nonempty closed
convex $P$ in a Hilbert space. -/
theorem nearestPointProj_eq_iff {P : Set E} (hP_ne : P.Nonempty) (hP_closed : IsClosed P)
    (hP_conv : Convex ℝ P) {x z : E} :
    Metric.nearestPointProj P x = z ↔ z ∈ P ∧ ∀ p ∈ P, ⟪x - z, p - z⟫ ≤ 0 :=
  nearestPointProj_eq_iff_of_isComplete hP_ne hP_closed.isComplete hP_conv

/-- Hilbert-space nearest-point projection onto a nonempty closed convex set is $1$-Lipschitz. -/
theorem lipschitzWith_nearestPointProj {P : Set E} (hP_ne : P.Nonempty) (hP_closed : IsClosed P)
    (hP_conv : Convex ℝ P) :
    LipschitzWith 1 (Metric.nearestPointProj P) :=
  lipschitzWith_nearestPointProj_of_isComplete hP_ne hP_closed.isComplete hP_conv

/-- The half-squared distance `halfDistSq P` to a nonempty closed convex set $P$ in a Hilbert
space has Fréchet derivative `innerSL ℝ (x - Metric.nearestPointProj P x)`. -/
theorem hasFDerivAt_halfDistSq {P : Set E} (hP_ne : P.Nonempty) (hP_closed : IsClosed P)
    (hP_conv : Convex ℝ P) (x : E) :
    HasFDerivAt (halfDistSq P) (innerSL ℝ (x - Metric.nearestPointProj P x)) x :=
  hasFDerivAt_halfDistSq_of_isComplete hP_ne hP_closed.isComplete hP_conv x

/-- `halfDistSq P` is globally $C^1$ for any nonempty closed convex set $P$ in a Hilbert space. -/
theorem contDiff_one_halfDistSq {P : Set E} (hP_ne : P.Nonempty) (hP_closed : IsClosed P)
    (hP_conv : Convex ℝ P) :
    ContDiff ℝ 1 (halfDistSq P) :=
  contDiff_one_halfDistSq_of_isComplete hP_ne hP_closed.isComplete hP_conv

/-- Frontier characterization of the parallel body in a Hilbert space: for $\varepsilon > 0$,
`x ∈ frontier (parallelBody P ε) ↔ ‖x - Metric.nearestPointProj P x‖ = ε`. -/
theorem mem_frontier_parallelBody_iff {P : Set E} (hP_ne : P.Nonempty) (hP_closed : IsClosed P)
    (hP_conv : Convex ℝ P) {ε : ℝ} (hε : 0 < ε) {x : E} :
    x ∈ frontier (parallelBody P ε) ↔ ‖x - Metric.nearestPointProj P x‖ = ε :=
  mem_frontier_parallelBody_iff_of_isComplete hP_ne hP_closed.isComplete hP_conv hε

end CompleteSpaceAPI

/-! ### Radial boundary map and $C^1$ regularity -/

/-- Positive radial inner product: for $y \in P$ and $x = y + t w$,
$t \langle x - \pi_P(x), w\rangle \ge \|x - \pi_P(x)\|^2$. -/
theorem mul_inner_sub_nearestPointProj_ge_norm_sq {P : Set E} (hP_ne : P.Nonempty)
    (hP_comp : IsComplete P) (hP_conv : Convex ℝ P) {y : E} (hy : y ∈ P) (w : E) (t : ℝ) :
    ‖(y + t • w) - Metric.nearestPointProj P (y + t • w)‖ ^ 2 ≤
      t * ⟪(y + t • w) - Metric.nearestPointProj P (y + t • w), w⟫ := by
  set x := y + t • w
  set z := Metric.nearestPointProj P x
  have hyz : ⟪x - z, y - z⟫ ≤ 0 :=
    inner_sub_nearestPointProj_le_zero_of_isComplete hP_ne hP_comp hP_conv x hy
  have htw : t * ⟪x - z, w⟫ = ⟪x - z, (x - z) - (y - z)⟫ := by
    rw [← real_inner_smul_right]
    congr 1
    dsimp [x]; abel
  rw [htw, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

private lemma hasDerivAt_halfDistSq_ray {P : Set E} (hP_ne : P.Nonempty) (hP_comp : IsComplete P)
    (hP_conv : Convex ℝ P) (y w : E) (t : ℝ) :
    HasDerivAt (fun s ↦ halfDistSq P (y + s • w))
      ⟪(y + t • w) - Metric.nearestPointProj P (y + t • w), w⟫ t := by
  have hray : HasDerivAt (fun s : ℝ ↦ y + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add y
  exact (hasFDerivAt_halfDistSq_of_isComplete hP_ne hP_comp hP_conv
    (y + t • w)).comp_hasDerivAt t hray

private lemma monotoneOn_halfDistSq_ray {P : Set E} (hP_ne : P.Nonempty) (hP_comp : IsComplete P)
    (hP_conv : Convex ℝ P) {y : E} (hy : y ∈ P) (w : E) :
    MonotoneOn (fun s : ℝ ↦ halfDistSq P (y + s • w)) (Ici (0 : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
  · exact ((contDiff_one_halfDistSq_of_isComplete hP_ne hP_comp hP_conv).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  · intro s _
    exact (hasDerivAt_halfDistSq_ray hP_ne hP_comp hP_conv y w
      s).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici, mem_Ioi] at hs
    rw [(hasDerivAt_halfDistSq_ray hP_ne hP_comp hP_conv y w s).deriv]
    have hmul := mul_inner_sub_nearestPointProj_ge_norm_sq hP_ne hP_comp hP_conv hy w s
    have hnn : 0 ≤ s * ⟪(y + s • w) - Metric.nearestPointProj P (y + s • w), w⟫ :=
      (sq_nonneg _).trans hmul
    exact nonneg_of_mul_nonneg_right hnn hs

private lemma exists_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {t₀ d b : ℝ} (hder : HasDerivAt f d t₀)
    (hd : 0 < d) (hb : t₀ < b) :
    ∃ s ∈ Ioo t₀ b, f t₀ < f s := by
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2
  have hev : ∀ᶠ s in 𝓝[>] t₀, 0 < slope f t₀ s := htend.eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let s := min ((t₀ + b) / 2) (t₀ + r / 2)
  have hs_gt : t₀ < s := lt_min (by linarith) (by linarith)
  have hs_lt : s < b := (min_le_left _ _).trans_lt (by linarith)
  have hs_dist : dist s t₀ < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
    linarith [min_le_right ((t₀ + b) / 2) (t₀ + r / 2)]
  have hsl : 0 < (s - t₀)⁻¹ * (f s - f t₀) := by
    simpa [slope_def_field, div_eq_inv_mul] using hr hs_dist (mem_Ioi.mpr hs_gt)
  have hsub_pos : 0 < f s - f t₀ :=
    pos_of_mul_pos_right hsl (inv_nonneg.mpr (sub_pos.mpr hs_gt).le)
  exact ⟨s, ⟨hs_gt, hs_lt⟩, by linarith⟩

private lemma exists_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {t₀ d a : ℝ} (hder : HasDerivAt f d t₀)
    (hd : 0 < d) (ha : a < t₀) :
    ∃ s ∈ Ioo a t₀, f s < f t₀ := by
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hder).1
  have hev : ∀ᶠ s in 𝓝[<] t₀, 0 < slope f t₀ s := htend.eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let s := max ((a + t₀) / 2) (t₀ - r / 2)
  have hs_lt : s < t₀ := max_lt (by linarith) (by linarith)
  have hs_gt : a < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs_dist : dist s t₀ < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    linarith [le_max_right ((a + t₀) / 2) (t₀ - r / 2)]
  have hsl : 0 < (s - t₀)⁻¹ * (f s - f t₀) := by
    simpa [slope_def_field, div_eq_inv_mul] using hr hs_dist (mem_Iio.mpr hs_lt)
  have hinv_neg : (s - t₀)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hs_lt)
  have hsub_neg : f s - f t₀ < 0 := by nlinarith
  exact ⟨s, ⟨hs_gt, hs_lt⟩, by linarith⟩

/-- Existence and uniqueness of the positive ray intersection with `frontier (parallelBody P ε)`
along any nonzero direction $w \ne 0$ from $y \in P$ for compact convex $P$ and $\varepsilon > 0$.
-/
theorem existsUnique_ray_mem_frontier_parallelBody {P : Set E} (hP_cpt : IsCompact P)
    (hP_conv : Convex ℝ P) {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w : E} (hw : w ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ y + t • w ∈ frontier (parallelBody P ε) := by
  have hP_ne : P.Nonempty := ⟨y, hy⟩
  have hP_comp : IsComplete P := hP_cpt.isComplete
  set g : ℝ → ℝ := fun s ↦ halfDistSq P (y + s • w)
  have hg_cont : Continuous g :=
    (contDiff_one_halfDistSq_of_isComplete hP_ne hP_comp hP_conv).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : g 0 = 0 := by simp [g, Metric.nearestPointProj_of_mem hy]
  obtain ⟨R, hR⟩ := hP_cpt.isBounded.subset_closedBall y
  let R' : ℝ := max R 0
  let T : ℝ := (R' + ε + 1) / ‖w‖
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hT_pos : 0 < T := div_pos (by positivity) hw_pos
  have hgT : ε ^ 2 / 2 ≤ g T := by
    have hnorm_ge : ε + 1 ≤ ‖(y + T • w) - Metric.nearestPointProj P (y + T • w)‖ := by
      have hpP : Metric.nearestPointProj P (y + T • w) ∈ P :=
        nearestPointProj_mem_of_isComplete_convex hP_ne hP_comp hP_conv (y + T • w)
      have hpR : ‖Metric.nearestPointProj P (y + T • w) - y‖ ≤ R' := by
        have := hR hpP
        rw [Metric.mem_closedBall, dist_eq_norm] at this
        exact this.trans (le_max_left R 0)
      have htri : ‖T • w‖ ≤
          ‖(y + T • w) - Metric.nearestPointProj P (y + T • w)‖ +
            ‖Metric.nearestPointProj P (y + T • w) - y‖ := by
        have heq : T • w = ((y + T • w) - Metric.nearestPointProj P (y + T • w)) +
            (Metric.nearestPointProj P (y + T • w) - y) := by abel
        nth_rw 1 [heq]
        exact norm_add_le _ _
      have hTw : ‖T • w‖ = R' + ε + 1 := by
        rw [norm_smul, Real.norm_of_nonneg hT_pos.le]
        dsimp [T]; exact div_mul_cancel₀ _ hw_pos.ne'
      linarith
    dsimp [g, halfDistSq]
    nlinarith
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hT_pos.le hg_cont.continuousOn
    ⟨by rw [hg0]; positivity, hgT⟩
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ ?_
    rw [← h0, hg0] at ht₀_eq
    linarith [sq_pos_of_pos hε]
  have hmem_iff (t : ℝ) :
      y + t • w ∈ frontier (parallelBody P ε) ↔ g t = ε ^ 2 / 2 := by
    rw [mem_frontier_parallelBody_iff_of_isComplete hP_ne hP_comp hP_conv hε]
    dsimp [g, halfDistSq]
    refine ⟨fun h ↦ by rw [h]; ring, fun h ↦ ?_⟩
    exact (sq_eq_sq₀ (norm_nonneg _) hε.le).mp (by linarith)
  refine ⟨t₀, ⟨ht₀_pos, (hmem_iff t₀).mpr ht₀_eq⟩, fun t ⟨ht_pos, htf⟩ ↦ ?_⟩
  have hgt : g t = ε ^ 2 / 2 := (hmem_iff t).mp htf
  have hstrict :
      ∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ < s₂ → g s₁ = ε ^ 2 / 2 → g s₂ = ε ^ 2 / 2 → False := by
    intro s₁ s₂ hs₁ hlt hgs₁ hgs₂
    have hnorm₁ : ‖(y + s₁ • w) - Metric.nearestPointProj P (y + s₁ • w)‖ = ε :=
      (mem_frontier_parallelBody_iff_of_isComplete hP_ne hP_comp hP_conv hε).mp
        ((hmem_iff s₁).mpr hgs₁)
    have hder := hasDerivAt_halfDistSq_ray hP_ne hP_comp hP_conv y w s₁
    have hd_pos : 0 < ⟪(y + s₁ • w) - Metric.nearestPointProj P (y + s₁ • w), w⟫ := by
      have hmul := mul_inner_sub_nearestPointProj_ge_norm_sq hP_ne hP_comp hP_conv hy w s₁
      rw [hnorm₁] at hmul
      exact pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hε) hmul) hs₁.le
    obtain ⟨u, ⟨hu_gt, hu_lt⟩, hgu_gt⟩ := exists_gt_of_hasDerivAt_pos hder hd_pos hlt
    have hmono := monotoneOn_halfDistSq_ray hP_ne hP_comp hP_conv hy w
      (mem_Ici.mpr (hs₁.trans hu_gt).le) (mem_Ici.mpr (hs₁.trans hlt).le) hu_lt.le
    change g u ≤ g s₂ at hmono
    linarith
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt'
  · exfalso; exact hstrict ht_pos hlt hgt ht₀_eq
  · rfl
  · exfalso; exact hstrict ht₀_pos hgt' ht₀_eq hgt

/-- Characterization of `radialAmbient P y ε w` for $w \ne 0$. -/
theorem radialAmbient_eq_iff {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w : E} (hw : w ≠ 0) {t : ℝ} :
    radialAmbient P y ε w = t ↔ 0 < t ∧ y + t • w ∈ frontier (parallelBody P ε) := by
  obtain ⟨t₀, ht₀, huniq⟩ := existsUnique_ray_mem_frontier_parallelBody hP_cpt hP_conv hy hε hw
  have hset : {s : ℝ | 0 < s ∧ y + s • w ∈ frontier (parallelBody P ε)} = {t₀} :=
    Set.ext fun s ↦ ⟨fun hs ↦ huniq s hs, fun hs ↦ hs.symm ▸ ht₀⟩
  rw [radialAmbient, hset, csInf_singleton]
  exact ⟨fun h ↦ h ▸ ht₀, fun ht ↦ (huniq t ht).symm⟩

theorem radialAmbient_pos {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w : E} (hw : w ≠ 0) :
    0 < radialAmbient P y ε w :=
  ((radialAmbient_eq_iff hP_cpt hP_conv hy hε hw).mp rfl).1

theorem add_radialAmbient_smul_mem_frontier {P : Set E} (hP_cpt : IsCompact P)
    (hP_conv : Convex ℝ P) {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w : E} (hw : w ≠ 0) :
    y + radialAmbient P y ε w • w ∈ frontier (parallelBody P ε) :=
  ((radialAmbient_eq_iff hP_cpt hP_conv hy hε hw).mp rfl).2

/-- Characterization of `radialBoundary P y ε θ` on the unit sphere. -/
theorem radialBoundary_eq_iff {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) (θ : Metric.sphere (0 : E) 1) {t : ℝ} :
    radialBoundary P y ε θ = t ↔
      0 < t ∧ y + t • (θ : E) ∈ frontier (parallelBody P ε) :=
  radialAmbient_eq_iff hP_cpt hP_conv hy hε (ne_zero_of_mem_unit_sphere θ)

theorem radialBoundary_pos {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) (θ : Metric.sphere (0 : E) 1) :
    0 < radialBoundary P y ε θ :=
  radialAmbient_pos hP_cpt hP_conv hy hε (ne_zero_of_mem_unit_sphere θ)

theorem add_radialBoundary_smul_mem_frontier {P : Set E} (hP_cpt : IsCompact P)
    (hP_conv : Convex ℝ P) {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε)
    (θ : Metric.sphere (0 : E) 1) :
    y + radialBoundary P y ε θ • (θ : E) ∈ frontier (parallelBody P ε) :=
  add_radialAmbient_smul_mem_frontier hP_cpt hP_conv hy hε (ne_zero_of_mem_unit_sphere θ)

/-- Homogeneity of `radialAmbient`: `radialAmbient P y ε (c • w) = c⁻¹ * radialAmbient P y ε w`
for $c > 0$ and $w \ne 0$. -/
theorem radialAmbient_smul_pos {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w : E} (hw : w ≠ 0) {c : ℝ} (hc : 0 < c) :
    radialAmbient P y ε (c • w) = c⁻¹ * radialAmbient P y ε w := by
  have hcw : c • w ≠ 0 := smul_ne_zero hc.ne' hw
  rw [radialAmbient_eq_iff hP_cpt hP_conv hy hε hcw]
  refine ⟨mul_pos (inv_pos.mpr hc) (radialAmbient_pos hP_cpt hP_conv hy hε hw), ?_⟩
  rw [smul_smul, inv_mul_eq_div, div_mul_cancel₀ _ hc.ne']
  exact add_radialAmbient_smul_mem_frontier hP_cpt hP_conv hy hε hw

/-- Degree-$0$ homogeneity of `sqdHomog`: `sqdHomog P y ε (c • w) = sqdHomog P y ε w` for $c > 0$
and $w \ne 0$. -/
theorem sqdHomog_smul_pos {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w : E} (hw : w ≠ 0) {c : ℝ} (hc : 0 < c) :
    sqdHomog P y ε (c • w) = sqdHomog P y ε w := by
  dsimp [sqdHomog]
  rw [radialAmbient_smul_pos hP_cpt hP_conv hy hε hw hc, norm_smul, Real.norm_of_nonneg hc.le]
  congr 1
  field_simp

/-- Continuity of `radialAmbient P y ε` at every $w₀ \ne 0$. -/
theorem continuousAt_radialAmbient {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w₀ : E} (hw₀ : w₀ ≠ 0) :
    ContinuousAt (radialAmbient P y ε) w₀ := by
  have hP_ne : P.Nonempty := ⟨y, hy⟩
  have hP_comp : IsComplete P := hP_cpt.isComplete
  set t₀ := radialAmbient P y ε w₀
  have ht₀_pos : 0 < t₀ := radialAmbient_pos hP_cpt hP_conv hy hε hw₀
  set F : E × ℝ → ℝ := fun p ↦ halfDistSq P (y + p.2 • p.1) - ε ^ 2 / 2
  have hF_cont : Continuous F :=
    ((contDiff_one_halfDistSq_of_isComplete hP_ne hP_comp hP_conv).continuous.comp
      (continuous_const.add (continuous_snd.smul continuous_fst))).sub continuous_const
  have hFt₀ : F (w₀, t₀) = 0 := by
    have hf := (mem_frontier_parallelBody_iff_of_isComplete hP_ne hP_comp hP_conv hε).mp
      (add_radialAmbient_smul_mem_frontier hP_cpt hP_conv hy hε hw₀)
    dsimp [F, halfDistSq]; rw [hf]; ring
  have hd_pos : 0 < ⟪(y + t₀ • w₀) - Metric.nearestPointProj P (y + t₀ • w₀), w₀⟫ := by
    have hf := (mem_frontier_parallelBody_iff_of_isComplete hP_ne hP_comp hP_conv hε).mp
      (add_radialAmbient_smul_mem_frontier hP_cpt hP_conv hy hε hw₀)
    have hmul := mul_inner_sub_nearestPointProj_ge_norm_sq hP_ne hP_comp hP_conv hy w₀ t₀
    rw [hf] at hmul
    exact pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hε) hmul) ht₀_pos.le
  rw [Metric.continuousAt_iff]
  intro δ hδ
  let η := min (δ / 2) (t₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos ht₀_pos)
  have hη_le_t₀ : η ≤ t₀ / 2 := min_le_right _ _
  have hη_le_δ : η ≤ δ / 2 := min_le_left _ _
  have hder := (hasDerivAt_halfDistSq_ray hP_ne hP_comp hP_conv y w₀ t₀).sub_const (ε ^ 2 / 2)
  have hlt_low : F (w₀, t₀ - η) < 0 := by
    obtain ⟨s, ⟨hs_gt, hs_lt⟩, hFs_lt⟩ :=
      exists_lt_of_hasDerivAt_pos hder hd_pos (by linarith : t₀ - η < t₀)
    have hmono := monotoneOn_halfDistSq_ray hP_ne hP_comp hP_conv hy w₀
      (mem_Ici.mpr (by linarith : 0 ≤ t₀ - η)) (mem_Ici.mpr (by linarith : 0 ≤ s)) hs_gt.le
    change halfDistSq P (y + (t₀ - η) • w₀) ≤ halfDistSq P (y + s • w₀) at hmono
    dsimp [F] at hFt₀ hFs_lt ⊢
    linarith
  have hgt_high : 0 < F (w₀, t₀ + η) := by
    obtain ⟨s, ⟨hs_gt, hs_lt⟩, hFs_gt⟩ :=
      exists_gt_of_hasDerivAt_pos hder hd_pos (by linarith : t₀ < t₀ + η)
    have hmono := monotoneOn_halfDistSq_ray hP_ne hP_comp hP_conv hy w₀
      (mem_Ici.mpr (by linarith : 0 ≤ s)) (mem_Ici.mpr (by linarith : 0 ≤ t₀ + η)) hs_lt.le
    change halfDistSq P (y + s • w₀) ≤ halfDistSq P (y + (t₀ + η) • w₀) at hmono
    dsimp [F] at hFt₀ hFs_gt ⊢
    linarith
  have hopen : IsOpen {w : E | w ≠ 0 ∧ F (w, t₀ - η) < 0 ∧ 0 < F (w, t₀ + η)} :=
    isOpen_ne.inter ((isOpen_lt (hF_cont.comp (continuous_id.prodMk continuous_const))
      continuous_const).inter
      (isOpen_lt continuous_const (hF_cont.comp (continuous_id.prodMk continuous_const))))
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.isOpen_iff.mp hopen w₀ ⟨hw₀, hlt_low, hgt_high⟩
  refine ⟨ρ, hρ_pos, fun w hw_dist ↦ ?_⟩
  obtain ⟨hw_ne, hw_low, hw_high⟩ := hρ hw_dist
  set tw := radialAmbient P y ε w
  have htw_pos : 0 < tw := radialAmbient_pos hP_cpt hP_conv hy hε hw_ne
  have hFtw : F (w, tw) = 0 := by
    have hf := (mem_frontier_parallelBody_iff_of_isComplete hP_ne hP_comp hP_conv hε).mp
      (add_radialAmbient_smul_mem_frontier hP_cpt hP_conv hy hε hw_ne)
    dsimp [F, halfDistSq]; rw [hf]; ring
  have hmono_w := monotoneOn_halfDistSq_ray hP_ne hP_comp hP_conv hy w
  have hgt_low : t₀ - η < tw := by
    by_contra hle
    push Not at hle
    have hm := hmono_w (mem_Ici.mpr htw_pos.le) (mem_Ici.mpr (by linarith : 0 ≤ t₀ - η)) hle
    change halfDistSq P (y + tw • w) ≤ halfDistSq P (y + (t₀ - η) • w) at hm
    dsimp [F] at hw_low hFtw
    linarith
  have hlt_high : tw < t₀ + η := by
    by_contra hge
    push Not at hge
    have hm := hmono_w (mem_Ici.mpr (by linarith : 0 ≤ t₀ + η)) (mem_Ici.mpr htw_pos.le) hge
    change halfDistSq P (y + (t₀ + η) • w) ≤ halfDistSq P (y + tw • w) at hm
    dsimp [F] at hw_high hFtw
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Explicit Fréchet derivative of `radialAmbient P y ε` at any $w₀ \ne 0$ from implicit
differentiation of $\mathrm{halfDistSq}\, P\, (y + t w) = \varepsilon^2 / 2$. -/
theorem hasFDerivAt_radialAmbient {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w₀ : E} (hw₀ : w₀ ≠ 0) :
    let t₀ := radialAmbient P y ε w₀
    let x₀ := y + t₀ • w₀
    let n₀ := x₀ - Metric.nearestPointProj P x₀
    HasFDerivAt (radialAmbient P y ε) (-(t₀ / ⟪n₀, w₀⟫) • innerSL ℝ n₀) w₀ := by
  have hP_ne : P.Nonempty := ⟨y, hy⟩
  have hP_comp : IsComplete P := hP_cpt.isComplete
  intro t₀ x₀ n₀
  have ht₀_pos : 0 < t₀ := radialAmbient_pos hP_cpt hP_conv hy hε hw₀
  have hn₀_norm : ‖n₀‖ = ε := (mem_frontier_parallelBody_iff_of_isComplete hP_ne hP_comp hP_conv
    hε).mp (add_radialAmbient_smul_mem_frontier hP_cpt hP_conv hy hε hw₀)
  set a := ⟪n₀, w₀⟫
  have ha_pos : 0 < a := by
    have hmul := mul_inner_sub_nearestPointProj_ge_norm_sq hP_ne hP_comp hP_conv hy w₀ t₀
    change ‖n₀‖ ^ 2 ≤ t₀ * a at hmul
    rw [hn₀_norm] at hmul
    exact pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hε) hmul) ht₀_pos.le
  set M : ℝ := t₀ + ‖w₀‖ + 2
  have hM_pos : 0 < M := by positivity
  set δt : ℝ := a / (4 * M ^ 2)
  have hδt_pos : 0 < δt := by positivity
  set C₁ : ℝ := (a / 4 + t₀ * ε) / (a / 2)
  have hC₁_pos : 0 < C₁ := by positivity
  set C₂ : ℝ := t₀ + C₁ * (‖w₀‖ + 1)
  set K : ℝ := ((1 / 2 : ℝ) * C₂ ^ 2 + C₁ * ε) / a + 1
  have hK_pos : 0 < K := by positivity
  have hcont_zero : ContinuousAt (fun h : E ↦ radialAmbient P y ε (w₀ + h)) 0 := by
    have hadd : ContinuousAt (fun h : E ↦ w₀ + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hrad : ContinuousAt (radialAmbient P y ε) (w₀ + 0) := by
      simpa using continuousAt_radialAmbient hP_cpt hP_conv hy hε hw₀
    exact ContinuousAt.comp (g := radialAmbient P y ε) (f := fun h : E ↦ w₀ + h) hrad hadd
  have hev_dt : ∀ᶠ h : E in 𝓝 0, |radialAmbient P y ε (w₀ + h) - t₀| < δt := by
    have h0 : radialAmbient P y ε (w₀ + 0) = t₀ := by simp [t₀]
    have := hcont_zero.eventually (h0 ▸ Metric.ball_mem_nhds t₀ hδt_pos)
    simpa [Metric.mem_ball, Real.dist_eq] using this
  have hev_ne : ∀ᶠ h : E in 𝓝 0, w₀ + h ≠ 0 := by
    have hopen : IsOpen {h : E | w₀ + h ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add continuous_id)
    exact hopen.mem_nhds (by simp [hw₀])
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let r_h : ℝ := min 1 (min (a / (4 * M ^ 2)) (min (a / (4 * ε)) (c / K)))
  have hr_h_pos : 0 < r_h :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (div_pos hc hK_pos)))
  filter_upwards [hev_dt, hev_ne, Metric.ball_mem_nhds (0 : E) hr_h_pos] with h hdt hne hball
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hh_le_one : ‖h‖ ≤ 1 := hball.le.trans (min_le_left _ _)
  have hh_le_M : ‖h‖ ≤ a / (4 * M ^ 2) :=
    hball.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_le_eps : ‖h‖ ≤ a / (4 * ε) :=
    hball.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_le_c : ‖h‖ ≤ c / K :=
    hball.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set Δt := radialAmbient P y ε (w₀ + h) - t₀
  set k : E := t₀ • h + Δt • w₀ + Δt • h
  have hx_eq : x₀ + k = y + radialAmbient P y ε (w₀ + h) • (w₀ + h) := by
    simp only [x₀, k, Δt, sub_smul, smul_add]; abel
  have hval_x₀ : halfDistSq P x₀ = ε ^ 2 / 2 := by
    dsimp [halfDistSq]; change (1 / 2 : ℝ) * ‖n₀‖ ^ 2 = ε ^ 2 / 2; rw [hn₀_norm]; ring
  have hval_xk : halfDistSq P (x₀ + k) = ε ^ 2 / 2 := by
    rw [hx_eq]
    have hf := (mem_frontier_parallelBody_iff_of_isComplete hP_ne hP_comp hP_conv hε).mp
      (add_radialAmbient_smul_mem_frontier hP_cpt hP_conv hy hε hne)
    dsimp [halfDistSq]; rw [hf]; ring
  have hquad : |⟪n₀, k⟫| ≤ (1 / 2 : ℝ) * ‖k‖ ^ 2 := by
    have := abs_halfDistSq_sub_inner_le_of_isComplete hP_ne hP_comp hP_conv x₀ k
    rwa [hval_xk, hval_x₀, sub_self, zero_sub, abs_neg] at this
  have hk_inner : ⟪n₀, k⟫ = t₀ * ⟪n₀, h⟫ + Δt * a + Δt * ⟪n₀, h⟫ := by
    simp only [k, a, inner_add_right, real_inner_smul_right]
  have hnh_abs : |⟪n₀, h⟫| ≤ ε * ‖h‖ := by
    simpa [hn₀_norm] using abs_real_inner_le_norm n₀ h
  have hk_norm : ‖k‖ ≤ t₀ * ‖h‖ + |Δt| * (‖w₀‖ + ‖h‖) := by
    have h1 : ‖k‖ ≤ ‖t₀ • h + Δt • w₀‖ + ‖Δt • h‖ := norm_add_le _ _
    have h2 : ‖t₀ • h + Δt • w₀‖ ≤ ‖t₀ • h‖ + ‖Δt • w₀‖ := norm_add_le _ _
    have h3 : ‖t₀ • h‖ + ‖Δt • w₀‖ + ‖Δt • h‖ = t₀ * ‖h‖ + |Δt| * (‖w₀‖ + ‖h‖) := by
      rw [norm_smul, Real.norm_of_nonneg ht₀_pos.le, norm_smul, Real.norm_eq_abs,
        norm_smul, Real.norm_eq_abs]
      ring
    linarith
  have hk_M : ‖k‖ ≤ M * (‖h‖ + |Δt|) := by
    have h1 : ‖w₀‖ + ‖h‖ ≤ M := by simp only [M]; linarith [ht₀_pos]
    have h2 : t₀ ≤ M := by simp only [M]; linarith [norm_nonneg w₀]
    have h3 : |Δt| * (‖w₀‖ + ‖h‖) ≤ |Δt| * M :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg Δt)
    have h4 : t₀ * ‖h‖ ≤ M * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
    linarith
  have hM2_bound : (1 / 2 : ℝ) * M ^ 2 * (‖h‖ + |Δt|) ≤ a / 4 := by
    have hsum : ‖h‖ + |Δt| ≤ 2 * (a / (4 * M ^ 2)) := by
      have : δt = a / (4 * M ^ 2) := rfl
      linarith
    have hle := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 / 2 : ℝ) * M ^ 2)
    have hsimp : (1 / 2 : ℝ) * M ^ 2 * (2 * (a / (4 * M ^ 2))) = a / 4 := by
      field_simp [hM_pos.ne']
    linarith
  have hquad_M : (1 / 2 : ℝ) * ‖k‖ ^ 2 ≤ (a / 4) * (‖h‖ + |Δt|) := by
    have hsq : ‖k‖ ^ 2 ≤ (M * (‖h‖ + |Δt|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hk_M 2
    calc (1 / 2 : ℝ) * ‖k‖ ^ 2
        ≤ (1 / 2 : ℝ) * (M * (‖h‖ + |Δt|)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((1 / 2 : ℝ) * M ^ 2 * (‖h‖ + |Δt|)) * (‖h‖ + |Δt|) := by ring
      _ ≤ (a / 4) * (‖h‖ + |Δt|) :=
          mul_le_mul_of_nonneg_right hM2_bound (by positivity)
  have hdt_nh : |Δt * ⟪n₀, h⟫| ≤ (a / 4) * |Δt| := by
    rw [abs_mul]
    have h1 : ε * ‖h‖ ≤ a / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hh_le_eps hε.le
      have heq : ε * (a / (4 * ε)) = a / 4 := by field_simp [hε.ne']
      linarith
    calc |Δt| * |⟪n₀, h⟫| ≤ |Δt| * (ε * ‖h‖) := mul_le_mul_of_nonneg_left hnh_abs (abs_nonneg _)
      _ ≤ |Δt| * (a / 4) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (a / 4) * |Δt| := mul_comm _ _
  have hdt_lin : |Δt| ≤ C₁ * ‖h‖ := by
    have htri : |Δt| * a ≤ |⟪n₀, k⟫| + t₀ * |⟪n₀, h⟫| + |Δt * ⟪n₀, h⟫| := by
      have heq : Δt * a = ⟪n₀, k⟫ - t₀ * ⟪n₀, h⟫ - Δt * ⟪n₀, h⟫ := by linarith [hk_inner]
      have h1 : |Δt * a| ≤ |⟪n₀, k⟫ - t₀ * ⟪n₀, h⟫| + |Δt * ⟪n₀, h⟫| := by
        rw [heq]; exact abs_sub _ _
      have h2 : |⟪n₀, k⟫ - t₀ * ⟪n₀, h⟫| ≤ |⟪n₀, k⟫| + |t₀ * ⟪n₀, h⟫| := abs_sub _ _
      rw [abs_mul, abs_of_pos ha_pos] at h1
      rw [abs_mul, abs_of_pos ht₀_pos] at h2
      linarith
    have hnh_t₀ : t₀ * |⟪n₀, h⟫| ≤ t₀ * ε * ‖h‖ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hnh_abs ht₀_pos.le
    have half_bound : (a / 2) * |Δt| ≤ (a / 4 + t₀ * ε) * ‖h‖ := by linarith
    change |Δt| ≤ ((a / 4 + t₀ * ε) / (a / 2)) * ‖h‖
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos ha_pos)]
    linarith
  have hk_C₂ : ‖k‖ ≤ C₂ * ‖h‖ := by
    have h1 : ‖w₀‖ + ‖h‖ ≤ ‖w₀‖ + 1 := by linarith
    have h2 : |Δt| * (‖w₀‖ + ‖h‖) ≤ C₁ * ‖h‖ * (‖w₀‖ + 1) :=
      mul_le_mul hdt_lin h1 (by positivity) (mul_nonneg hC₁_pos.le (norm_nonneg _))
    change ‖k‖ ≤ (t₀ + C₁ * (‖w₀‖ + 1)) * ‖h‖
    linarith
  have hrem : |t₀ * ⟪n₀, h⟫ + Δt * a| ≤ ((1 / 2 : ℝ) * C₂ ^ 2 + C₁ * ε) * ‖h‖ ^ 2 := by
    have heq : t₀ * ⟪n₀, h⟫ + Δt * a = ⟪n₀, k⟫ - Δt * ⟪n₀, h⟫ := by linarith [hk_inner]
    have habs : |t₀ * ⟪n₀, h⟫ + Δt * a| ≤ |⟪n₀, k⟫| + |Δt| * |⟪n₀, h⟫| := by
      rw [heq]; exact (abs_sub _ _).trans (by rw [abs_mul])
    have hk_sq : ‖k‖ ^ 2 ≤ C₂ ^ 2 * ‖h‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hk_C₂ 2
    have hprod_dt : |Δt| * |⟪n₀, h⟫| ≤ C₁ * ε * ‖h‖ ^ 2 := by
      calc |Δt| * |⟪n₀, h⟫| ≤ (C₁ * ‖h‖) * (ε * ‖h‖) :=
            mul_le_mul hdt_lin hnh_abs (abs_nonneg _) (mul_nonneg hC₁_pos.le (norm_nonneg _))
        _ = C₁ * ε * ‖h‖ ^ 2 := by ring
    linarith
  rw [Real.norm_eq_abs]
  simp only [smul_apply, neg_smul, neg_apply, innerSL_apply_apply, smul_eq_mul]
  have hdiv_eq :
      radialAmbient P y ε (w₀ + h) - radialAmbient P y ε w₀ - -(t₀ / a * ⟪n₀, h⟫) =
        (t₀ * ⟪n₀, h⟫ + Δt * a) / a := by
    change Δt - -(t₀ / a * ⟪n₀, h⟫) = (t₀ * ⟪n₀, h⟫ + Δt * a) / a
    field_simp [ha_pos.ne']
    ring
  rw [hdiv_eq, abs_div, abs_of_pos ha_pos]
  have hle_K : |t₀ * ⟪n₀, h⟫ + Δt * a| / a ≤ K * ‖h‖ ^ 2 := by
    have h1 : |t₀ * ⟪n₀, h⟫ + Δt * a| / a ≤
        (((1 / 2 : ℝ) * C₂ ^ 2 + C₁ * ε) / a) * ‖h‖ ^ 2 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hrem ha_pos.le
    have hK_ge : ((1 / 2 : ℝ) * C₂ ^ 2 + C₁ * ε) / a ≤ K := by simp only [K]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hK_ge (sq_nonneg ‖h‖))
  have hKh_le_c : K * ‖h‖ ≤ c := by
    have := mul_le_mul_of_nonneg_left hh_le_c hK_pos.le
    rwa [mul_div_cancel₀ _ hK_pos.ne'] at this
  calc |t₀ * ⟪n₀, h⟫ + Δt * a| / a ≤ K * ‖h‖ ^ 2 := hle_K
    _ = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hKh_le_c (norm_nonneg h)

/-- `radialAmbient P y ε` is $C^1$ at every nonzero point $w₀ \ne 0$. -/
theorem contDiffAt_one_radialAmbient {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w₀ : E} (hw₀ : w₀ ≠ 0) :
    ContDiffAt ℝ 1 (radialAmbient P y ε) w₀ := by
  have hP_ne : P.Nonempty := ⟨y, hy⟩
  have hP_comp : IsComplete P := hP_cpt.isComplete
  rw [contDiffAt_one_iff]
  let nwFn : E → E := fun w ↦
    (y + radialAmbient P y ε w • w) - Metric.nearestPointProj P (y + radialAmbient P y ε w • w)
  let D : E → E →L[ℝ] ℝ := fun w ↦ -(radialAmbient P y ε w / ⟪nwFn w, w⟫) • innerSL ℝ (nwFn w)
  refine ⟨D, {0}ᶜ, isOpen_compl_singleton.mem_nhds hw₀, ?_, fun w hw ↦
    hasFDerivAt_radialAmbient hP_cpt hP_conv hy hε hw⟩
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  have ht_cont : ContinuousAt (radialAmbient P y ε) w :=
    continuousAt_radialAmbient hP_cpt hP_conv hy hε hw
  have hray : ContinuousAt (fun u ↦ y + radialAmbient P y ε u • u) w :=
    continuousAt_const.add (ht_cont.smul continuousAt_id)
  have hnw_cont : ContinuousAt nwFn w :=
    hray.sub ((lipschitzWith_nearestPointProj_of_isComplete hP_ne hP_comp
      hP_conv).continuous.continuousAt.comp hray)
  have hinner_ne : ⟪nwFn w, w⟫ ≠ 0 := by
    have hnorm : ‖nwFn w‖ = ε :=
      (mem_frontier_parallelBody_iff_of_isComplete hP_ne hP_comp hP_conv hε).mp
        (add_radialAmbient_smul_mem_frontier hP_cpt hP_conv hy hε hw)
    have hmul := mul_inner_sub_nearestPointProj_ge_norm_sq hP_ne hP_comp hP_conv hy w
      (radialAmbient P y ε w)
    change ‖nwFn w‖ ^ 2 ≤ radialAmbient P y ε w * ⟪nwFn w, w⟫ at hmul
    rw [hnorm] at hmul
    exact (pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hε) hmul)
      (radialAmbient_pos hP_cpt hP_conv hy hε hw).le).ne'
  exact ((ht_cont.div (hnw_cont.inner continuousAt_id) hinner_ne).neg).smul
    ((innerSL ℝ).continuous.continuousAt.comp hnw_cont)

/-- `sqdHomog P y ε` is $C^1$ at every nonzero point $w₀ \ne 0$. -/
theorem contDiffAt_one_sqdHomog {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w₀ : E} (hw₀ : w₀ ≠ 0) :
    ContDiffAt ℝ 1 (sqdHomog P y ε) w₀ := by
  have heq : sqdHomog P y ε = fun w ↦ (radialAmbient P y ε w) ^ 2 * ⟪w, w⟫ := by
    ext w; dsimp [sqdHomog]; rw [real_inner_self_eq_norm_sq]; ring
  rw [heq]
  exact ((contDiffAt_one_radialAmbient hP_cpt hP_conv hy hε hw₀).pow 2).mul
    (contDiffAt_id.inner ℝ contDiffAt_id)

/-- Explicit ambient Fréchet derivative of `sqdHomog P y ε` at a unit sphere point $\theta$. -/
theorem hasFDerivAt_sqdHomog_coe_sphere {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) (θ : Metric.sphere (0 : E) 1) :
    let r₀ := radialBoundary P y ε θ
    let n₀ := (y + r₀ • (θ : E)) - Metric.nearestPointProj P (y + r₀ • (θ : E))
    HasFDerivAt (sqdHomog P y ε)
      ((2 * r₀ ^ 2) • innerSL ℝ (θ : E) -
        (2 * r₀ ^ 2 / ⟪n₀, (θ : E)⟫) • innerSL ℝ n₀) (θ : E) := by
  intro r₀ n₀
  have hθ : (θ : E) ≠ 0 := ne_zero_of_mem_unit_sphere θ
  have hnormθ : ‖(θ : E)‖ = 1 := norm_eq_of_mem_sphere θ
  have hr : HasFDerivAt (radialAmbient P y ε) (-(r₀ / ⟪n₀, (θ : E)⟫) • innerSL ℝ n₀) (θ : E) :=
    hasFDerivAt_radialAmbient hP_cpt hP_conv hy hε hθ
  have hr2 : HasFDerivAt (fun w ↦ (radialAmbient P y ε w) ^ 2)
      ((2 * r₀) • (-(r₀ / ⟪n₀, (θ : E)⟫) • innerSL ℝ n₀)) (θ : E) := by
    simpa [radialAmbient_coe_sphere, pow_one] using hr.pow 2
  have hn2 : HasFDerivAt (fun w : E ↦ ⟪w, w⟫) ((2 : ℝ) • innerSL ℝ (θ : E)) (θ : E) := by
    refine ((hasFDerivAt_id (θ : E)).inner ℝ (hasFDerivAt_id (θ : E))).congr_fderiv ?_
    ext v
    simp [real_inner_comm (θ : E) v]
    ring
  have hprod := hr2.mul hn2
  have heq : sqdHomog P y ε = fun w ↦ (radialAmbient P y ε w) ^ 2 * ⟪w, w⟫ := by
    ext w; dsimp [sqdHomog]; rw [real_inner_self_eq_norm_sq]; ring
  rw [heq]
  refine hprod.congr_fderiv ?_
  ext v
  simp only [radialAmbient_coe_sphere, real_inner_self_eq_norm_sq, hnormθ, one_pow, one_smul,
    add_apply, smul_apply, sub_apply, innerSL_apply_apply]
  ring

/-- `radialBoundary P y ε` is $C^1$ on the unit sphere $S^m$. -/
theorem contMDiff_one_radialBoundary {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ContMDiff (𝓡 m) 𝓘(ℝ) 1 (radialBoundary P y ε) := by
  intro θ
  exact (contDiffAt_one_radialAmbient hP_cpt hP_conv hy hε
    (ne_zero_of_mem_unit_sphere θ)).contMDiffAt.comp θ (contMDiff_coe_sphere θ)

/-- `sqdRadial P y ε` is $C^1$ on the unit sphere $S^m$. -/
theorem contMDiff_one_sqdRadial {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) :
    ContMDiff (𝓡 m) 𝓘(ℝ) 1 (sqdRadial P y ε) := by
  intro θ
  have heq : sqdRadial P y ε = sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) :=
    funext fun u ↦ (sqdHomog_coe_sphere P y ε u).symm
  rw [heq]
  exact (contDiffAt_one_sqdHomog hP_cpt hP_conv hy hε
    (ne_zero_of_mem_unit_sphere θ)).contMDiffAt.comp θ (contMDiff_coe_sphere θ)


end ParallelBodyProjection

end Papers.arxiv_2406_01773
