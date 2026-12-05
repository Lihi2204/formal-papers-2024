module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16441.IntersectionAngle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4.2 Reachable Intervals and Residual-Line Exponent Kernel $H(t, \theta)$

This module formalizes the geometric coordinate formulas and residual-line integral $H(t, \theta)$
for Section 4.2 (`sections/04_typical_intersection_distribution.tex`) of `arXiv:2411.16441v3`:

1. **Normal-Form Coordinates and Exact Spatial Void Length**:
   - `yAxisIntersectionCoord`, `yAxisIntersection_mem`, `segBranchRadius`, and
     `exactSpatialVoidLength` (with monotonicity, support cutoff, $\pi$-periodicity, and joint
     measurability).
2. **Direction-Angle Parameterization (`eq:initial-line-coordinates`–`eq:p-support`)**:
   - `v3LineCarrier`, `v3LineParam`, `v3InitCoord0`, `v3InitCoordTheta`, `v3ResCoord0`,
     `v3ResCoordTheta`, `v3Budget0`, `v3BudgetTheta`, `v3UnionLength`, and `v3SupportRadius`.
   - Exact geometric agreement `v3UnionLength_eq_exactSpatialVoidLength` and offset support cutoff
     `v3UnionLength_eq_zero_of_support`.
3. **Residual-Line Exponent Integral $H(t, \theta)$ (`eq:H-function`)**:
   - `intersectionH`, affine change-of-variable quadrature `intersectionH_eq_affine_integral`,
     Crofton parameter-space bridge `intersectionH_eq_setIntegral_exactSpatialVoidLength`,
     monotonicity, measurability, and Proposition 4.3 domination
     `intersectionH_le_exclusionMeasure`.
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Normal-Form Intersection Coordinates and Exact Spatial Void Length -/

/-- Coordinate $r / \cos(\alpha - \theta)$ along $L_\theta$ (unit direction
$(\cos\theta, \sin\theta)$) where `Geometry.planarLineCarrier α r` intersects $L_\theta$. -/
noncomputable def yAxisIntersectionCoord (θ α r : ℝ) : ℝ :=
  r / cos (α - θ)

theorem yAxisIntersectionCoord_def (θ α r : ℝ) :
    yAxisIntersectionCoord θ α r = r / cos (α - θ) := by
  unfold yAxisIntersectionCoord; rfl

@[fun_prop]
theorem measurable_yAxisIntersectionCoord (θ : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ yAxisIntersectionCoord θ q.1 q.2 := by
  unfold yAxisIntersectionCoord
  fun_prop

/-- When $\cos(\alpha - \theta) \neq 0$, `yAxisEmbed θ (yAxisIntersectionCoord θ α r)` lies on
both `Geometry.planarLineCarrier α r` and `yAxisLine θ`. -/
theorem yAxisIntersection_mem {θ α r : ℝ} (h : cos (α - θ) ≠ 0) :
    yAxisEmbed θ (yAxisIntersectionCoord θ α r) ∈
      Geometry.planarLineCarrier α r ∩ yAxisLine θ := by
  refine ⟨?_, yAxisEmbed_mem_yAxisLine θ _⟩
  rw [Geometry.mem_planarLineCarrier_iff, yAxisEmbed_apply_zero, yAxisEmbed_apply_one,
    yAxisIntersectionCoord_def]
  have hcos : cos (α - θ) = cos θ * cos α + sin θ * sin α := by
    rw [cos_sub]
    ring
  calc
    (r / cos (α - θ) * cos θ) * cos α + (r / cos (α - θ) * sin θ) * sin α =
        (r / cos (α - θ)) * (cos θ * cos α + sin θ * sin α) := by ring
    _ = (r / cos (α - θ)) * cos (α - θ) := by rw [hcos]
    _ = r := div_mul_cancel₀ r h

/-- Guarded 1D branch half-length `max 0 (t - |r / cos α|)` on a line of normal angle `α` and
offset `r` (returning `0` on the singular parallel case `cos α = 0`). -/
noncomputable def segBranchRadius (t α r : ℝ) : ℝ :=
  if cos α = 0 then 0 else max 0 (t - |r / cos α|)

theorem segBranchRadius_def (t α r : ℝ) :
    segBranchRadius t α r = if cos α = 0 then 0 else max 0 (t - |r / cos α|) := by
  unfold segBranchRadius; rfl

theorem segBranchRadius_nonneg (t α r : ℝ) : 0 ≤ segBranchRadius t α r := by
  rw [segBranchRadius_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

theorem segBranchRadius_mono_t {t₁ t₂ α r : ℝ} (ht : t₁ ≤ t₂) :
    segBranchRadius t₁ α r ≤ segBranchRadius t₂ α r := by
  rw [segBranchRadius_def, segBranchRadius_def]
  split_ifs
  · exact le_rfl
  · exact max_le_max_left 0 (by linarith)

theorem segBranchRadius_eq_zero_of_abs_gt {t α r : ℝ} (ht : t < |r|) :
    segBranchRadius t α r = 0 := by
  rw [segBranchRadius_def]
  split_ifs with hc
  · rfl
  · have hcos_pos : 0 < |cos α| := abs_pos.mpr hc
    have hcos_le : |cos α| ≤ 1 := abs_cos_le_one α
    have hgt : t < |r / cos α| := by
      rw [abs_div, lt_div_iff₀ hcos_pos]
      rcases le_or_gt 0 t with ht0 | ht0
      · nlinarith
      · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos ht0 hcos_pos) (abs_nonneg r)
    exact max_eq_left (sub_nonpos.mpr hgt.le)

/-- Exact 1D chord length of the two-axis spatial 1-turn reachable set on line `(α, r)` when
$L_\theta$ meets $L_0$ at angle `θ`:
$\min(2R_1 + 2R_2,\; R_1 + R_2 + \mathrm{dist}(I_{0}, I_{\theta}))$
(and `0` on the null singular set $\cos\alpha = 0$ or $\cos(\alpha - \theta) = 0$). -/
noncomputable def exactSpatialVoidLength (t θ α r : ℝ) : ℝ :=
  let R₁ := segBranchRadius t α r
  let R₂ := segBranchRadius t (α - θ) r
  if cos α = 0 ∨ cos (α - θ) = 0 then 0 else
    min (2 * R₁ + 2 * R₂)
      (R₁ + R₂ + dist (xAxisEmbed (r / cos α)) (yAxisEmbed θ (r / cos (α - θ))))

theorem exactSpatialVoidLength_def (t θ α r : ℝ) :
    exactSpatialVoidLength t θ α r =
      (let R₁ := segBranchRadius t α r
       let R₂ := segBranchRadius t (α - θ) r
       if cos α = 0 ∨ cos (α - θ) = 0 then 0 else
         min (2 * R₁ + 2 * R₂)
           (R₁ + R₂ + dist (xAxisEmbed (r / cos α)) (yAxisEmbed θ (r / cos (α - θ))))) := by
  unfold exactSpatialVoidLength; rfl

theorem exactSpatialVoidLength_nonneg (t θ α r : ℝ) : 0 ≤ exactSpatialVoidLength t θ α r := by
  rw [exactSpatialVoidLength_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · refine le_min ?_ ?_
    · linarith [segBranchRadius_nonneg t α r, segBranchRadius_nonneg t (α - θ) r]
    · linarith [segBranchRadius_nonneg t α r, segBranchRadius_nonneg t (α - θ) r,
        dist_nonneg (x := xAxisEmbed (r / cos α)) (y := yAxisEmbed θ (r / cos (α - θ)))]

theorem exactSpatialVoidLength_mono_t {t₁ t₂ θ α r : ℝ} (ht : t₁ ≤ t₂) :
    exactSpatialVoidLength t₁ θ α r ≤ exactSpatialVoidLength t₂ θ α r := by
  rw [exactSpatialVoidLength_def, exactSpatialVoidLength_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · have h1 := segBranchRadius_mono_t (α := α) (r := r) ht
    have h2 := segBranchRadius_mono_t (α := α - θ) (r := r) ht
    exact min_le_min (by linarith) (by linarith)

theorem exactSpatialVoidLength_eq_zero_of_abs_gt {t θ α r : ℝ} (ht : t < |r|) :
    exactSpatialVoidLength t θ α r = 0 := by
  rw [exactSpatialVoidLength_def]
  dsimp only
  rw [segBranchRadius_eq_zero_of_abs_gt ht, segBranchRadius_eq_zero_of_abs_gt ht]
  split_ifs
  · rfl
  · simp [dist_nonneg]

theorem exactSpatialVoidLength_add_pi_neg (t θ α r : ℝ) :
    exactSpatialVoidLength t θ (α + π) (-r) = exactSpatialVoidLength t θ α r := by
  have hcos1 : cos (α + π) = -cos α := cos_add_pi α
  have hcos2 : cos (α + π - θ) = -cos (α - θ) := by
    rw [show α + π - θ = (α - θ) + π by ring, cos_add_pi]
  have hR1 : segBranchRadius t (α + π) (-r) = segBranchRadius t α r := by
    rw [segBranchRadius_def, segBranchRadius_def]
    simp only [hcos1, neg_eq_zero, neg_div_neg_eq]
  have hR2 : segBranchRadius t (α + π - θ) (-r) = segBranchRadius t (α - θ) r := by
    rw [segBranchRadius_def, segBranchRadius_def]
    simp only [hcos2, neg_eq_zero, neg_div_neg_eq]
  rw [exactSpatialVoidLength_def, exactSpatialVoidLength_def]
  dsimp only
  simp only [hR1, hR2, hcos1, hcos2, neg_eq_zero, neg_div_neg_eq]

@[fun_prop]
theorem measurable_exactSpatialVoidLength_joint (t : ℝ) :
    Measurable fun p : ℝ × (ℝ × ℝ) ↦ exactSpatialVoidLength t p.1 p.2.1 p.2.2 := by
  unfold exactSpatialVoidLength segBranchRadius
  have hcos1 : Measurable fun p : ℝ × (ℝ × ℝ) ↦ cos p.2.1 := by fun_prop
  have hcos2 : Measurable fun p : ℝ × (ℝ × ℝ) ↦ cos (p.2.1 - p.1) := by fun_prop
  have hm1 : Measurable fun p : ℝ × (ℝ × ℝ) ↦
      if cos p.2.1 = 0 then (0 : ℝ) else max 0 (t - |p.2.2 / cos p.2.1|) :=
    Measurable.ite (hcos1 (measurableSet_singleton 0)) measurable_const (by fun_prop)
  have hm2 : Measurable fun p : ℝ × (ℝ × ℝ) ↦
      if cos (p.2.1 - p.1) = 0 then (0 : ℝ) else max 0 (t - |p.2.2 / cos (p.2.1 - p.1)|) :=
    Measurable.ite (hcos2 (measurableSet_singleton 0)) measurable_const (by fun_prop)
  have hcond : MeasurableSet {p : ℝ × (ℝ × ℝ) | cos p.2.1 = 0 ∨ cos (p.2.1 - p.1) = 0} :=
    (hcos1 (measurableSet_singleton 0)).union (hcos2 (measurableSet_singleton 0))
  have hc1 : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ xAxisEmbed (p.2.2 / cos p.2.1)) :=
    measurable_xAxisEmbed.comp (by fun_prop)
  have hc2 : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ yAxisEmbed p.1 (p.2.2 / cos (p.2.1 - p.1))) := by
    have heq : (fun u : ℝ × ℝ ↦ yAxisEmbed u.1 u.2) =
        fun u ↦ WithLp.toLp 2 ![u.2 * cos u.1, u.2 * sin u.1] := by
      ext u i
      fin_cases i <;> simp
    have hcont : Continuous fun u : ℝ × ℝ ↦ yAxisEmbed u.1 u.2 := by
      rw [heq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_snd.mul (continuous_cos.comp continuous_fst)
      · exact continuous_snd.mul (continuous_sin.comp continuous_fst)
    exact hcont.measurable.comp (measurable_fst.prodMk (by fun_prop))
  have hdist : Measurable fun p : ℝ × (ℝ × ℝ) ↦
      dist (xAxisEmbed (p.2.2 / cos p.2.1)) (yAxisEmbed p.1 (p.2.2 / cos (p.2.1 - p.1))) :=
    continuous_dist.measurable.comp (hc1.prodMk hc2)
  exact Measurable.ite hcond measurable_const
    (((hm1.const_mul 2).add (hm2.const_mul 2)).min ((hm1.add hm2).add hdist))

@[fun_prop]
theorem measurable_exactSpatialVoidLength (t θ : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ exactSpatialVoidLength t θ q.1 q.2 :=
  (measurable_exactSpatialVoidLength_joint t).comp (measurable_const.prodMk measurable_id)

/-! ## Section 4.2: Direction-Angle Parameterization and Reachable-Interval Formulas -/

/-- Line $L(p, \alpha) = \{x \in \mathbb{R}^2 : -x_0 \sin\alpha + x_1 \cos\alpha = p\}$
with unit direction $u_\alpha = (\cos\alpha, \sin\alpha)^\top$ and unit normal
$n_\alpha = (-\sin\alpha, \cos\alpha)^\top$ (eq. `eq:line-parameterization`). -/
noncomputable def v3LineCarrier (p α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -(x 0) * sin α + x 1 * cos α = p}

theorem v3LineCarrier_eq_planarLineCarrier (p α : ℝ) :
    v3LineCarrier p α = Geometry.planarLineCarrier (α + π / 2) p := by
  ext x
  rw [v3LineCarrier, mem_ofPred_eq, Geometry.mem_planarLineCarrier_iff,
    cos_add_pi_div_two, sin_add_pi_div_two]
  constructor <;> intro h <;> linarith

/-- Unit-speed parameterization $q \mapsto p\,n_\alpha + q\,u_\alpha$ of $L(p, \alpha)$
matching Section 4.2 of `arXiv:2411.16441v3`. -/
noncomputable def v3LineParam (p α q : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-p * sin α + q * cos α, p * cos α + q * sin α]

@[simp]
theorem v3LineParam_apply_zero (p α q : ℝ) :
    v3LineParam p α q 0 = -p * sin α + q * cos α := by
  simp [v3LineParam]

@[simp]
theorem v3LineParam_apply_one (p α q : ℝ) :
    v3LineParam p α q 1 = p * cos α + q * sin α := by
  simp [v3LineParam]

theorem v3LineParam_eq_planarLineParam (p α q : ℝ) :
    v3LineParam p α q = Geometry.planarLineParam (α + π / 2) p (-q) := by
  ext i
  fin_cases i <;> dsimp
  · rw [v3LineParam_apply_zero, Geometry.planarLineParam_apply_zero, cos_add_pi_div_two,
      sin_add_pi_div_two]
    ring
  · rw [v3LineParam_apply_one, Geometry.planarLineParam_apply_one, cos_add_pi_div_two,
      sin_add_pi_div_two]
    ring

theorem isometry_v3LineParam (p α : ℝ) : Isometry (v3LineParam p α) := by
  have heq : v3LineParam p α = fun q ↦ Geometry.planarLineParam (α + π / 2) p (-q) :=
    funext (v3LineParam_eq_planarLineParam p α)
  rw [heq]
  exact (Geometry.isometry_planarLineParam (α + π / 2) p).comp isometry_neg

theorem v3LineParam_mem_v3LineCarrier (p α q : ℝ) :
    v3LineParam p α q ∈ v3LineCarrier p α := by
  rw [v3LineParam_eq_planarLineParam, v3LineCarrier_eq_planarLineCarrier]
  exact (Geometry.planarLineCarrier_eq_range (α + π / 2) p).symm ▸ ⟨-q, rfl⟩

/-- Signed coordinate $s_0 = -p / \sin\alpha$ along $L_0$ (eq. `eq:initial-line-coordinates`),
returning `0` on the measure-zero parallel orientation $\sin\alpha = 0$. -/
noncomputable def v3InitCoord0 (p α : ℝ) : ℝ :=
  if sin α = 0 then 0 else -p / sin α

/-- Signed coordinate $s_\theta = p / \sin(\theta - \alpha)$ along $L_\theta$
(eq. `eq:initial-line-coordinates`), returning `0` on the measure-zero parallel orientation
$\sin(\theta - \alpha) = 0$. -/
noncomputable def v3InitCoordTheta (p α θ : ℝ) : ℝ :=
  if sin (θ - α) = 0 then 0 else p / sin (θ - α)

/-- Residual-line coordinate $q_0 = -p \cot\alpha$ of $L(p, \alpha) \cap L_0$
(eq. `eq:residual-line-coordinates`). -/
noncomputable def v3ResCoord0 (p α : ℝ) : ℝ :=
  if sin α = 0 then 0 else -p * cos α / sin α

/-- Residual-line coordinate $q_\theta = p \cot(\theta - \alpha)$ of $L(p, \alpha) \cap L_\theta$
(eq. `eq:residual-line-coordinates`). -/
noncomputable def v3ResCoordTheta (p α θ : ℝ) : ℝ :=
  if sin (θ - α) = 0 then 0 else p * cos (θ - α) / sin (θ - α)

theorem v3LineParam_resCoord0 {p α : ℝ} (hsin : sin α ≠ 0) :
    v3LineParam p α (v3ResCoord0 p α) = xAxisEmbed (v3InitCoord0 p α) := by
  rw [v3ResCoord0, v3InitCoord0,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hsin),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hsin)]
  ext i
  fin_cases i <;> dsimp
  · rw [v3LineParam_apply_zero, xAxisEmbed_apply_zero]
    have hsc := cos_sq_add_sin_sq α
    field_simp [hsin]
    linear_combination -p * hsc
  · rw [v3LineParam_apply_one, xAxisEmbed_apply_one]
    field_simp [hsin]
    ring

theorem v3LineParam_resCoordTheta {p α θ : ℝ} (hsin : sin (θ - α) ≠ 0) :
    v3LineParam p α (v3ResCoordTheta p α θ) = yAxisEmbed θ (v3InitCoordTheta p α θ) := by
  rw [v3ResCoordTheta, v3InitCoordTheta,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hsin),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hsin)]
  ext i
  fin_cases i <;> dsimp
  · rw [v3LineParam_apply_zero, yAxisEmbed_apply_zero]
    have hcos : cos (θ - α) * cos α - sin (θ - α) * sin α = cos θ := by
      rw [← cos_add, show θ - α + α = θ by ring]
    field_simp [hsin]
    linear_combination p * hcos
  · rw [v3LineParam_apply_one, yAxisEmbed_apply_one]
    have hsin' : sin (θ - α) * cos α + cos (θ - α) * sin α = sin θ := by
      rw [← sin_add, show θ - α + α = θ by ring]
    field_simp [hsin]
    linear_combination p * hsin'

/-- Remaining path-length budget $b_0 = (t - |s_0|)_+$ after reaching $L(p, \alpha)$ via $L_0$
(eq. `eq:remaining-budgets`). -/
noncomputable def v3Budget0 (t p α : ℝ) : ℝ :=
  if sin α = 0 then 0 else max 0 (t - |p / sin α|)

/-- Remaining path-length budget $b_\theta = (t - |s_\theta|)_+$ after reaching $L(p, \alpha)$
via $L_\theta$ (eq. `eq:remaining-budgets`). -/
noncomputable def v3BudgetTheta (t p α θ : ℝ) : ℝ :=
  if sin (θ - α) = 0 then 0 else max 0 (t - |p / sin (θ - α)|)

theorem v3Budget0_nonneg (t p α : ℝ) : 0 ≤ v3Budget0 t p α := by
  unfold v3Budget0
  split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

theorem v3BudgetTheta_nonneg (t p α θ : ℝ) : 0 ≤ v3BudgetTheta t p α θ := by
  unfold v3BudgetTheta
  split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

/-- Union length $\ell_t(p, \alpha; \theta)$ of the two reachable intervals $I_0 \cup I_\theta$
on $L(p, \alpha)$ (eq. `eq:union-length`). -/
noncomputable def v3UnionLength (t p α θ : ℝ) : ℝ :=
  let b₀ := v3Budget0 t p α
  let bθ := v3BudgetTheta t p α θ
  let q₀ := v3ResCoord0 p α
  let qθ := v3ResCoordTheta p α θ
  2 * b₀ + 2 * bθ - max 0 (min (q₀ + b₀) (qθ + bθ) - max (q₀ - b₀) (qθ - bθ))

theorem v3UnionLength_def (t p α θ : ℝ) :
    v3UnionLength t p α θ =
      (let b₀ := v3Budget0 t p α
       let bθ := v3BudgetTheta t p α θ
       let q₀ := v3ResCoord0 p α
       let qθ := v3ResCoordTheta p α θ
       2 * b₀ + 2 * bθ - max 0 (min (q₀ + b₀) (qθ + bθ) - max (q₀ - b₀) (qθ - bθ))) := by
  unfold v3UnionLength; rfl

theorem v3UnionLength_nonneg (t p α θ : ℝ) : 0 ≤ v3UnionLength t p α θ := by
  rw [v3UnionLength_def]
  dsimp only
  have hb₀ : 0 ≤ v3Budget0 t p α := v3Budget0_nonneg t p α
  have hbθ : 0 ≤ v3BudgetTheta t p α θ := v3BudgetTheta_nonneg t p α θ
  have h1 : min (v3ResCoord0 p α + v3Budget0 t p α) (v3ResCoordTheta p α θ + v3BudgetTheta t p α θ)
      ≤ v3ResCoord0 p α + v3Budget0 t p α := min_le_left _ _
  have h2 : v3ResCoord0 p α - v3Budget0 t p α ≤
      max (v3ResCoord0 p α - v3Budget0 t p α) (v3ResCoordTheta p α θ - v3BudgetTheta t p α θ) :=
    le_max_left _ _
  have hmax : max 0 (min (v3ResCoord0 p α + v3Budget0 t p α)
      (v3ResCoordTheta p α θ + v3BudgetTheta t p α θ) -
      max (v3ResCoord0 p α - v3Budget0 t p α)
      (v3ResCoordTheta p α θ - v3BudgetTheta t p α θ)) ≤ 2 * v3Budget0 t p α :=
    max_le (by linarith) (by linarith)
  linarith

private theorem unionLength_eq_min_of_tri {q₀ q₁ b₀ b₁ : ℝ}
    (_hb₀ : 0 ≤ b₀) (_hb₁ : 0 ≤ b₁) (htri : |b₀ - b₁| ≤ |q₀ - q₁|) :
    2 * b₀ + 2 * b₁ - max 0 (min (q₀ + b₀) (q₁ + b₁) - max (q₀ - b₀) (q₁ - b₁)) =
      min (2 * b₀ + 2 * b₁) (b₀ + b₁ + |q₀ - q₁|) := by
  rcases le_total q₀ q₁ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at htri ⊢
    have htri' := abs_le.mp htri
    have hmin : min (q₀ + b₀) (q₁ + b₁) = q₀ + b₀ := min_eq_left (by linarith)
    have hmax : max (q₀ - b₀) (q₁ - b₁) = q₁ - b₁ := max_eq_right (by linarith)
    rw [hmin, hmax]
    rcases le_total (b₀ + b₁) (q₁ - q₀) with hgap | hgap
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at htri ⊢
    have htri' := abs_le.mp htri
    have hmin : min (q₀ + b₀) (q₁ + b₁) = q₁ + b₁ := min_eq_right (by linarith)
    have hmax : max (q₀ - b₀) (q₁ - b₁) = q₀ - b₀ := max_eq_left (by linarith)
    rw [hmin, hmax]
    rcases le_total (b₀ + b₁) (q₀ - q₁) with hgap | hgap
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring

/-- Exact geometric agreement between the direction-angle union-length formula `v3UnionLength`
(eq. `eq:union-length`) and the normal-angle spatial chord length `exactSpatialVoidLength`
on every non-singular residual line. -/
theorem v3UnionLength_eq_exactSpatialVoidLength {t p α θ : ℝ}
    (hsin0 : sin α ≠ 0) (hsinθ : sin (θ - α) ≠ 0) :
    v3UnionLength t p α θ = exactSpatialVoidLength t θ (α + π / 2) p := by
  have hcos1 : cos (α + π / 2) = -sin α := cos_add_pi_div_two α
  have hcos2 : cos (α + π / 2 - θ) = sin (θ - α) := by
    rw [show α + π / 2 - θ = (α - θ) + π / 2 by ring, cos_add_pi_div_two, ← sin_neg, neg_sub]
  have hcos1_ne : cos (α + π / 2) ≠ 0 := by rw [hcos1]; exact neg_ne_zero.mpr hsin0
  have hcos2_ne : cos (α + π / 2 - θ) ≠ 0 := by rwa [hcos2]
  have hs0 : p / cos (α + π / 2) = v3InitCoord0 p α := by
    rw [hcos1, v3InitCoord0, ite_eq_right_iff.mpr (fun h ↦ absurd h hsin0), div_neg, neg_div]
  have hsθ : p / cos (α + π / 2 - θ) = v3InitCoordTheta p α θ := by
    rw [hcos2, v3InitCoordTheta, ite_eq_right_iff.mpr (fun h ↦ absurd h hsinθ)]
  have hR1 : segBranchRadius t (α + π / 2) p = v3Budget0 t p α := by
    rw [segBranchRadius_def, v3Budget0,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcos1_ne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hsin0), hcos1, div_neg, abs_neg]
  have hR2 : segBranchRadius t (α + π / 2 - θ) p = v3BudgetTheta t p α θ := by
    rw [segBranchRadius_def, v3BudgetTheta,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcos2_ne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hsinθ), hcos2]
  have hdist : dist (xAxisEmbed (p / cos (α + π / 2)))
      (yAxisEmbed θ (p / cos (α + π / 2 - θ))) = |v3ResCoord0 p α - v3ResCoordTheta p α θ| := by
    rw [hs0, hsθ, ← v3LineParam_resCoord0 hsin0, ← v3LineParam_resCoordTheta hsinθ,
      (isometry_v3LineParam p α).dist_eq, Real.dist_eq]
  have htri_s : abs (|p / sin α| - |p / sin (θ - α)|) ≤
      |v3ResCoord0 p α - v3ResCoordTheta p α θ| := by
    rw [← hdist, hs0, hsθ]
    have hnorm0 : |p / sin α| =
        dist (xAxisEmbed (v3InitCoord0 p α)) (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [dist_comm, ← xAxisEmbed_zero, isometry_xAxisEmbed.dist_eq, Real.dist_eq, zero_sub,
        abs_neg, v3InitCoord0, ite_eq_right_iff.mpr (fun h ↦ absurd h hsin0), neg_div, abs_neg]
    have hnormθ : |p / sin (θ - α)| =
        dist (yAxisEmbed θ (v3InitCoordTheta p α θ)) (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [dist_comm, ← yAxisEmbed_zero θ, (isometry_yAxisEmbed θ).dist_eq, Real.dist_eq, zero_sub,
        abs_neg, v3InitCoordTheta, ite_eq_right_iff.mpr (fun h ↦ absurd h hsinθ)]
    rw [hnorm0, hnormθ]
    exact abs_dist_sub_le _ _ 0
  have htri_b : |v3Budget0 t p α - v3BudgetTheta t p α θ| ≤
      |v3ResCoord0 p α - v3ResCoordTheta p α θ| := by
    have h1 : |v3Budget0 t p α - v3BudgetTheta t p α θ| ≤
        abs (|p / sin α| - |p / sin (θ - α)|) := by
      rw [v3Budget0, v3BudgetTheta,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hsin0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hsinθ)]
      have hmax : ∀ x y : ℝ, |max 0 x - max 0 y| ≤ |x - y| := by
        intro x y
        rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
        · rw [max_eq_right hx, max_eq_right hy]
        · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
            abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
            abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
      calc
        |max 0 (t - |p / sin α|) - max 0 (t - |p / sin (θ - α)|)| ≤
            |(t - |p / sin α|) - (t - |p / sin (θ - α)|)| := hmax _ _
        _ = |-(|p / sin α| - |p / sin (θ - α)|)| := by ring_nf
        _ = abs (|p / sin α| - |p / sin (θ - α)|) := abs_neg _
    exact h1.trans htri_s
  rw [exactSpatialVoidLength_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hcos1_ne, hcos2_ne⟩)),
    hR1, hR2, hdist, v3UnionLength_def]
  exact unionLength_eq_min_of_tri (v3Budget0_nonneg t p α) (v3BudgetTheta_nonneg t p α θ) htri_b

/-- Offset support radius $a_t(\alpha, \theta) = t \max\{|\sin\alpha|, |\sin(\theta - \alpha)|\}$
(eq. `eq:p-support`). -/
noncomputable def v3SupportRadius (t α θ : ℝ) : ℝ :=
  t * max |sin α| |sin (θ - α)|

theorem v3SupportRadius_def (t α θ : ℝ) :
    v3SupportRadius t α θ = t * max |sin α| |sin (θ - α)| := by
  unfold v3SupportRadius; rfl

theorem v3SupportRadius_nonneg {t : ℝ} (ht : 0 ≤ t) (α θ : ℝ) :
    0 ≤ v3SupportRadius t α θ := by
  rw [v3SupportRadius_def]
  exact mul_nonneg ht (le_max_of_le_left (abs_nonneg _))

/-- Support property (eq. `eq:p-support`): whenever $|p| > a_t(\alpha, \theta)$ and $t \ge 0$,
the reachable union length $\ell_t(p, \alpha; \theta)$ vanishes. -/
theorem v3UnionLength_eq_zero_of_support {t p α θ : ℝ} (ht : 0 ≤ t)
    (hp : v3SupportRadius t α θ < |p|) :
    v3UnionLength t p α θ = 0 := by
  rw [v3SupportRadius_def] at hp
  have hb0 : v3Budget0 t p α = 0 := by
    unfold v3Budget0
    split_ifs with hs
    · rfl
    · have hpos : 0 < |sin α| := abs_pos.mpr hs
      have hlt : t < |p / sin α| := by
        rw [abs_div, lt_div_iff₀ hpos]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) ht) hp
      exact max_eq_left (sub_nonpos.mpr hlt.le)
  have hbθ : v3BudgetTheta t p α θ = 0 := by
    unfold v3BudgetTheta
    split_ifs with hs
    · rfl
    · have hpos : 0 < |sin (θ - α)| := abs_pos.mpr hs
      have hlt : t < |p / sin (θ - α)| := by
        rw [abs_div, lt_div_iff₀ hpos]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) ht) hp
      exact max_eq_left (sub_nonpos.mpr hlt.le)
  rw [v3UnionLength_def]
  dsimp only
  rw [hb0, hbθ, mul_zero, add_zero, add_zero, sub_zero, add_zero, sub_zero, zero_sub]
  have hle : min (v3ResCoord0 p α) (v3ResCoordTheta p α θ) ≤
      max (v3ResCoord0 p α) (v3ResCoordTheta p α θ) :=
    (min_le_left _ _).trans (le_max_left _ _)
  rw [max_eq_left (sub_nonpos.mpr hle), neg_zero]

/-! ## Residual-Line Exponent Integral $H(t, \theta)$ and Domination by $M(t, \theta)$ -/

/-- The residual-line exponent integral $H(t, \theta)$ from Theorem 4.2 (eq. `eq:H-function`):
$H(t, \theta) = \int_0^\pi \int_{-a_t(\alpha, \theta)}^{a_t(\alpha, \theta)}
(1 - \exp(-\mu \ell_t(p, \alpha; \theta)))\,\mathrm{d}p\,\mathrm{d}\alpha$. -/
noncomputable def intersectionH (mu t θ : ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..π,
    ∫ p in (-v3SupportRadius t α θ)..(v3SupportRadius t α θ),
      (1 - exp (-mu * v3UnionLength t p α θ))

theorem intersectionH_def (mu t θ : ℝ) :
    intersectionH mu t θ =
      ∫ α in (0 : ℝ)..π,
        ∫ p in (-v3SupportRadius t α θ)..(v3SupportRadius t α θ),
          (1 - exp (-mu * v3UnionLength t p α θ)) := by
  unfold intersectionH; rfl

@[simp]
theorem intersectionH_mu_zero (t θ : ℝ) : intersectionH 0 t θ = 0 := by
  simp [intersectionH_def]

/-- Affine quadrature change of variable $p = a_t(\alpha, \theta) z$, $z \in [-1, 1]$
(`sections/04_typical_intersection_distribution.tex`, display following Theorem 4.2). -/
theorem intersectionH_eq_affine_integral (mu t θ : ℝ) :
    intersectionH mu t θ =
      ∫ α in (0 : ℝ)..π, v3SupportRadius t α θ *
        ∫ z in (-1 : ℝ)..1,
          (1 - exp (-mu * v3UnionLength t (v3SupportRadius t α θ * z) α θ)) := by
  rw [intersectionH_def]
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  set a := v3SupportRadius t α θ
  by_cases ha : a = 0
  · simp [ha]
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun p : ℝ ↦ 1 - exp (-mu * v3UnionLength t p α θ)) (a := -1) (b := 1) ha
    rw [smul_eq_mul, mul_neg_one, mul_one] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

theorem integrableOn_one_sub_exp_exactSpatialVoidLength (mu t θ : ℝ)
    (hmu : 0 ≤ mu) :
    IntegrableOn (fun q : ℝ × ℝ ↦ 1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2))
      (Ico 0 π ×ˢ univ) volume := by
  let S : Set (ℝ × ℝ) := Ico 0 π ×ˢ Icc (-t) t
  have hS_meas : MeasurableSet S := measurableSet_Ico.prod measurableSet_Icc
  have hS_fin : volume S < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨(measurable_const.sub (((measurable_exactSpatialVoidLength t θ).const_mul (-mu)).exp)
    ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc
    ∫⁻ q in Ico 0 π ×ˢ univ,
        ‖1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2)‖ₑ ∂volume
      ≤ ∫⁻ q in S, (1 : ℝ≥0∞) ∂volume := by
        rw [← lintegral_indicator (measurableSet_Ico.prod MeasurableSet.univ),
          ← lintegral_indicator hS_meas]
        refine lintegral_mono fun q ↦ ?_
        by_cases hq : q ∈ Ico 0 π ×ˢ univ
        · by_cases hqt : q ∈ S
          · rw [indicator_of_mem hq, indicator_of_mem hqt]
            have h0 : 0 ≤ exp (-mu * exactSpatialVoidLength t θ q.1 q.2) := (exp_pos _).le
            have h1 : exp (-mu * exactSpatialVoidLength t θ q.1 q.2) ≤ 1 :=
              exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmu)
                  (exactSpatialVoidLength_nonneg t θ q.1 q.2))
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr h1), ENNReal.ofReal_le_one]
            linarith
          · have hgt : t < |q.2| := by
              by_contra hle
              exact hqt ⟨hq.1, abs_le.mp (not_lt.mp hle)⟩
            have hz : exactSpatialVoidLength t θ q.1 q.2 = 0 :=
              exactSpatialVoidLength_eq_zero_of_abs_gt hgt
            rw [indicator_of_mem hq, indicator_of_notMem hqt, hz, mul_zero, exp_zero, sub_self,
              eNorm_zero]
        · rw [indicator_of_notMem hq, indicator_of_notMem (fun (h : q ∈ S) ↦ hq ⟨h.1, mem_univ _⟩)]
    _ < ∞ := by simpa using hS_fin

private theorem ae_sin_and_sin_sub_ne_zero (θ : ℝ) :
    ∀ᵐ α ∂(volume : Measure ℝ), sin α ≠ 0 ∧ sin (θ - α) ≠ 0 := by
  let Z : Set ℝ := range (fun k : ℤ ↦ (k : ℝ) * π) ∪ range (fun k : ℤ ↦ θ - (k : ℝ) * π)
  have hZ_vol : volume Z = 0 :=
    ((countable_range _).union (countable_range _)).measure_zero volume
  have hZ_ae : ∀ᵐ α ∂(volume : Measure ℝ), α ∉ Z :=
    compl_mem_ae_iff.mpr (by simpa using hZ_vol)
  filter_upwards [hZ_ae] with α hα
  refine ⟨fun h0 ↦ hα (Or.inl ?_), fun h0 ↦ hα (Or.inr ?_)⟩
  · rcases sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
    exact ⟨k, hk⟩
  · rcases sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩

private theorem inner_v3_eq_full_exact {mu t θ α : ℝ} (ht : 0 ≤ t)
    (hsin0 : sin α ≠ 0) (hsinθ : sin (θ - α) ≠ 0) :
    (∫ p in (-v3SupportRadius t α θ)..(v3SupportRadius t α θ),
        (1 - exp (-mu * v3UnionLength t p α θ))) =
      ∫ p : ℝ, (1 - exp (-mu * exactSpatialVoidLength t θ (α + π / 2) p)) := by
  have ha : 0 ≤ v3SupportRadius t α θ := v3SupportRadius_nonneg ht α θ
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hcongr :
      (∫ p in Ioc (-v3SupportRadius t α θ) (v3SupportRadius t α θ),
          (1 - exp (-mu * v3UnionLength t p α θ))) =
        ∫ p in Icc (-v3SupportRadius t α θ) (v3SupportRadius t α θ),
          (1 - exp (-mu * exactSpatialVoidLength t θ (α + π / 2) p)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun p _ ↦ ?_
    rw [v3UnionLength_eq_exactSpatialVoidLength hsin0 hsinθ]
  rw [hcongr, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  by_cases hp : p ∈ Icc (-v3SupportRadius t α θ) (v3SupportRadius t α θ)
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp]
    have hgt : v3SupportRadius t α θ < |p| := by
      by_contra hle
      exact hp (abs_le.mp (not_lt.mp hle))
    have hz : exactSpatialVoidLength t θ (α + π / 2) p = 0 := by
      rw [← v3UnionLength_eq_exactSpatialVoidLength hsin0 hsinθ]
      exact v3UnionLength_eq_zero_of_support ht hgt
    dsimp only
    rw [hz, mul_zero, exp_zero, sub_self]

/-- Bridge identity connecting the direction-angle integral `intersectionH mu t θ`
(eq. `eq:H-function`) to the Crofton parameter-space integral over `[0, π) × ℝ`. -/
theorem intersectionH_eq_setIntegral_exactSpatialVoidLength {mu t : ℝ} (hmu : 0 ≤ mu)
    (ht : 0 ≤ t) (θ : ℝ) :
    intersectionH mu t θ =
      ∫ q in Ico (0 : ℝ) π ×ˢ (univ : Set ℝ),
        (1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2)) := by
  let g : ℝ → ℝ := fun β ↦ ∫ p : ℝ, (1 - exp (-mu * exactSpatialVoidLength t θ β p))
  have hg_per : Function.Periodic g π := by
    intro β
    dsimp only [g]
    have hneg := integral_neg_eq_self
      (fun p : ℝ ↦ 1 - exp (-mu * exactSpatialVoidLength t θ (β + π) p)) (volume : Measure ℝ)
    rw [← hneg]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [exactSpatialVoidLength_add_pi_neg]
  have h1 : intersectionH mu t θ = ∫ α in (0 : ℝ)..π, g (α + π / 2) := by
    rw [intersectionH_def, intervalIntegral.integral_of_le pi_pos.le,
      intervalIntegral.integral_of_le pi_pos.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_sin_and_sin_sub_ne_zero θ] with α ⟨hsin0, hsinθ⟩ _
    exact inner_v3_eq_full_exact ht hsin0 hsinθ
  have h2 : (∫ α in (0 : ℝ)..π, g (α + π / 2)) = ∫ β in (0 : ℝ)..π, g β := by
    rw [intervalIntegral.integral_comp_add_right g (π / 2), zero_add, add_comm π (π / 2)]
    simpa [zero_add] using hg_per.intervalIntegral_add_eq (π / 2) 0
  have h3 : (∫ β in (0 : ℝ)..π, g β) =
      ∫ q in Ico (0 : ℝ) π ×ˢ (univ : Set ℝ),
        (1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2)) := by
    have hint := integrableOn_one_sub_exp_exactSpatialVoidLength mu t θ hmu
    have hres : (volume.restrict (Ico (0 : ℝ) π)).prod (volume : Measure ℝ) =
        (volume : Measure (ℝ × ℝ)).restrict (Ico 0 π ×ˢ univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [intervalIntegral.integral_of_le pi_pos.le,
      Measure.restrict_congr_set (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm)]
    have hfub := integral_prod (μ := volume.restrict (Ico (0 : ℝ) π)) (ν := (volume : Measure ℝ))
      (fun q : ℝ × ℝ ↦ 1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2))
      (by rwa [hres])
    rw [hres] at hfub
    exact hfub.symm
  exact h1.trans (h2.trans h3)

theorem intersectionH_nonneg {mu t : ℝ} (hmu : 0 ≤ mu) (ht : 0 ≤ t) (θ : ℝ) :
    0 ≤ intersectionH mu t θ := by
  rw [intersectionH_eq_setIntegral_exactSpatialVoidLength hmu ht θ]
  refine setIntegral_nonneg (measurableSet_Ico.prod MeasurableSet.univ) fun q _ ↦ ?_
  have h1 : exp (-mu * exactSpatialVoidLength t θ q.1 q.2) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmu)
      (exactSpatialVoidLength_nonneg t θ q.1 q.2))
  linarith

theorem intersectionH_mono_t {mu t₁ t₂ : ℝ} (hmu : 0 ≤ mu) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (θ : ℝ) :
    intersectionH mu t₁ θ ≤ intersectionH mu t₂ θ := by
  rw [intersectionH_eq_setIntegral_exactSpatialVoidLength hmu ht₁ θ,
    intersectionH_eq_setIntegral_exactSpatialVoidLength hmu (ht₁.trans ht) θ]
  refine setIntegral_mono_on
    (integrableOn_one_sub_exp_exactSpatialVoidLength mu t₁ θ hmu)
    (integrableOn_one_sub_exp_exactSpatialVoidLength mu t₂ θ hmu)
    (measurableSet_Ico.prod MeasurableSet.univ) fun q _ ↦ ?_
  have hZ := exactSpatialVoidLength_mono_t (θ := θ) (α := q.1) (r := q.2) ht
  linarith [exp_le_exp.mpr (by nlinarith : -mu * exactSpatialVoidLength t₂ θ q.1 q.2 ≤
    -mu * exactSpatialVoidLength t₁ θ q.1 q.2)]

theorem intersectionH_mono_mu {mu₁ mu₂ t : ℝ} (hmu₁ : 0 ≤ mu₁) (hmu : mu₁ ≤ mu₂) (ht : 0 ≤ t)
    (θ : ℝ) :
    intersectionH mu₁ t θ ≤ intersectionH mu₂ t θ := by
  rw [intersectionH_eq_setIntegral_exactSpatialVoidLength hmu₁ ht θ,
    intersectionH_eq_setIntegral_exactSpatialVoidLength (hmu₁.trans hmu) ht θ]
  refine setIntegral_mono_on
    (integrableOn_one_sub_exp_exactSpatialVoidLength mu₁ t θ hmu₁)
    (integrableOn_one_sub_exp_exactSpatialVoidLength mu₂ t θ (hmu₁.trans hmu))
    (measurableSet_Ico.prod MeasurableSet.univ) fun q _ ↦ ?_
  have hZ := exactSpatialVoidLength_nonneg t θ q.1 q.2
  linarith [exp_le_exp.mpr (by nlinarith : -mu₂ * exactSpatialVoidLength t θ q.1 q.2 ≤
    -mu₁ * exactSpatialVoidLength t θ q.1 q.2)]

theorem measurable_intersectionH {mu t : ℝ} (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    Measurable fun θ : ℝ ↦ intersectionH mu t θ := by
  have heq : (fun θ : ℝ ↦ intersectionH mu t θ) = fun θ ↦
      ∫ q in Ico (0 : ℝ) π ×ˢ (univ : Set ℝ),
        (1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2)) :=
    funext fun θ ↦ intersectionH_eq_setIntegral_exactSpatialVoidLength hmu ht θ
  rw [heq]
  have hmeas : StronglyMeasurable fun p : ℝ × (ℝ × ℝ) ↦
      1 - exp (-mu * exactSpatialVoidLength t p.1 p.2.1 p.2.2) :=
    (measurable_const.sub (((measurable_exactSpatialVoidLength_joint t).const_mul (-mu)).exp)
      ).stronglyMeasurable
  exact (hmeas.integral_prod_right').measurable

/-- Key domination inequality for Proposition 4.3:
$H(t, \theta) \le M(t, \theta)$ for all $\mu \ge 0$, $t \ge 0$, and $\theta \in [0, \pi]$. -/
theorem intersectionH_le_exclusionMeasure {mu t θ : ℝ}
    (hmu : 0 ≤ mu) (ht : 0 ≤ t) (hθ : θ ∈ Icc 0 π) :
    intersectionH mu t θ ≤ intersectionExclusionMeasure t θ := by
  rw [← two_mul_integral_max_abs_sin_eq_exclusionMeasure t hθ,
    ← intervalIntegral.integral_const_mul, intersectionH_def]
  have hmeas_inner :
      IntervalIntegrable
        (fun α ↦ ∫ p in (-v3SupportRadius t α θ)..(v3SupportRadius t α θ),
          (1 - exp (-mu * v3UnionLength t p α θ))) volume 0 π := by
    let g : ℝ → ℝ := fun β ↦ ∫ p : ℝ, (1 - exp (-mu * exactSpatialVoidLength t θ β p))
    have hg_meas : Measurable g := by
      have hm : StronglyMeasurable fun q : ℝ × ℝ ↦
          1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2) :=
        (measurable_const.sub (((measurable_exactSpatialVoidLength t θ).const_mul (-mu)).exp)
          ).stronglyMeasurable
      exact (hm.integral_prod_right').measurable
    have hg_bound : ∀ β : ℝ, ‖g β‖ ≤ 2 * t := fun β ↦ by
      have hcongr : g β =
          ∫ p in Icc (-t) t, (1 - exp (-mu * exactSpatialVoidLength t θ β p)) := by
        dsimp only [g]
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        by_cases hp : p ∈ Icc (-t) t
        · rw [indicator_of_mem hp]
        · rw [indicator_of_notMem hp]
          have hgt : t < |p| := by
            by_contra hle
            exact hp (abs_le.mp (not_lt.mp hle))
          dsimp only
          rw [exactSpatialVoidLength_eq_zero_of_abs_gt hgt, mul_zero, exp_zero, sub_self]
      have hnn : 0 ≤ g β := by
        rw [hcongr]
        refine setIntegral_nonneg measurableSet_Icc fun p _ ↦ ?_
        have h1 : exp (-mu * exactSpatialVoidLength t θ β p) ≤ 1 :=
          exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmu)
            (exactSpatialVoidLength_nonneg t θ β p))
        linarith
      have hle : g β ≤ 2 * t := by
        rw [hcongr]
        have hm_p : Measurable fun p : ℝ ↦ 1 - exp (-mu * exactSpatialVoidLength t θ β p) :=
          measurable_const.sub
            ((((measurable_exactSpatialVoidLength t θ).comp
              (measurable_const.prodMk measurable_id)).const_mul (-mu)).exp)
        have hf_int : IntegrableOn
            (fun p : ℝ ↦ 1 - exp (-mu * exactSpatialVoidLength t θ β p)) (Icc (-t) t) volume := by
          refine IntegrableOn.of_bound measure_Icc_lt_top hm_p.aestronglyMeasurable 1
            (ae_of_all _ fun p ↦ ?_)
          rw [Real.norm_eq_abs]
          have h1 : exp (-mu * exactSpatialVoidLength t θ β p) ≤ 1 :=
            exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmu)
              (exactSpatialVoidLength_nonneg t θ β p))
          rw [abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith [exp_pos (-mu * exactSpatialVoidLength t θ β p)]
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-t) t) volume :=
          integrableOn_const measure_Icc_lt_top.ne
        have hmono := setIntegral_mono_on hf_int hconst_int
          measurableSet_Icc fun p _ ↦ by linarith [exp_pos (-mu * exactSpatialVoidLength t θ β p)]
        rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul, mul_one,
          ENNReal.toReal_ofReal (by linarith)] at hmono
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    have hg_int_shift : IntegrableOn (fun α ↦ g (α + π / 2)) (Ioc 0 π) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top
        (hg_meas.comp (measurable_id.add_const (π / 2))).aestronglyMeasurable
        (2 * t) (ae_of_all _ fun α ↦ hg_bound (α + π / 2))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
    refine hg_int_shift.congr ?_
    filter_upwards [ae_restrict_of_ae (ae_sin_and_sin_sub_ne_zero θ)] with α ⟨hsin0, hsinθ⟩
    exact (inner_v3_eq_full_exact ht hsin0 hsinθ).symm
  have hrhs_cont : Continuous fun α ↦ 2 * t * max |sin α| |sin (θ - α)| :=
    continuous_const.mul
      (continuous_sin.abs.max ((continuous_sin.comp (continuous_const.sub continuous_id)).abs))
  have hrhs_int : IntervalIntegrable (fun α ↦ 2 * t * max |sin α| |sin (θ - α)|) volume 0 π :=
    hrhs_cont.intervalIntegrable _ _
  refine intervalIntegral.integral_mono_on pi_pos.le hmeas_inner hrhs_int fun α _ ↦ ?_
  set a := v3SupportRadius t α θ
  have ha : 0 ≤ a := v3SupportRadius_nonneg ht α θ
  have hle_const :
      (∫ p in (-a)..a, (1 - exp (-mu * v3UnionLength t p α θ))) ≤ ∫ _p in (-a)..a, (1 : ℝ) := by
    have hmeas_p : Measurable fun p : ℝ ↦ 1 - exp (-mu * v3UnionLength t p α θ) := by
      have hb0 : Measurable fun p : ℝ ↦ v3Budget0 t p α := by
        unfold v3Budget0
        by_cases h1 : sin α = 0
        · simp only [h1, ↓reduceIte]; exact measurable_const
        · simp only [h1, ↓reduceIte]
          exact measurable_const.max
            (measurable_const.sub (continuous_abs.measurable.comp (measurable_id.div_const _)))
      have hbθ : Measurable fun p : ℝ ↦ v3BudgetTheta t p α θ := by
        unfold v3BudgetTheta
        by_cases h2 : sin (θ - α) = 0
        · simp only [h2, ↓reduceIte]; exact measurable_const
        · simp only [h2, ↓reduceIte]
          exact measurable_const.max
            (measurable_const.sub (continuous_abs.measurable.comp (measurable_id.div_const _)))
      have hq0 : Measurable fun p : ℝ ↦ v3ResCoord0 p α := by
        unfold v3ResCoord0
        by_cases h1 : sin α = 0
        · simp only [h1, ↓reduceIte]; exact measurable_const
        · simp only [h1, ↓reduceIte]
          exact (measurable_id.neg.mul_const _).div_const _
      have hqθ : Measurable fun p : ℝ ↦ v3ResCoordTheta p α θ := by
        unfold v3ResCoordTheta
        by_cases h2 : sin (θ - α) = 0
        · simp only [h2, ↓reduceIte]; exact measurable_const
        · simp only [h2, ↓reduceIte]
          exact (measurable_id.mul_const _).div_const _
      have hlen : Measurable fun p : ℝ ↦ v3UnionLength t p α θ := by
        unfold v3UnionLength
        exact ((hb0.const_mul 2).add (hbθ.const_mul 2)).sub
          (measurable_const.max (((hq0.add hb0).min (hqθ.add hbθ)).sub
            ((hq0.sub hb0).max (hqθ.sub hbθ))))
      exact measurable_const.sub ((hlen.const_mul (-mu)).exp)
    have hint_p : IntervalIntegrable
        (fun p : ℝ ↦ 1 - exp (-mu * v3UnionLength t p α θ)) volume (-a) a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas_p.aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      have h0 : 0 ≤ exp (-mu * v3UnionLength t p α θ) := (exp_pos _).le
      have h1 : exp (-mu * v3UnionLength t p α θ) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmu)
          (v3UnionLength_nonneg t p α θ))
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith
    exact intervalIntegral.integral_mono_on (by linarith) hint_p intervalIntegrable_const
      fun p _ ↦ by linarith [exp_pos (-mu * v3UnionLength t p α θ)]
  calc
    (∫ p in (-a)..a, (1 - exp (-mu * v3UnionLength t p α θ))) ≤ ∫ _p in (-a)..a, (1 : ℝ) :=
      hle_const
    _ = 2 * a := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    _ = 2 * t * max |sin α| |sin (θ - α)| := by
      dsimp only [a]; rw [v3SupportRadius_def]; ring

end Papers.arxiv_2411_16441
