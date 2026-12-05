module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Smooth Descriptions, Homotopies of Convex Sets, and Stationary-Point Differential Equations

Foundational definitions and structural lemmas for homotopy methods in smooth convex optimization
on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms (`arXiv:2403.02095`,
`\label{ssec:problemStatement}`, `\label{ssec:DGL_derivation}`, `\label{lem:minor_det}`,
`\label{ssec:uniqueness_solution}`).

## Main declarations

- `IsSmoothDescription`, `eq_smul_gradient_of_supporting_normal`: smooth descriptions, radial gauge
  boundary analysis, supporting hyperplane uniqueness, and constant supporting sign.
- `IsHessianConcaveAt`, `IsHessianStrictConcaveAt`, `IsStrictlyQuasiConcaveAt`,
  `existsUnique_isMaxOn_linear`, `frontier_parallel_gradient_eq_pair`: exposed boundary points,
  inward gradient, and unique linear maximizers and minimizers.
- `IsSmoothDescriptionHomotopy`, `IsRegularHomotopy`, `IsStationaryPoint`, `minor_det_iff`,
  `parallelQ`, `homotopyMatrix`, `homotopyRhs`, `linearHomotopyMatrix`, `linearHomotopyRhs`,
  `isStationaryPoint_of_homotopy_ode`: homotopies and stationary-point ODE system.
-/

public section

namespace Papers.arxiv_2403_02095

open Filter Metric Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

/-! ### 1. Smooth Descriptions and Supporting Hyperplane Uniqueness -/

/-- A function `p : EuclideanSpace ℝ (Fin n) → ℝ` is a smooth description of a set `C` if `p` is
continuously differentiable and vanishes with nonvanishing gradient at every boundary point of
`C`. -/
def IsSmoothDescription {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 p ∧ ∀ x ∈ frontier C, p x = 0 ∧ ∇ p x ≠ 0

/-- Definitional expansion of `IsSmoothDescription`. -/
theorem isSmoothDescription_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSmoothDescription C p = (ContDiff ℝ 1 p ∧ ∀ x ∈ frontier C, p x = 0 ∧ ∇ p x ≠ 0) := by
  rfl

/-- Characterization of `IsSmoothDescription`. -/
@[simp, grind =]
theorem isSmoothDescription_iff {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSmoothDescription C p ↔ ContDiff ℝ 1 p ∧ ∀ x ∈ frontier C, p x = 0 ∧ ∇ p x ≠ 0 := by
  rfl

/-- Extract $C^1$ smoothness of `p` from `IsSmoothDescription C p`. -/
theorem IsSmoothDescription.contDiff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsSmoothDescription C p) : ContDiff ℝ 1 p := hp.1

/-- Extract differentiability of `p` from `IsSmoothDescription C p`. -/
theorem IsSmoothDescription.differentiable {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsSmoothDescription C p) : Differentiable ℝ p :=
  hp.1.differentiable one_ne_zero

/-- A smooth description vanishes on `frontier C`. -/
theorem IsSmoothDescription.apply_eq_zero {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsSmoothDescription C p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier C) : p x = 0 := (hp.2 x hx).1

/-- A smooth description has nonzero gradient on `frontier C`. -/
theorem IsSmoothDescription.gradient_ne_zero {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsSmoothDescription C p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier C) : ∇ p x ≠ 0 := (hp.2 x hx).2

private lemma inner_gradient_eq_fderiv {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} : ⟪∇ g x, v⟫_ℝ = fderiv ℝ g x v := by
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ g x) v = fderiv ℝ g x v
  simp [gradient]

private lemma second_order_taylor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {x : E} (hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z)
    (hdiff2 : DifferentiableAt ℝ (fderiv ℝ h) x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |h y - h x - fderiv ℝ h x (y - x) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hdiff2.hasFDerivAt.isLittleO hε)
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  let v := y - x; let H := fderiv ℝ (fderiv ℝ h) x
  have hvn : ‖v‖ < min r₁ r₂ := by rwa [dist_eq_norm] at hy
  let φ : ℝ → ℝ := fun t ↦ h (x + t • v) - h x - t * fderiv ℝ h x v - (t ^ 2 / 2) * H v v
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ h (x + t • v) - fderiv ℝ h x - H (t • v)) v
  have hdt : ∀ {t r : ℝ}, 0 ≤ t → t ≤ 1 → min r₁ r₂ ≤ r → dist (x + t • v) x < r := by
    intro t r h0 h1 hr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (hvn.trans_le hr)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ h x v) (fderiv ℝ h x v) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ h x v)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2 using 1
      · ext s; ring
      · ring
    exact ((((hb₁ (hdt ht.1 ht.2 (min_le_left _ _))).hasFDerivAt.comp_hasDerivAt t hline).sub_const
      (h x)).fun_sub hlin).fun_sub (hsq.mul_const (H v v)) |>.congr_deriv (by simp [φ', map_smul])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ1 : φ 1 - φ 0 = h y - h x - fderiv ℝ h x v - (1 / 2 : ℝ) * H v v := by simp [φ, v]
  rw [sub_zero, div_one, hφ1] at hslope
  have hbd : ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ ≤ ε * ‖c • v‖ := by
    simpa only [add_sub_cancel_left] using hb₂ (hdt hc.1.le hc.2.le (min_le_right _ _))
  have hcv : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) hc.2.le
  rw [← hslope, ← Real.norm_eq_abs]
  calc ‖φ' c‖
      ≤ ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε * ‖c • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
    _ ≤ (ε * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv hε.le) (norm_nonneg v)
    _ = ε * ‖v‖ ^ 2 := by ring

private lemma shifted_convex_gauge_props {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_conv : Convex ℝ C) {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ interior C) (hx₀ : x₀ ∈ frontier C) :
    let K := (Homeomorph.addLeft c) ⁻¹' C
    Convex ℝ K ∧ K ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) ∧ gauge K (x₀ - c) = 1 ∧
      ∀ w, gauge K w = 1 ↔ c + w ∈ frontier C := by
  intro K
  have hK_conv : Convex ℝ K := fun u hu v hv a b ha hb hab ↦ by
    change c + (a • u + b • v) ∈ C
    have hEq : c + (a • u + b • v) = a • (c + u) + b • (c + v) := by
      calc c + (a • u + b • v)
          = (a + b) • c + (a • u + b • v) := by rw [hab, one_smul]
        _ = a • (c + u) + b • (c + v) := by rw [add_smul, smul_add, smul_add]; abel
    rw [hEq]; exact hC_conv hu hv ha hb hab
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K := by
    rw [((Homeomorph.addLeft c).preimage_interior C).symm]; simpa using hc
  have hK_nhds : K ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := mem_interior_iff_mem_nhds.mp h0_int
  have hg_iff : ∀ w, gauge K w = 1 ↔ c + w ∈ frontier C := fun w ↦
    (gauge_eq_one_iff_mem_frontier hK_conv hK_nhds).trans
      (Set.ext_iff.mp ((Homeomorph.addLeft c).preimage_frontier C).symm w)
  exact ⟨hK_conv, hK_nhds, (hg_iff (x₀ - c)).mpr (by simpa using hx₀), hg_iff⟩

private lemma radial_gauge_curve_slope {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hC_conv : Convex ℝ C)
    (hp : IsSmoothDescription C p) {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ interior C) (hx₀ : x₀ ∈ frontier C) (v : EuclideanSpace ℝ (Fin n)) :
    let K := (Homeomorph.addLeft c) ⁻¹' C
    let g := fun t : ℝ ↦ gauge K (x₀ - c + t • v)
    (∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 ≤ g t ∧ c + (g t)⁻¹ • (x₀ - c + t • v) ∈ frontier C) ∧
      Tendsto (fun t : ℝ ↦
        (((g t)⁻¹ - 1) / t) * ⟪∇ p x₀, x₀ - c⟫_ℝ + (g t)⁻¹ * ⟪∇ p x₀, v⟫_ℝ)
        (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨hK_conv, hK_nhds, hg₀, hg_iff⟩ := shifted_convex_gauge_props hC_conv hc hx₀
  set K := (Homeomorph.addLeft c) ⁻¹' C
  set w₀ := x₀ - c
  set g := fun t : ℝ ↦ gauge K (w₀ + t • v)
  set y := fun t : ℝ ↦ c + (g t)⁻¹ • (w₀ + t • v)
  have hg_cont : Continuous g := (continuous_gauge hK_conv hK_nhds).comp (by fun_prop)
  have hg0 : g 0 = 1 := by simp [g, hg₀]
  have hev_front : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 ≤ g t ∧ y t ∈ frontier C := by
    have hlt : (1 / 2 : ℝ) < g 0 := by rw [hg0]; norm_num
    filter_upwards [(hg_cont.tendsto 0).eventually (le_mem_nhds hlt)] with t ht
    have hpos : 0 < g t := by linarith
    exact ⟨ht, (hg_iff _).mp (by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le)]; exact inv_mul_cancel₀ hpos.ne')⟩
  obtain ⟨L, hLip⟩ := hK_conv.lipschitz_gauge hK_nhds
  let M : ℝ := 2 * (L : ℝ) * ‖v‖ * ‖w₀‖ + 2 * ‖v‖ + 1
  have hM_pos : 0 < M := by positivity
  have hy_bound : ∀ {t : ℝ}, 1 / 2 ≤ g t → ‖y t - x₀‖ ≤ M * |t| := fun {t} ht ↦ by
    have hpos : 0 < g t := by linarith
    have hdiff_y : y t - x₀ = ((g t)⁻¹ - 1) • w₀ + (t * (g t)⁻¹) • v := by
      simp only [y, w₀, smul_add, sub_smul, one_smul, smul_smul, mul_comm t]; abel
    have hg_lip : |g t - 1| ≤ (L : ℝ) * ‖v‖ * |t| := by
      have hd := hLip.dist_le_mul (w₀ + t • v) w₀
      rw [Real.dist_eq, hg₀, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hd
      calc |g t - 1| ≤ (L : ℝ) * (|t| * ‖v‖) := by simpa [g] using hd
        _ = (L : ℝ) * ‖v‖ * |t| := by ring
    have hinv_le : |(g t)⁻¹ - 1| ≤ 2 * (L : ℝ) * ‖v‖ * |t| := by
      have heq : (g t)⁻¹ - 1 = -(g t - 1) / g t := by field_simp; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |g t - 1| ≤ (L : ℝ) * ‖v‖ * |t| := hg_lip
        _ = (2 * (L : ℝ) * ‖v‖ * |t|) * (1 / 2) := by ring
        _ ≤ (2 * (L : ℝ) * ‖v‖ * |t|) * g t := by gcongr
    have htinv : |t * (g t)⁻¹| ≤ 2 * |t| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      have hinv2 : (g t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      calc |t| * (g t)⁻¹ ≤ |t| * 2 := by gcongr
        _ = 2 * |t| := by ring
    rw [hdiff_y]
    calc ‖((g t)⁻¹ - 1) • w₀ + (t * (g t)⁻¹) • v‖
        ≤ ‖((g t)⁻¹ - 1) • w₀‖ + ‖(t * (g t)⁻¹) • v‖ := norm_add_le _ _
      _ = |(g t)⁻¹ - 1| * ‖w₀‖ + |t * (g t)⁻¹| * ‖v‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ (2 * (L : ℝ) * ‖v‖ * |t|) * ‖w₀‖ + (2 * |t|) * ‖v‖ := by gcongr
      _ ≤ M * |t| := by have := abs_nonneg t; simp only [M]; nlinarith
  refine ⟨hev_front, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have ho : ∀ᶠ x in 𝓝 x₀, ‖p x - p x₀ - fderiv ℝ p x₀ (x - x₀)‖ ≤ (ε / (2 * M)) * ‖x - x₀‖ :=
    Asymptotics.isLittleO_iff.mp (hp.differentiable x₀).hasFDerivAt.isLittleO
      (div_pos hε (mul_pos two_pos hM_pos))
  have hy_tend : Tendsto y (𝓝 0) (𝓝 x₀) := by
    have hy_cont : ContinuousAt y 0 := continuousAt_const.add
      ((hg_cont.continuousAt.inv₀ (by rw [hg0]; norm_num)).smul (by fun_prop))
    have hy0 : y 0 = x₀ := by simp [y, hg0, w₀]
    exact hy0 ▸ hy_cont.tendsto
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hev_front, hy_tend.eventually ho] with t ⟨ht_half, ht_fr⟩ ht_o ht_ne
  have ht_ne' : t ≠ 0 := ht_ne
  have hlin : fderiv ℝ p x₀ (y t - x₀) =
      ((g t)⁻¹ - 1) * ⟪∇ p x₀, w₀⟫_ℝ + (t * (g t)⁻¹) * ⟪∇ p x₀, v⟫_ℝ := by
    have hdiff_y : y t - x₀ = ((g t)⁻¹ - 1) • w₀ + (t * (g t)⁻¹) • v := by
      simp only [y, w₀, smul_add, sub_smul, one_smul, smul_smul, mul_comm t]; abel
    rw [← inner_gradient_eq_fderiv, hdiff_y, inner_add_right, inner_smul_right, inner_smul_right]
  rw [hp.apply_eq_zero ht_fr, hp.apply_eq_zero hx₀, sub_zero, zero_sub, norm_neg,
    Real.norm_eq_abs] at ht_o
  have hquot : (((g t)⁻¹ - 1) / t) * ⟪∇ p x₀, w₀⟫_ℝ + (g t)⁻¹ * ⟪∇ p x₀, v⟫_ℝ =
      fderiv ℝ p x₀ (y t - x₀) / t := by
    rw [hlin, add_div, mul_div_right_comm,
      show t * (g t)⁻¹ * ⟪∇ p x₀, v⟫_ℝ / t = (g t)⁻¹ * ⟪∇ p x₀, v⟫_ℝ by
        rw [mul_assoc, mul_div_cancel_left₀ _ ht_ne']]
  rw [Real.dist_eq, sub_zero, hquot, abs_div, div_lt_iff₀ (abs_pos.mpr ht_ne')]
  calc |fderiv ℝ p x₀ (y t - x₀)|
      ≤ (ε / (2 * M)) * ‖y t - x₀‖ := ht_o
    _ ≤ (ε / (2 * M)) * (M * |t|) := by gcongr; exact hy_bound ht_half
    _ = (ε / 2) * |t| := by field_simp [hM_pos.ne']
    _ < ε * |t| := mul_lt_mul_of_pos_right (half_lt_self hε) (abs_pos.mpr ht_ne')

/-- At any boundary point `x₀ ∈ frontier C` of a convex set `C` with smooth description `p`,
the gradient `∇ p x₀` has nonzero inner product with `x₀ - c` for every interior point
`c ∈ interior C`. -/
theorem inner_gradient_sub_interior_ne_zero {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hC_conv : Convex ℝ C) (hp : IsSmoothDescription C p)
    {x₀ c : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier C) (hc : c ∈ interior C) :
    ⟪∇ p x₀, x₀ - c⟫_ℝ ≠ 0 := by
  intro hzero
  obtain ⟨hK_conv, hK_nhds, hg₀, _⟩ := shifted_convex_gauge_props hC_conv hc hx₀
  obtain ⟨_, hlim⟩ := radial_gauge_curve_slope hC_conv hp hc hx₀ (∇ p x₀)
  simp only [hzero, mul_zero, zero_add] at hlim
  set g := fun t : ℝ ↦ gauge ((Homeomorph.addLeft c) ⁻¹' C) (x₀ - c + t • ∇ p x₀)
  have hg_tend : Tendsto g (𝓝 0) (𝓝 1) := by
    have hg_cont : ContinuousAt g 0 :=
      ((continuous_gauge hK_conv hK_nhds).comp (by fun_prop)).continuousAt
    have hg0 : g 0 = 1 := by simpa [g] using hg₀
    exact hg0 ▸ hg_cont.tendsto
  have hlim2 : Tendsto (fun t : ℝ ↦ (g t)⁻¹ * ⟪∇ p x₀, ∇ p x₀⟫_ℝ)
      (𝓝[≠] 0) (𝓝 (1⁻¹ * ⟪∇ p x₀, ∇ p x₀⟫_ℝ)) :=
    ((hg_tend.inv₀ one_ne_zero).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique hlim2 hlim
  rw [inv_one, one_mul, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at heq
  exact hp.gradient_ne_zero hx₀ heq

/-- Uniqueness of the supporting hyperplane at a boundary point of a smooth convex set: every
supporting normal `ν` at `x₀ ∈ frontier C` is a scalar multiple of `∇ p x₀`. -/
theorem eq_smul_gradient_of_supporting_normal {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (hp : IsSmoothDescription C p) {x₀ c ν : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier C) (hc : c ∈ interior C)
    (hν : ∀ y ∈ C, ⟪ν, y - x₀⟫_ℝ ≤ 0) :
    ν = (⟪ν, x₀ - c⟫_ℝ / ⟪∇ p x₀, x₀ - c⟫_ℝ) • ∇ p x₀ := by
  have hα : ⟪∇ p x₀, x₀ - c⟫_ℝ ≠ 0 := inner_gradient_sub_interior_ne_zero hC_conv hp hx₀ hc
  suffices h : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪ν, v⟫_ℝ = (⟪ν, x₀ - c⟫_ℝ / ⟪∇ p x₀, x₀ - c⟫_ℝ) * ⟪∇ p x₀, v⟫_ℝ by
    apply ext_inner_right ℝ; intro v; rw [inner_smul_left, RCLike.conj_to_real, h v]
  have hle : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪ν, v - (⟪∇ p x₀, v⟫_ℝ / ⟪∇ p x₀, x₀ - c⟫_ℝ) • (x₀ - c)⟫_ℝ ≤ 0 := by
    intro v
    obtain ⟨hK_conv, hK_nhds, hg₀, _⟩ := shifted_convex_gauge_props hC_conv hc hx₀
    obtain ⟨hev_front, hlim⟩ := radial_gauge_curve_slope hC_conv hp hc hx₀ v
    set g := fun t : ℝ ↦ gauge ((Homeomorph.addLeft c) ⁻¹' C) (x₀ - c + t • v)
    set y := fun t : ℝ ↦ c + (g t)⁻¹ • (x₀ - c + t • v)
    have hg_tend : Tendsto g (𝓝 0) (𝓝 1) := by
      have hg_cont : ContinuousAt g 0 :=
        ((continuous_gauge hK_conv hK_nhds).comp (by fun_prop)).continuousAt
      have hg0 : g 0 = 1 := by simpa [g] using hg₀
      exact hg0 ▸ hg_cont.tendsto
    have hginv : Tendsto (fun t : ℝ ↦ (g t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hg_tend.inv₀ one_ne_zero).mono_left nhdsWithin_le_nhds
    have hlim_pos := hlim.mono_left (nhdsGT_le_nhdsNE 0)
    have hq_lim : Tendsto (fun t : ℝ ↦ ((g t)⁻¹ - 1) / t) (𝓝[>] 0)
        (𝓝 (-(⟪∇ p x₀, v⟫_ℝ / ⟪∇ p x₀, x₀ - c⟫_ℝ))) := by
      have h1 : Tendsto (fun t ↦
          ((((g t)⁻¹ - 1) / t) * ⟪∇ p x₀, x₀ - c⟫_ℝ + (g t)⁻¹ * ⟪∇ p x₀, v⟫_ℝ -
            (g t)⁻¹ * ⟪∇ p x₀, v⟫_ℝ) / ⟪∇ p x₀, x₀ - c⟫_ℝ) (𝓝[>] 0)
          (𝓝 ((0 - 1 * ⟪∇ p x₀, v⟫_ℝ) / ⟪∇ p x₀, x₀ - c⟫_ℝ)) :=
        (hlim_pos.sub (hginv.mul tendsto_const_nhds)).div_const _
      have hrew_q : (fun t ↦
          ((((g t)⁻¹ - 1) / t) * ⟪∇ p x₀, x₀ - c⟫_ℝ + (g t)⁻¹ * ⟪∇ p x₀, v⟫_ℝ -
            (g t)⁻¹ * ⟪∇ p x₀, v⟫_ℝ) / ⟪∇ p x₀, x₀ - c⟫_ℝ) =
          fun t ↦ ((g t)⁻¹ - 1) / t := by
        ext t; rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hα]
      rwa [hrew_q, zero_sub, one_mul, neg_div] at h1
    have hy_slope : Tendsto (fun t : ℝ ↦ t⁻¹ • (y t - x₀)) (𝓝[>] 0)
        (𝓝 (v - (⟪∇ p x₀, v⟫_ℝ / ⟪∇ p x₀, x₀ - c⟫_ℝ) • (x₀ - c))) := by
      have hrew : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          t⁻¹ • (y t - x₀) = (((g t)⁻¹ - 1) / t) • (x₀ - c) + (g t)⁻¹ • v := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := ht.out.ne'
        have hy_sub : y t - x₀ = ((g t)⁻¹ - 1) • (x₀ - c) + ((g t)⁻¹ * t) • v := by
          simp only [y, smul_add, sub_smul, one_smul, smul_smul]; abel
        rw [hy_sub, smul_add, smul_smul, smul_smul, div_eq_inv_mul,
          show t⁻¹ * ((g t)⁻¹ * t) = (g t)⁻¹ by field_simp [ht_ne]]
      have hsum := (hq_lim.smul_const (x₀ - c)).add (hginv.smul_const v)
      rw [neg_smul, one_smul, ← sub_eq_neg_add] at hsum
      exact hsum.congr' (hrew.mono fun _ h ↦ h.symm)
    have hinner_lim : Tendsto (fun t : ℝ ↦ ⟪ν, t⁻¹ • (y t - x₀)⟫_ℝ) (𝓝[>] 0)
        (𝓝 ⟪ν, v - (⟪∇ p x₀, v⟫_ℝ / ⟪∇ p x₀, x₀ - c⟫_ℝ) • (x₀ - c)⟫_ℝ) :=
      ((continuous_const.inner continuous_id).tendsto _).comp hy_slope
    refine le_of_tendsto hinner_lim ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hev_front] with t ⟨_, ht_fr⟩ ht_pos
    rw [inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.out.le)
      (hν (y t) (hC_closed.closure_subset ht_fr.1))
  intro v
  have h1 := hle v
  have h2 := hle (-v)
  rw [inner_neg_right, neg_div, neg_smul, sub_neg_eq_add,
    show -v + (⟪∇ p x₀, v⟫_ℝ / ⟪∇ p x₀, x₀ - c⟫_ℝ) • (x₀ - c) =
      -(v - (⟪∇ p x₀, v⟫_ℝ / ⟪∇ p x₀, x₀ - c⟫_ℝ) • (x₀ - c)) by abel,
    inner_neg_right, neg_nonpos] at h2
  have heq := le_antisymm h1 h2
  rw [inner_sub_right, inner_smul_right, sub_eq_zero] at heq
  rw [heq]; ring

/-- At any boundary point `x₀ ∈ frontier C` of a closed convex set `C` with nonempty interior and
smooth description `p`, `⟪∇ p x₀, y - x₀⟫_ℝ` has constant sign on `C` and strict constant sign on
`interior C`. -/
theorem supporting_sign_gradient_of_isSmoothDescription {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_int : (interior C).Nonempty)
    (hp : IsSmoothDescription C p) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier C) :
    (∀ y ∈ C, ⟪∇ p x₀, y - x₀⟫_ℝ ≤ 0 ∧ (y ∈ interior C → ⟪∇ p x₀, y - x₀⟫_ℝ < 0)) ∨
      (∀ y ∈ C, 0 ≤ ⟪∇ p x₀, y - x₀⟫_ℝ ∧ (y ∈ interior C → 0 < ⟪∇ p x₀, y - x₀⟫_ℝ)) := by
  obtain ⟨c, hc⟩ := hC_int
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hC_conv.interior isOpen_interior hx₀.2
  let ν : EuclideanSpace ℝ (Fin n) :=
    -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
  have hν_int : ∀ y ∈ interior C, ⟪ν, y - x₀⟫_ℝ < 0 := fun y hy ↦ by
    simp only [ν, inner_neg_left, inner_sub_right, InnerProductSpace.toDual_symm_apply]
    linarith [hL y hy]
  have hν_C : ∀ y ∈ C, ⟪ν, y - x₀⟫_ℝ ≤ 0 := fun y hy ↦ by
    let θ : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1))
    let z : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ (1 - θ m) • y + θ m • c
    have hz_int : ∀ m, z m ∈ interior C := fun m ↦ by
      have hθ_pos : 0 < θ m := by dsimp [θ]; positivity
      have hθ_lt : θ m < 1 := by
        dsimp [θ]
        have hle : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      exact hC_conv.combo_self_interior_mem_interior hy hc (by linarith) hθ_pos (by ring)
    have hθ_tend : Tendsto θ atTop (𝓝 0) := by
      simpa [θ, mul_zero] using
        (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have hz_tend : Tendsto z atTop (𝓝 y) := by
      have hsum := (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_tend).smul_const y).add
        (hθ_tend.smul_const c)
      simpa [z] using hsum
    have hlim_in : Tendsto (fun m ↦ ⟪ν, z m - x₀⟫_ℝ) atTop (𝓝 ⟪ν, y - x₀⟫_ℝ) :=
      ((continuous_const.inner (continuous_id.sub continuous_const)).tendsto y).comp hz_tend
    exact le_of_tendsto hlim_in (Filter.Eventually.of_forall fun m ↦ (hν_int (z m) (hz_int m)).le)
  have hν_eq := eq_smul_gradient_of_supporting_normal hC_conv hC_closed hp hx₀ hc hν_C
  set μ := ⟪ν, x₀ - c⟫_ℝ / ⟪∇ p x₀, x₀ - c⟫_ℝ
  have hνc : 0 < ⟪ν, x₀ - c⟫_ℝ := by
    have := hν_int c hc; rw [← neg_sub x₀ c, inner_neg_right] at this; linarith
  have hμ_ne : μ ≠ 0 := div_ne_zero hνc.ne' (inner_gradient_sub_interior_ne_zero hC_conv hp hx₀ hc)
  have hgrad_eq : ∇ p x₀ = μ⁻¹ • ν := by rw [hν_eq, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
  rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
  · right; intro y hy
    rw [hgrad_eq, inner_smul_left, RCLike.conj_to_real]
    have hinv_neg : μ⁻¹ < 0 := inv_lt_zero.mpr hμ_neg
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hinv_neg.le (hν_C y hy),
      fun hy_int ↦ mul_pos_of_neg_of_neg hinv_neg (hν_int y hy_int)⟩
  · left; intro y hy
    rw [hgrad_eq, inner_smul_left, RCLike.conj_to_real]
    have hinv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ_pos
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hinv_pos.le (hν_C y hy),
      fun hy_int ↦ mul_neg_of_pos_of_neg hinv_pos (hν_int y hy_int)⟩

/-! ### 2. Second-Order Concavity, Strict Quasi-Concavity, and Exposed Points -/

/-- A function `p` is Hessian-concave at `x` if `-∇²p(x)` is positive semidefinite. -/
def IsHessianConcaveAt {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (-Optimization.hessianMatrix p x).PosSemidef

/-- Definitional expansion of `IsHessianConcaveAt`. -/
theorem isHessianConcaveAt_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsHessianConcaveAt p x = (-Optimization.hessianMatrix p x).PosSemidef := by rfl

/-- Characterization of `IsHessianConcaveAt`. -/
@[simp, grind =]
theorem isHessianConcaveAt_iff {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsHessianConcaveAt p x ↔ (-Optimization.hessianMatrix p x).PosSemidef := by rfl

/-- A function `p` is Hessian-strictly-concave at `x` if `-∇²p(x)` is positive definite. -/
def IsHessianStrictConcaveAt {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (-Optimization.hessianMatrix p x).PosDef

/-- Definitional expansion of `IsHessianStrictConcaveAt`. -/
theorem isHessianStrictConcaveAt_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsHessianStrictConcaveAt p x = (-Optimization.hessianMatrix p x).PosDef := by rfl

/-- Characterization of `IsHessianStrictConcaveAt`. -/
@[simp, grind =]
theorem isHessianStrictConcaveAt_iff {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsHessianStrictConcaveAt p x ↔ (-Optimization.hessianMatrix p x).PosDef := by rfl

/-- A function `p` is strictly quasi-concave at `x` in the second-order sense if its Hessian
quadratic form is strictly negative on every nonzero vector orthogonal to `∇ p x`. -/
def IsStrictlyQuasiConcaveAt {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → ⟪v, ∇ p x⟫_ℝ = 0 →
    v.ofLp ⬝ᵥ (Optimization.hessianMatrix p x *ᵥ v.ofLp) < 0

/-- Definitional expansion of `IsStrictlyQuasiConcaveAt`. -/
theorem isStrictlyQuasiConcaveAt_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsStrictlyQuasiConcaveAt p x =
      (∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → ⟪v, ∇ p x⟫_ℝ = 0 →
        v.ofLp ⬝ᵥ (Optimization.hessianMatrix p x *ᵥ v.ofLp) < 0) := by rfl

/-- Characterization of `IsStrictlyQuasiConcaveAt`. -/
@[simp, grind =]
theorem isStrictlyQuasiConcaveAt_iff {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsStrictlyQuasiConcaveAt p x ↔
      ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → ⟪v, ∇ p x⟫_ℝ = 0 →
        v.ofLp ⬝ᵥ (Optimization.hessianMatrix p x *ᵥ v.ofLp) < 0 := by rfl

/-- Hessian concavity implies nonpositivity of the Hessian quadratic form. -/
theorem IsHessianConcaveAt.dotProduct_hessianMatrix_nonpos {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : IsHessianConcaveAt p x) (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (Optimization.hessianMatrix p x *ᵥ v.ofLp) ≤ 0 := by
  have h0 := ((isHessianConcaveAt_iff p x).mp h).dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, neg_mulVec, dotProduct_neg] at h0
  linarith

/-- For $C^2$ functions at `x`, `IsHessianConcaveAt p x` is equivalent to nonpositivity of the
Hessian quadratic form. -/
theorem isHessianConcaveAt_iff_dotProduct_nonpos {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hp : ContDiffAt ℝ 2 p x) :
    IsHessianConcaveAt p x ↔
      ∀ v : EuclideanSpace ℝ (Fin n),
        v.ofLp ⬝ᵥ (Optimization.hessianMatrix p x *ᵥ v.ofLp) ≤ 0 := by
  refine ⟨fun h ↦ h.dotProduct_hessianMatrix_nonpos, fun h ↦ ?_⟩
  rw [isHessianConcaveAt_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Optimization.hessianMatrix_isSymm hp).neg) fun w ↦ ?_
  have hw := h (WithLp.toLp 2 w)
  simp only [star_trivial, neg_mulVec, dotProduct_neg]
  linarith

/-- Hessian strict concavity implies Hessian concavity. -/
theorem IsHessianStrictConcaveAt.isHessianConcaveAt {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : IsHessianStrictConcaveAt p x) : IsHessianConcaveAt p x :=
  (isHessianConcaveAt_iff p x).mpr ((isHessianStrictConcaveAt_iff p x).mp h).posSemidef

/-- Hessian strict concavity implies strict negativity of the Hessian quadratic form on nonzero
vectors. -/
theorem IsHessianStrictConcaveAt.dotProduct_hessianMatrix_neg {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {x v : EuclideanSpace ℝ (Fin n)}
    (h : IsHessianStrictConcaveAt p x) (hv : v ≠ 0) :
    v.ofLp ⬝ᵥ (Optimization.hessianMatrix p x *ᵥ v.ofLp) < 0 := by
  have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv (by ext i; exact congr_fun h0 i)
  have h0 := ((isHessianStrictConcaveAt_iff p x).mp h).dotProduct_mulVec_pos hv'
  simp only [star_trivial, neg_mulVec, dotProduct_neg] at h0
  linarith

/-- For $C^2$ functions at `x`, `IsHessianStrictConcaveAt p x` is equivalent to strict negativity
of the Hessian quadratic form on nonzero vectors. -/
theorem isHessianStrictConcaveAt_iff_dotProduct_neg {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hp : ContDiffAt ℝ 2 p x) :
    IsHessianStrictConcaveAt p x ↔
      ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
        v.ofLp ⬝ᵥ (Optimization.hessianMatrix p x *ᵥ v.ofLp) < 0 := by
  refine ⟨fun h _ hv ↦ h.dotProduct_hessianMatrix_neg hv, fun h ↦ ?_⟩
  rw [isHessianStrictConcaveAt_iff, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Optimization.hessianMatrix_isSymm hp).neg,
    fun w hw ↦ ?_⟩
  have hw' : WithLp.toLp 2 w ≠ 0 := fun h0 ↦ hw (by ext i; exact congr_arg (fun z ↦ z.ofLp i) h0)
  have hlt := h (WithLp.toLp 2 w) hw'
  simp only [star_trivial, neg_mulVec, dotProduct_neg]
  linarith

/-- Every Hessian-strictly-concave function at `x` is strictly quasi-concave at `x`. -/
theorem IsHessianStrictConcaveAt.isStrictlyQuasiConcaveAt {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : IsHessianStrictConcaveAt p x) : IsStrictlyQuasiConcaveAt p x :=
  (isStrictlyQuasiConcaveAt_iff p x).mpr fun _ hv _ ↦ h.dotProduct_hessianMatrix_neg hv

/-- Every boundary point `x₀ ∈ frontier C` at which a smooth description `p` is $C^2$ and strictly
quasi-concave is an exposed point of `C`: the unique supporting hyperplane at `x₀` intersects `C`
only at `x₀`. -/
theorem eq_of_inner_gradient_sub_eq_zero {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (hC_int : (interior C).Nonempty) (hp : IsSmoothDescription C p)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier C) (hp_c2 : ContDiffAt ℝ 2 p x₀)
    (hsqc : IsStrictlyQuasiConcaveAt p x₀) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C)
    (horth : ⟪∇ p x₀, y - x₀⟫_ℝ = 0) : y = x₀ := by
  by_contra hne
  set v := y - x₀
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hv_orth : ⟪v, ∇ p x₀⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hquad_neg : v.ofLp ⬝ᵥ (Optimization.hessianMatrix p x₀ *ᵥ v.ofLp) < 0 :=
    (isStrictlyQuasiConcaveAt_iff p x₀).mp hsqc v hv_ne hv_orth
  have hseg_front : ∀ θ ∈ Icc (0 : ℝ) 1, x₀ + θ • v ∈ frontier C := by
    intro θ hθ
    have hx₀_C : x₀ ∈ C := hC_closed.closure_subset hx₀.1
    have hmem_C : x₀ + θ • v ∈ C := by
      have heq : x₀ + θ • v = (1 - θ) • x₀ + θ • y := by
        simp only [v, smul_sub, sub_smul, one_smul]; abel
      rw [heq]; exact hC_conv hx₀_C hy (by linarith [hθ.2]) hθ.1 (by ring)
    refine ⟨subset_closure hmem_C, fun hint ↦ ?_⟩
    have hzero_θ : ⟪∇ p x₀, (x₀ + θ • v) - x₀⟫_ℝ = 0 := by
      rw [add_sub_cancel_left, inner_smul_right, horth, mul_zero]
    rcases supporting_sign_gradient_of_isSmoothDescription hC_conv hC_closed hC_int hp hx₀ with
      hneg | hpos
    · exact ((hneg _ hmem_C).2 hint).ne hzero_θ
    · exact ((hpos _ hmem_C).2 hint).ne' hzero_θ
  let q : ℝ := -(v.ofLp ⬝ᵥ (Optimization.hessianMatrix p x₀ *ᵥ v.ofLp))
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hε : 0 < q / (4 * ‖v‖ ^ 2) := div_pos hq_pos (by positivity)
  have hdiff1 : ∀ᶠ w in 𝓝 x₀, DifferentiableAt ℝ p w :=
    (hp_c2.eventually (by norm_num)).mono fun _ hw ↦ hw.differentiableAt (by norm_num)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ p) x₀ :=
    (hp_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have htay := second_order_taylor_bound hdiff1 hdiff2 hε
  have htend_line : Tendsto (fun θ : ℝ ↦ x₀ + θ • v) (𝓝 0) (𝓝 x₀) := by
    have hc1 : ContinuousAt (fun θ : ℝ ↦ x₀ + θ • v) 0 := by fun_prop
    simpa using hc1.tendsto
  have hev_θ : ∀ᶠ θ : ℝ in 𝓝 0,
      |p (x₀ + θ • v) - p x₀ - fderiv ℝ p x₀ (θ • v) -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ p) x₀ (θ • v) (θ • v)| ≤
          (q / (4 * ‖v‖ ^ 2)) * ‖θ • v‖ ^ 2 := by
    filter_upwards [htend_line.eventually htay] with θ hθ
    simpa [add_sub_cancel_left] using hθ
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_θ
  let θ := min (1 / 2 : ℝ) (δ / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hδ)
  have hθ_Icc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ_pos.le, (min_le_left _ _).trans (by norm_num)⟩
  have hθ_ball : dist θ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hbound := hball hθ_ball
  have hpθ : p (x₀ + θ • v) = 0 := hp.apply_eq_zero (hseg_front θ hθ_Icc)
  have hpx₀ : p x₀ = 0 := hp.apply_eq_zero hx₀
  have hf1 : fderiv ℝ p x₀ (θ • v) = 0 := by
    rw [map_smul, smul_eq_mul, ← inner_gradient_eq_fderiv, horth, mul_zero]
  have hf2 : fderiv ℝ (fderiv ℝ p) x₀ (θ • v) (θ • v) = -(θ ^ 2 * q) := by
    simp only [map_smul, smul_apply, smul_eq_mul,
      Optimization.fderiv_fderiv_eq_dotProduct_mulVec, q]
    ring
  have hnorm_θv : (q / (4 * ‖v‖ ^ 2)) * ‖θ • v‖ ^ 2 = (q / 4) * θ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    field_simp [hv2]
  rw [hpθ, hpx₀, hf1, hf2, hnorm_θv] at hbound
  have habs : |(1 / 2 : ℝ) * θ ^ 2 * q| ≤ (q / 4) * θ ^ 2 := by convert hbound using 2; ring
  have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ_pos
  nlinarith [(abs_le.mp habs).2]

/-- In dimension `2 ≤ n`, at any boundary point `x₀ ∈ frontier C` where `p` is $C^2$ and strictly
quasi-concave, `∇ p x₀` points strictly inward toward every interior point `c ∈ interior C`. -/
theorem inner_gradient_interior_sub_pos {n : ℕ} (hn : 2 ≤ n)
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_conv : Convex ℝ C) (hp : IsSmoothDescription C p)
    {x₀ c : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier C) (hc : c ∈ interior C)
    (hp_c2 : ContDiffAt ℝ 2 p x₀) (hsqc : IsStrictlyQuasiConcaveAt p x₀) :
    0 < ⟪∇ p x₀, c - x₀⟫_ℝ := by
  have hg_ne : ∇ p x₀ ≠ 0 := hp.gradient_ne_zero hx₀
  obtain ⟨i, hi⟩ : ∃ i : Fin n, (∇ p x₀).ofLp i ≠ 0 := by
    by_contra hall; push Not at hall; exact hg_ne (by ext j; exact hall j)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let j : Fin n := if i = i0 then i1 else i0
  have hij : i ≠ j := by
    dsimp [j]
    split_ifs with h
    · rw [h]; intro heq; exact absurd (congr_arg Fin.val heq) (by simp [i0, i1])
    · exact h
  let v : EuclideanSpace ℝ (Fin n) :=
    ((∇ p x₀).ofLp j) • EuclideanSpace.single i 1 -
      ((∇ p x₀).ofLp i) • EuclideanSpace.single j 1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hvj : v.ofLp j = 0 := by simp [hv0]
    have hsi : (EuclideanSpace.single i (1 : ℝ)).ofLp j = 0 := by
      simp [EuclideanSpace.single, hij.symm]
    have hsj : (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1 := by
      simp [EuclideanSpace.single]
    simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsi, hsj, mul_zero,
      mul_one, zero_sub, neg_eq_zero] at hvj
    exact hi hvj
  have hv_orth : ⟪v, ∇ p x₀⟫_ℝ = 0 := by
    simp only [v, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      EuclideanSpace.inner_single_left, one_mul]
    ring
  have hv_orth' : ⟪∇ p x₀, v⟫_ℝ = 0 := by rwa [real_inner_comm]
  obtain ⟨hK_conv, hK_nhds, hg₀, hg_iff⟩ := shifted_convex_gauge_props hC_conv hc hx₀
  obtain ⟨_, hlim1⟩ := radial_gauge_curve_slope hC_conv hp hc hx₀ v
  set K := (Homeomorph.addLeft c) ⁻¹' C
  set w₀ := x₀ - c
  set g := fun t : ℝ ↦ gauge K (w₀ + t • v)
  have hα_ne : ⟪∇ p x₀, w₀⟫_ℝ ≠ 0 := inner_gradient_sub_interior_ne_zero hC_conv hp hx₀ hc
  simp only [hv_orth', mul_zero, add_zero] at hlim1
  have hδ_slope : Tendsto (fun t : ℝ ↦ ((g t)⁻¹ - 1) / t) (𝓝[≠] 0) (𝓝 0) := by
    have hdiv := hlim1.div_const ⟪∇ p x₀, w₀⟫_ℝ
    have hrew : (fun t : ℝ ↦ (((g t)⁻¹ - 1) / t * ⟪∇ p x₀, w₀⟫_ℝ) / ⟪∇ p x₀, w₀⟫_ℝ) =
        fun t : ℝ ↦ ((g t)⁻¹ - 1) / t := by ext t; exact mul_div_cancel_right₀ _ hα_ne
    rwa [hrew, zero_div] at hdiv
  have hg_cont : Continuous g := (continuous_gauge hK_conv hK_nhds).comp (by fun_prop)
  have hg0 : g 0 = 1 := by simp [g, w₀, hg₀]
  have hg_tend0 : Tendsto g (𝓝 0) (𝓝 1) := hg0 ▸ hg_cont.continuousAt.tendsto
  have hg_slope0 : Tendsto (fun t : ℝ ↦ (g t - 1) / t) (𝓝[≠] 0) (𝓝 0) := by
    have hneg := ((hg_tend0.mono_left nhdsWithin_le_nhds).mul hδ_slope).neg
    simp only [mul_zero, neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (hg_tend0.eventually (lt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds]
      with t ht_ne ht_pos
    have ht_ne' : t ≠ 0 := ht_ne
    field_simp [ht_pos.ne', ht_ne']; ring
  have ha_K : Absorbent ℝ K := absorbent_nhds_zero hK_nhds
  have hg_ge_one : ∀ t : ℝ, 1 ≤ g t := by
    intro t₀
    by_contra hlt; push Not at hlt
    have ht₀_ne : t₀ ≠ 0 := by intro rfl; linarith
    have hconv_g : ∀ θ : ℝ, 0 < θ → θ < 1 → g (θ * t₀) ≤ 1 - θ * (1 - g t₀) := by
      intro θ hθ0 hθ1
      have heq_w : w₀ + (θ * t₀) • v = (1 - θ) • w₀ + θ • (w₀ + t₀ • v) := by
        simp only [smul_add, sub_smul, one_smul, smul_smul]; abel
      calc g (θ * t₀)
          = gauge K ((1 - θ) • w₀ + θ • (w₀ + t₀ • v)) := by simp [g, heq_w]
        _ ≤ gauge K ((1 - θ) • w₀) + gauge K (θ • (w₀ + t₀ • v)) := gauge_add_le hK_conv ha_K _ _
        _ = (1 - θ) * gauge K w₀ + θ * g t₀ := by
            rw [gauge_smul_of_nonneg (by linarith), gauge_smul_of_nonneg hθ0.le]
            simp [g, smul_eq_mul]
        _ = 1 - θ * (1 - g t₀) := by rw [hg₀]; ring
    let θseq : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1))
    let seq : ℕ → ℝ := fun m ↦ θseq m * t₀
    have hseq_ne : ∀ m, seq m ≠ 0 := fun m ↦ mul_ne_zero (by dsimp [θseq]; positivity) ht₀_ne
    have hθ_tend : Tendsto θseq atTop (𝓝 0) := by
      simpa [θseq, mul_zero] using
        (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq_tend : Tendsto seq atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa [seq, zero_mul] using hθ_tend.mul_const t₀,
        Filter.Eventually.of_forall hseq_ne⟩
    have hseq_lim : Tendsto (fun m ↦ |(g (seq m) - 1) / seq m|) atTop (𝓝 0) := by
      simpa [abs_zero] using (hg_slope0.comp hseq_tend).abs
    have hc_pos : 0 < (1 - g t₀) / |t₀| := div_pos (by linarith) (abs_pos.mpr ht₀_ne)
    have hge : ∀ m : ℕ, (1 - g t₀) / |t₀| ≤ |(g (seq m) - 1) / seq m| := fun m ↦ by
      have hθ0 : 0 < θseq m := by dsimp [θseq]; positivity
      have hθ1 : θseq m < 1 := by
        dsimp [θseq]
        have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have hle := hconv_g (θseq m) hθ0 hθ1
      have hneg_num : g (seq m) - 1 ≤ -(θseq m * (1 - g t₀)) := by dsimp [seq]; linarith
      have habs_num : θseq m * (1 - g t₀) ≤ |g (seq m) - 1| := by rw [le_abs]; right; linarith
      have habs_seq : |seq m| = θseq m * |t₀| := by dsimp [seq]; rw [abs_mul, abs_of_pos hθ0]
      rw [abs_div, habs_seq]
      calc (1 - g t₀) / |t₀|
          = (θseq m * (1 - g t₀)) / (θseq m * |t₀|) := by field_simp [hθ0.ne']
        _ ≤ |g (seq m) - 1| / (θseq m * |t₀|) := by gcongr
    linarith [ge_of_tendsto hseq_lim (Filter.Eventually.of_forall hge)]
  set y := fun t : ℝ ↦ c + (g t)⁻¹ • (w₀ + t • v)
  have hy_front : ∀ t : ℝ, y t ∈ frontier C := fun t ↦ by
    have hpos : 0 < g t := lt_of_lt_of_le zero_lt_one (hg_ge_one t)
    exact (hg_iff _).mp (by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le)]; exact inv_mul_cancel₀ hpos.ne')
  let q : ℝ := -(v.ofLp ⬝ᵥ (Optimization.hessianMatrix p x₀ *ᵥ v.ofLp))
  have hq_pos : 0 < q := by
    have hlt := (isStrictlyQuasiConcaveAt_iff p x₀).mp hsqc v hv_ne hv_orth
    dsimp [q]; linarith
  have hε : 0 < q / (8 * ‖v‖ ^ 2) := div_pos hq_pos (by positivity)
  have hdiff1 : ∀ᶠ w in 𝓝 x₀, DifferentiableAt ℝ p w :=
    (hp_c2.eventually (by norm_num)).mono fun _ hw ↦ hw.differentiableAt (by norm_num)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ p) x₀ :=
    (hp_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have htay := second_order_taylor_bound hdiff1 hdiff2 hε
  have hy_tend : Tendsto y (𝓝 0) (𝓝 x₀) := by
    have hy_cont : ContinuousAt y 0 := continuousAt_const.add
      ((hg_cont.continuousAt.inv₀ (by rw [hg0]; norm_num)).smul (by fun_prop))
    have hy0 : y 0 = x₀ := by simp [y, hg0, w₀]
    exact hy0 ▸ hy_cont.tendsto
  have hy_slope : Tendsto (fun t : ℝ ↦ t⁻¹ • (y t - x₀)) (𝓝[≠] 0) (𝓝 v) := by
    have hginv : Tendsto (fun t : ℝ ↦ (g t)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (hg_tend0.inv₀ one_ne_zero).mono_left nhdsWithin_le_nhds
    have hsum := (hδ_slope.smul_const w₀).add (hginv.smul_const v)
    rw [zero_smul, zero_add, one_smul] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht_ne
    have ht_ne' : t ≠ 0 := ht_ne
    have hy_sub : y t - x₀ = ((g t)⁻¹ - 1) • w₀ + ((g t)⁻¹ * t) • v := by
      simp only [y, w₀, smul_add, sub_smul, one_smul, smul_smul]; abel
    rw [hy_sub, smul_add, smul_smul, smul_smul, div_eq_inv_mul,
      show t⁻¹ * ((g t)⁻¹ * t) = (g t)⁻¹ by field_simp [ht_ne']]
  have hquad_lim : Tendsto (fun t : ℝ ↦
      fderiv ℝ (fderiv ℝ p) x₀ (t⁻¹ • (y t - x₀)) (t⁻¹ • (y t - x₀)))
      (𝓝[≠] 0) (𝓝 (-q)) := by
    have hbilin : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fderiv ℝ p) x₀ u u) := by fun_prop
    have hvq : fderiv ℝ (fderiv ℝ p) x₀ v v = -q := by
      simp [Optimization.fderiv_fderiv_eq_dotProduct_mulVec, q]
    rw [← hvq]; exact (hbilin.tendsto v).comp hy_slope
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (y t - x₀)‖ ^ 2) (𝓝[≠] 0) (𝓝 (‖v‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto v).comp hy_slope
  have hev_all : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      |p (y t) - p x₀ - fderiv ℝ p x₀ (y t - x₀) -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ p) x₀ (y t - x₀) (y t - x₀)| ≤
          (q / (8 * ‖v‖ ^ 2)) * ‖y t - x₀‖ ^ 2 ∧
      fderiv ℝ (fderiv ℝ p) x₀ (t⁻¹ • (y t - x₀)) (t⁻¹ • (y t - x₀)) < -(q / 2) ∧
      ‖t⁻¹ • (y t - x₀)‖ ^ 2 < 2 * ‖v‖ ^ 2 := by
    have hv2_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv_ne) 2
    filter_upwards [(hy_tend.eventually htay).filter_mono nhdsWithin_le_nhds,
      hquad_lim.eventually (Iio_mem_nhds (by linarith : -q < -(q / 2))),
      hnorm_lim.eventually (Iio_mem_nhds (by linarith : ‖v‖ ^ 2 < 2 * ‖v‖ ^ 2))]
      with t h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨t, ⟨ht_tay, ht_q, ht_n⟩, ht_ne⟩ := (hev_all.and self_mem_nhdsWithin).exists
  have ht_ne' : t ≠ 0 := ht_ne
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne'
  have hf1 : fderiv ℝ p x₀ (y t - x₀) = ((g t)⁻¹ - 1) * ⟪∇ p x₀, w₀⟫_ℝ := by
    have hy_sub : y t - x₀ = ((g t)⁻¹ - 1) • w₀ + ((g t)⁻¹ * t) • v := by
      simp only [y, w₀, smul_add, sub_smul, one_smul, smul_smul]; abel
    rw [← inner_gradient_eq_fderiv, hy_sub, inner_add_right, inner_smul_right,
      inner_smul_right, hv_orth', mul_zero, add_zero]
  have hf2 : fderiv ℝ (fderiv ℝ p) x₀ (y t - x₀) (y t - x₀) =
      t ^ 2 * fderiv ℝ (fderiv ℝ p) x₀ (t⁻¹ • (y t - x₀)) (t⁻¹ • (y t - x₀)) := by
    simp only [map_smul, smul_apply, smul_eq_mul]; field_simp [ht_ne']
  have hnorm_y : ‖y t - x₀‖ ^ 2 = t ^ 2 * ‖t⁻¹ • (y t - x₀)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [ht_ne']
  rw [hp.apply_eq_zero (hy_front t), hp.apply_eq_zero hx₀, hf1, hf2, hnorm_y] at ht_tay
  have hrhs_lt : (q / (8 * ‖v‖ ^ 2)) * (t ^ 2 * ‖t⁻¹ • (y t - x₀)‖ ^ 2) < (q / 4) * t ^ 2 := by
    have hv2_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv_ne) 2
    calc (q / (8 * ‖v‖ ^ 2)) * (t ^ 2 * ‖t⁻¹ • (y t - x₀)‖ ^ 2)
        < (q / (8 * ‖v‖ ^ 2)) * (t ^ 2 * (2 * ‖v‖ ^ 2)) := by gcongr
      _ = (q / 4) * t ^ 2 := by field_simp [hv2_pos.ne']; ring
  have hprod_pos : 0 < ((g t)⁻¹ - 1) * ⟪∇ p x₀, w₀⟫_ℝ := by nlinarith [(abs_le.mp ht_tay).2]
  have hδ_nonpos : (g t)⁻¹ - 1 ≤ 0 := by
    linarith [inv_le_one_of_one_le₀ (hg_ge_one t)]
  have hw₀_neg : ⟪∇ p x₀, w₀⟫_ℝ < 0 := by
    by_contra hge; push Not at hge
    linarith [mul_nonpos_of_nonpos_of_nonneg hδ_nonpos hge]
  rw [show c - x₀ = -w₀ by simp [w₀], inner_neg_right]
  linarith

/-- In dimension `2 ≤ n`, at any boundary point `x₀ ∈ frontier C` where `p` is $C^2$ and strictly
quasi-concave, `⟪∇ p x₀, y - x₀⟫_ℝ > 0` for every `y ∈ C` with `y ≠ x₀`. -/
theorem inner_gradient_sub_pos_of_ne {n : ℕ} (hn : 2 ≤ n)
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_int : (interior C).Nonempty)
    (hp : IsSmoothDescription C p) {x₀ y : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier C) (hp_c2 : ContDiffAt ℝ 2 p x₀)
    (hsqc : IsStrictlyQuasiConcaveAt p x₀) (hy : y ∈ C) (hne : y ≠ x₀) :
    0 < ⟪∇ p x₀, y - x₀⟫_ℝ := by
  obtain ⟨c, hc⟩ := hC_int
  have hc_pos := inner_gradient_interior_sub_pos hn hC_conv hp hx₀ hc hp_c2 hsqc
  rcases supporting_sign_gradient_of_isSmoothDescription hC_conv hC_closed ⟨c, hc⟩ hp hx₀ with
    hneg | hpos
  · linarith [(hneg c (interior_subset hc)).2 hc]
  · have hne_zero : ⟪∇ p x₀, y - x₀⟫_ℝ ≠ 0 := fun h0 ↦
      hne (eq_of_inner_gradient_sub_eq_zero hC_conv hC_closed ⟨c, hc⟩ hp hx₀ hp_c2 hsqc hy h0)
    exact lt_of_le_of_ne (hpos y hy).1 hne_zero.symm

/-- Every maximizer of a nonzero continuous linear functional on a set `C` lies on
`frontier C`. -/
theorem mem_frontier_of_isMaxOn_linear {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : f ≠ 0)
    {a : EuclideanSpace ℝ (Fin n)} (haC : a ∈ C) (ha_max : IsMaxOn f C a) :
    a ∈ frontier C := by
  refine ⟨subset_closure haC, fun ha_int ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin n), f u ≠ 0 := by
    by_contra hall; push Not at hall; exact hf (ContinuousLinearMap.ext hall)
  let w : EuclideanSpace ℝ (Fin n) := if 0 < f u then u else -u
  have hfw : 0 < f w := by
    dsimp [w]; split_ifs with h
    · exact h
    · rw [map_neg]; linarith [lt_of_le_of_ne (not_lt.mp h) hu]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ha_int)
  let ε : ℝ := r / (2 * (‖w‖ + 1))
  have hε : 0 < ε := by positivity
  have hmem : a + ε • w ∈ C := by
    refine interior_subset (hball ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    calc (r / (2 * (‖w‖ + 1))) * ‖w‖
        < (r / (2 * (‖w‖ + 1))) * (2 * (‖w‖ + 1)) := by gcongr; linarith [norm_nonneg w]
      _ = r := div_mul_cancel₀ r (by positivity)
  have hle : f (a + ε • w) ≤ f a := isMaxOn_iff.mp ha_max _ hmem
  rw [map_add, map_smul, smul_eq_mul] at hle
  nlinarith

private lemma gradient_linear_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ f x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f := by
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f x) = _
  rw [f.fderiv]

private lemma inner_gradient_linear {n : ℕ} (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : ⟪∇ f x, v⟫_ℝ = f v := by
  rw [gradient_linear_eq, InnerProductSpace.toDual_symm_apply]

/-- On a closed convex set `C` with nonempty interior and smooth description `p`, a boundary point
`x ∈ frontier C` has `∇ f x` parallel to `∇ p x` for a nonzero linear functional `f` if and only
if `x` is either a global maximizer or a global minimizer of `f` on `C`. -/
theorem frontier_parallel_gradient_iff_isMaxOn_or_isMinOn {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_int : (interior C).Nonempty)
    (hp : IsSmoothDescription C p) {f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : f ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier C) :
    (∃ lam : ℝ, ∇ f x = lam • ∇ p x) ↔ IsMaxOn f C x ∨ IsMinOn f C x := by
  obtain ⟨c, hc⟩ := hC_int
  have hgrad_ne : ∇ f x ≠ 0 := by
    intro h0; apply hf; ext v
    rw [zero_apply, ← inner_gradient_linear f x v, h0, inner_zero_left]
  refine ⟨fun ⟨lam, hlam⟩ ↦ ?_, fun hor ↦ ?_⟩
  · have hlam_ne : lam ≠ 0 := fun hl0 ↦ by rw [hl0, zero_smul] at hlam; exact hgrad_ne hlam
    have hdiff : ∀ y, f y - f x = lam * ⟪∇ p x, y - x⟫_ℝ := fun y ↦ by
      rw [← map_sub, ← inner_gradient_linear f x (y - x), hlam, inner_smul_left,
        RCLike.conj_to_real]
    rcases supporting_sign_gradient_of_isSmoothDescription hC_conv hC_closed ⟨c, hc⟩ hp hx with
      hneg | hpos
    · rcases lt_or_gt_of_ne hlam_ne with hl_neg | hl_pos
      · right; rw [isMinOn_iff]; intro y hy
        nlinarith [hdiff y, (hneg y hy).1]
      · left; rw [isMaxOn_iff]; intro y hy
        nlinarith [hdiff y, (hneg y hy).1]
    · rcases lt_or_gt_of_ne hlam_ne with hl_neg | hl_pos
      · left; rw [isMaxOn_iff]; intro y hy
        nlinarith [hdiff y, (hpos y hy).1]
      · right; rw [isMinOn_iff]; intro y hy
        nlinarith [hdiff y, (hpos y hy).1]
  · rcases hor with hmax | hmin
    · have hsupp : ∀ y ∈ C, ⟪∇ f x, y - x⟫_ℝ ≤ 0 := fun y hy ↦ by
        rw [inner_gradient_linear, map_sub]; linarith [isMaxOn_iff.mp hmax y hy]
      exact ⟨_, eq_smul_gradient_of_supporting_normal hC_conv hC_closed hp hx hc hsupp⟩
    · have hsupp : ∀ y ∈ C, ⟪-(∇ f x), y - x⟫_ℝ ≤ 0 := fun y hy ↦ by
        rw [inner_neg_left, inner_gradient_linear, map_sub]; linarith [isMinOn_iff.mp hmin y hy]
      have heq := eq_smul_gradient_of_supporting_normal hC_conv hC_closed hp hx hc hsupp
      exact ⟨-_, by rw [neg_smul, ← heq, neg_neg]⟩

/-- On a compact convex set `C` with nonempty interior and $C^2$ smooth description `p` that is
strictly quasi-concave on `frontier C`, every nonzero continuous linear functional `f` has a
unique maximizer on `C`. -/
theorem existsUnique_isMaxOn_linear {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_int : (interior C).Nonempty) (hp : IsSmoothDescription C p) (hp_c2 : ContDiff ℝ 2 p)
    (hsqc : ∀ x ∈ frontier C, IsStrictlyQuasiConcaveAt p x)
    {f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : f ≠ 0) :
    ∃! a, a ∈ C ∧ IsMaxOn f C a := by
  have hC_closed : IsClosed C := hC_cpt.isClosed
  obtain ⟨a, haC, ha_max⟩ :=
    hC_cpt.exists_isMaxOn (hC_int.mono interior_subset) f.continuous.continuousOn
  refine ⟨a, ⟨haC, ha_max⟩, fun a' ⟨ha'C, ha'_max⟩ ↦ ?_⟩
  have ha_fr : a ∈ frontier C := mem_frontier_of_isMaxOn_linear hf haC ha_max
  obtain ⟨lam, hlam⟩ := (frontier_parallel_gradient_iff_isMaxOn_or_isMinOn
    hC_conv hC_closed hC_int hp hf ha_fr).mpr (Or.inl ha_max)
  have hlam_ne : lam ≠ 0 := by
    intro hl0; rw [hl0, zero_smul] at hlam; apply hf; ext v
    rw [zero_apply, ← inner_gradient_linear f a v, hlam, inner_zero_left]
  have hfeq : f a' = f a :=
    le_antisymm (isMaxOn_iff.mp ha_max a' ha'C) (isMaxOn_iff.mp ha'_max a haC)
  have horth : ⟪∇ p a, a' - a⟫_ℝ = 0 := by
    have h0 : ⟪lam • ∇ p a, a' - a⟫_ℝ = 0 := by
      rw [← hlam, inner_gradient_linear, map_sub, hfeq, sub_self]
    rw [inner_smul_left, RCLike.conj_to_real] at h0
    exact (mul_eq_zero.mp h0).resolve_left hlam_ne
  exact eq_of_inner_gradient_sub_eq_zero hC_conv hC_closed hC_int hp ha_fr
    hp_c2.contDiffAt (hsqc a ha_fr) ha'C horth

/-- On a compact convex set `C` with nonempty interior and $C^2$ smooth description `p` that is
strictly quasi-concave on `frontier C`, every nonzero continuous linear functional `f` has a
unique minimizer on `C`. -/
theorem existsUnique_isMinOn_linear {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_int : (interior C).Nonempty) (hp : IsSmoothDescription C p) (hp_c2 : ContDiff ℝ 2 p)
    (hsqc : ∀ x ∈ frontier C, IsStrictlyQuasiConcaveAt p x)
    {f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : f ≠ 0) :
    ∃! b, b ∈ C ∧ IsMinOn f C b := by
  have hneg : (-f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ≠ 0 := neg_ne_zero.mpr hf
  obtain ⟨b, ⟨hbC, hb_max⟩, huniq⟩ :=
    existsUnique_isMaxOn_linear hC_cpt hC_conv hC_int hp hp_c2 hsqc hneg
  have hiff : ∀ y, IsMaxOn (⇑(-f)) C y ↔ IsMinOn f C y := fun y ↦ by
    simp [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter]
  exact ⟨b, ⟨hbC, (hiff b).mp hb_max⟩,
    fun b' ⟨hb'C, hb'_min⟩ ↦ huniq b' ⟨hb'C, (hiff b').mpr hb'_min⟩⟩

/-- The unique maximizer `a` and unique minimizer `b` of a nonzero linear functional `f` on `C`
are distinct boundary points and are the only points in `frontier C` where `∇ f` is a scalar
multiple of `∇ p`. -/
theorem frontier_parallel_gradient_eq_pair {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_int : (interior C).Nonempty) (hp : IsSmoothDescription C p) (hp_c2 : ContDiff ℝ 2 p)
    (hsqc : ∀ x ∈ frontier C, IsStrictlyQuasiConcaveAt p x)
    {f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : f ≠ 0)
    {a b : EuclideanSpace ℝ (Fin n)} (ha : a ∈ C ∧ IsMaxOn f C a) (hb : b ∈ C ∧ IsMinOn f C b) :
    a ∈ frontier C ∧ b ∈ frontier C ∧ a ≠ b ∧
      ∀ x ∈ frontier C, (∃ lam : ℝ, ∇ f x = lam • ∇ p x) ↔ x = a ∨ x = b := by
  have hC_closed : IsClosed C := hC_cpt.isClosed
  have ha_fr : a ∈ frontier C := mem_frontier_of_isMaxOn_linear hf ha.1 ha.2
  have hb_fr : b ∈ frontier C := by
    have hmax_neg : IsMaxOn (⇑(-f)) C b :=
      isMaxOn_iff.mpr fun y hy ↦ neg_le_neg (isMinOn_iff.mp hb.2 y hy)
    exact mem_frontier_of_isMaxOn_linear (neg_ne_zero.mpr hf) hb.1 hmax_neg
  have hab_ne : a ≠ b := by
    intro rfl
    obtain ⟨c, hc⟩ := hC_int
    have hc_not_fr : c ∉ frontier C := fun hfr ↦ hfr.2 hc
    have hfc_le : f c ≤ f a := isMaxOn_iff.mp ha.2 c (interior_subset hc)
    have hfa_le : f a ≤ f c := isMinOn_iff.mp hb.2 c (interior_subset hc)
    have hfc_max : IsMaxOn f C c := isMaxOn_iff.mpr fun y hy ↦
      (isMaxOn_iff.mp ha.2 y hy).trans_eq (le_antisymm hfa_le hfc_le)
    exact hc_not_fr (mem_frontier_of_isMaxOn_linear hf (interior_subset hc) hfc_max)
  obtain ⟨a₀, _, ha_uniq⟩ := existsUnique_isMaxOn_linear hC_cpt hC_conv hC_int hp hp_c2 hsqc hf
  obtain ⟨b₀, _, hb_uniq⟩ := existsUnique_isMinOn_linear hC_cpt hC_conv hC_int hp hp_c2 hsqc hf
  have ha_eq : a = a₀ := ha_uniq a ha
  have hb_eq : b = b₀ := hb_uniq b hb
  refine ⟨ha_fr, hb_fr, hab_ne, fun x hx ↦ ?_⟩
  rw [frontier_parallel_gradient_iff_isMaxOn_or_isMinOn hC_conv hC_closed hC_int hp hf hx]
  have hxC : x ∈ C := hC_closed.closure_subset hx.1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hmax | hmin
    · left; rw [ha_eq]; exact ha_uniq x ⟨hxC, hmax⟩
    · right; rw [hb_eq]; exact hb_uniq x ⟨hxC, hmin⟩
  · rcases h with rfl | rfl
    · exact Or.inl ha.2
    · exact Or.inr hb.2

/-! ### 3. Homotopies of Smooth Descriptions and Regularity -/

/-- A homotopy of smooth descriptions for a family `(C t)_{t ∈ [0, 1]}` is a $C^1$ function
`(t, x) ↦ p t x` on `[0, 1] × ℝ^n` such that `p t` is a smooth description of `C t` for every
`t ∈ [0, 1]`. -/
def IsSmoothDescriptionHomotopy {n : ℕ} (C : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry p) (Icc 0 1 ×ˢ univ) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothDescription (C t) (p t)

/-- Definitional expansion of `IsSmoothDescriptionHomotopy`. -/
theorem isSmoothDescriptionHomotopy_def {n : ℕ} (C : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSmoothDescriptionHomotopy C p =
      (ContDiffOn ℝ 1 (Function.uncurry p) (Icc 0 1 ×ˢ univ) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothDescription (C t) (p t)) := by rfl

/-- Characterization of `IsSmoothDescriptionHomotopy`. -/
@[simp, grind =]
theorem isSmoothDescriptionHomotopy_iff {n : ℕ} (C : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSmoothDescriptionHomotopy C p ↔
      ContDiffOn ℝ 1 (Function.uncurry p) (Icc 0 1 ×ˢ univ) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothDescription (C t) (p t) := by rfl

/-- A homotopy `p` of smooth descriptions is regular if no $C^1$ zero curve of `p` starting on
`frontier (C tStar)` can leave `frontier (C t)`. -/
def IsRegularHomotopy {n : ℕ} (C : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsSmoothDescriptionHomotopy C p ∧
    ∀ tStar ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ a : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 a (Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1) →
      a tStar ∈ frontier (C tStar) →
      (∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1, p t (a t) = 0) →
      ∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1, a t ∈ frontier (C t)

/-- Definitional expansion of `IsRegularHomotopy`. -/
theorem isRegularHomotopy_def {n : ℕ} (C : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRegularHomotopy C p =
      (IsSmoothDescriptionHomotopy C p ∧
        ∀ tStar ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ a : ℝ → EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ 1 a (Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1) →
          a tStar ∈ frontier (C tStar) →
          (∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1, p t (a t) = 0) →
          ∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1, a t ∈ frontier (C t)) := by rfl

/-- Characterization of `IsRegularHomotopy`. -/
@[simp, grind =]
theorem isRegularHomotopy_iff {n : ℕ} (C : ℝ → Set (EuclideanSpace ℝ (Fin n)))
    (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRegularHomotopy C p ↔
      IsSmoothDescriptionHomotopy C p ∧
        ∀ tStar ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ a : ℝ → EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ 1 a (Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1) →
          a tStar ∈ frontier (C tStar) →
          (∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1, p t (a t) = 0) →
          ∀ t ∈ Icc (tStar - ε) (tStar + ε) ∩ Icc 0 1, a t ∈ frontier (C t) := by rfl

/-- Extract `IsSmoothDescriptionHomotopy C p` from `IsRegularHomotopy C p`. -/
theorem IsRegularHomotopy.isSmoothDescriptionHomotopy {n : ℕ}
    {C : ℝ → Set (EuclideanSpace ℝ (Fin n))} {p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsRegularHomotopy C p) : IsSmoothDescriptionHomotopy C p := h.1

/-! ### 4. Stationary Points, Minor Determinants, and the Homotopy ODE System -/

/-- A point `x` is a stationary point of the equality-constrained problem `max {f x | p x = 0}`
if `p x = 0` and `∇ f x = lam • ∇ p x` for some Lagrange multiplier `lam : ℝ`. -/
def IsStationaryPoint {n : ℕ} (f p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  p x = 0 ∧ ∃ lam : ℝ, ∇ f x = lam • ∇ p x

/-- Definitional expansion of `IsStationaryPoint`. -/
theorem isStationaryPoint_def {n : ℕ} (f p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPoint f p x = (p x = 0 ∧ ∃ lam : ℝ, ∇ f x = lam • ∇ p x) := by rfl

/-- Characterization of `IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff {n : ℕ} (f p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPoint f p x ↔ p x = 0 ∧ ∃ lam : ℝ, ∇ f x = lam • ∇ p x := by rfl

/-- Every maximizer of a nonzero linear functional `f` on a closed convex set `C` with nonempty
interior and smooth description `p` is a stationary point of `f` and `p`. -/
theorem isStationaryPoint_of_isMaxOn_linear {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (hC_int : (interior C).Nonempty) (hp : IsSmoothDescription C p)
    {f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : f ≠ 0)
    {a : EuclideanSpace ℝ (Fin n)} (haC : a ∈ C) (ha_max : IsMaxOn f C a) :
    IsStationaryPoint f p a := by
  have ha_fr := mem_frontier_of_isMaxOn_linear hf haC ha_max
  exact (isStationaryPoint_iff f p a).mpr ⟨hp.apply_eq_zero ha_fr,
    (frontier_parallel_gradient_iff_isMaxOn_or_isMinOn hC_conv hC_closed hC_int hp hf ha_fr).mpr
      (Or.inl ha_max)⟩

/-- Coordinatewise `2 × 2` minor characterization of collinearity for nonzero vectors `v, w`
when `v k ≠ 0`. -/
theorem minor_det_vec_iff {n : ℕ} {v w : Fin n → ℝ} {k : Fin n}
    (hw : w ≠ 0) (hvk : v k ≠ 0) :
    (∃ lam : ℝ, v = lam • w) ↔ ∀ i : Fin n, v k * w i - v i * w k = 0 := by
  refine ⟨fun ⟨lam, hlam⟩ i ↦ by subst hlam; simp [Pi.smul_apply]; ring, fun hminor ↦ ?_⟩
  have hwk : w k ≠ 0 := by
    intro hwk0; apply hw; ext i
    have hi := hminor i; rw [hwk0, mul_zero, sub_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left hvk
  refine ⟨v k / w k, ?_⟩
  ext i
  have hi := sub_eq_zero.mp (hminor i)
  simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hwk]; linarith

/-- Two nonzero vectors `v, w : EuclideanSpace ℝ (Fin n)` with `v.ofLp k ≠ 0` satisfy
`v = lam • w` for some `lam : ℝ` if and only if `v_k w_i - v_i w_k = 0` for all `i`. -/
theorem minor_det_iff {n : ℕ} {v w : EuclideanSpace ℝ (Fin n)} {k : Fin n}
    (hw : w ≠ 0) (hvk : v.ofLp k ≠ 0) :
    (∃ lam : ℝ, v = lam • w) ↔ ∀ i : Fin n, v.ofLp k * w.ofLp i - v.ofLp i * w.ofLp k = 0 := by
  have hw' : w.ofLp ≠ 0 := fun h0 ↦ hw (by ext i; exact congr_fun h0 i)
  rw [← minor_det_vec_iff hw' hvk]
  exact ⟨fun ⟨lam, h⟩ ↦ ⟨lam, by ext i; exact congr_arg (fun z ↦ z.ofLp i) h⟩,
    fun ⟨lam, h⟩ ↦ ⟨lam, by ext i; exact congr_fun h i⟩⟩

/-- Off-diagonal (`i ≠ k`) version of `minor_det_iff`. -/
theorem minor_det_iff_ne {n : ℕ} {v w : EuclideanSpace ℝ (Fin n)} {k : Fin n}
    (hw : w ≠ 0) (hvk : v.ofLp k ≠ 0) :
    (∃ lam : ℝ, v = lam • w) ↔
      ∀ i : Fin n, i ≠ k → v.ofLp k * w.ofLp i - v.ofLp i * w.ofLp k = 0 := by
  rw [minor_det_iff hw hvk]
  exact ⟨fun h i _ ↦ h i, fun h i ↦ by by_cases hik : i = k <;> [simp [hik]; exact h i hik]⟩

/-- The `2 × 2` gradient minor `Q_{k, i}(x) = ∂_k f(x) ∂_i p(x) - ∂_i f(x) ∂_k p(x)` measuring
collinearity of `∇ f x` and `∇ p x`. -/
noncomputable def parallelQ {n : ℕ} (k i : Fin n)
    (f p : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∇ f x).ofLp k * (∇ p x).ofLp i - (∇ f x).ofLp i * (∇ p x).ofLp k

/-- Definitional expansion of `parallelQ`. -/
theorem parallelQ_def {n : ℕ} (k i : Fin n) (f p : EuclideanSpace ℝ (Fin n) → ℝ) :
    parallelQ k i f p = fun x ↦
      (∇ f x).ofLp k * (∇ p x).ofLp i - (∇ f x).ofLp i * (∇ p x).ofLp k := by rfl

/-- Pointwise evaluation of `parallelQ`. -/
@[simp, grind =]
theorem parallelQ_apply {n : ℕ} (k i : Fin n) (f p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    parallelQ k i f p x =
      (∇ f x).ofLp k * (∇ p x).ofLp i - (∇ f x).ofLp i * (∇ p x).ofLp k := by rfl

/-- For `i = k`, `parallelQ k k f p x` vanishes identically. -/
theorem parallelQ_self {n : ℕ} (k : Fin n) (f p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : parallelQ k k f p x = 0 := by simp [parallelQ_apply]

/-- Equivalent characterization of `IsStationaryPoint` via `parallelQ` when `(∇ f x).ofLp k ≠ 0`
and `∇ p x ≠ 0`. -/
theorem isStationaryPoint_iff_parallelQ {n : ℕ} {k : Fin n}
    {f p : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hfk : (∇ f x).ofLp k ≠ 0) (hp : ∇ p x ≠ 0) :
    IsStationaryPoint f p x ↔ p x = 0 ∧ ∀ i : Fin n, i ≠ k → parallelQ k i f p x = 0 := by
  rw [isStationaryPoint_iff, minor_det_iff_ne hp hfk]; simp only [parallelQ_apply]

/-- Coefficient matrix `K(x, t)` of the stationary-point differential equation: row `0` is
`(∇ (p t) x)ᵀ` and rows `1, ..., n - 1` are `(∇ (parallelQ k i (f t) (p t)) x)ᵀ` for `i ≠ k` in
increasing order. -/
noncomputable def homotopyMatrix {n : ℕ} (k : Fin n)
    (f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if _ : r.val = 0 then
      (∇ (p t) x).ofLp c
    else if hrk : r.val ≤ k.val then
      (∇ (parallelQ k ⟨r.val - 1, by omega⟩ (f t) (p t)) x).ofLp c
    else
      (∇ (parallelQ k r (f t) (p t)) x).ofLp c

/-- Definitional expansion of `homotopyMatrix`. -/
theorem homotopyMatrix_def {n : ℕ} (k : Fin n)
    (f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    homotopyMatrix k f p x t = Matrix.of fun r c ↦
      if _ : r.val = 0 then
        (∇ (p t) x).ofLp c
      else if hrk : r.val ≤ k.val then
        (∇ (parallelQ k ⟨r.val - 1, by omega⟩ (f t) (p t)) x).ofLp c
      else
        (∇ (parallelQ k r (f t) (p t)) x).ofLp c := by rfl

/-- Entrywise evaluation of `homotopyMatrix`. -/
@[simp, grind =]
theorem homotopyMatrix_apply {n : ℕ} (k : Fin n)
    (f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (r c : Fin n) :
    homotopyMatrix k f p x t r c =
      if _ : r.val = 0 then
        (∇ (p t) x).ofLp c
      else if hrk : r.val ≤ k.val then
        (∇ (parallelQ k ⟨r.val - 1, by omega⟩ (f t) (p t)) x).ofLp c
      else
        (∇ (parallelQ k r (f t) (p t)) x).ofLp c := by rfl

/-- Inhomogeneity vector `m(x, t)` of the stationary-point differential equation using
`derivWithin · (Set.Icc 0 1) t` so boundary times `t = 0, 1` avoid exterior junk derivatives. -/
noncomputable def homotopyRhs {n : ℕ} (k : Fin n)
    (f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Fin n → ℝ :=
  fun r ↦
    if _ : r.val = 0 then
      derivWithin (fun s ↦ p s x) (Icc 0 1) t
    else if hrk : r.val ≤ k.val then
      derivWithin (fun s ↦ parallelQ k ⟨r.val - 1, by omega⟩ (f s) (p s) x) (Icc 0 1) t
    else
      derivWithin (fun s ↦ parallelQ k r (f s) (p s) x) (Icc 0 1) t

/-- Definitional expansion of `homotopyRhs`. -/
theorem homotopyRhs_def {n : ℕ} (k : Fin n)
    (f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    homotopyRhs k f p x t = fun r ↦
      if _ : r.val = 0 then
        derivWithin (fun s ↦ p s x) (Icc 0 1) t
      else if hrk : r.val ≤ k.val then
        derivWithin (fun s ↦ parallelQ k ⟨r.val - 1, by omega⟩ (f s) (p s) x) (Icc 0 1) t
      else
        derivWithin (fun s ↦ parallelQ k r (f s) (p s) x) (Icc 0 1) t := by rfl

/-- Entrywise evaluation of `homotopyRhs`. -/
@[simp, grind =]
theorem homotopyRhs_apply {n : ℕ} (k : Fin n)
    (f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (r : Fin n) :
    homotopyRhs k f p x t r =
      if _ : r.val = 0 then
        derivWithin (fun s ↦ p s x) (Icc 0 1) t
      else if hrk : r.val ≤ k.val then
        derivWithin (fun s ↦ parallelQ k ⟨r.val - 1, by omega⟩ (f s) (p s) x) (Icc 0 1) t
      else
        derivWithin (fun s ↦ parallelQ k r (f s) (p s) x) (Icc 0 1) t := by rfl

/-- Specialization of `homotopyMatrix` to a time-independent continuous linear objective `f`. -/
noncomputable def linearHomotopyMatrix {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  homotopyMatrix k (fun _ ↦ f) p x t

/-- Definitional expansion of `linearHomotopyMatrix`. -/
theorem linearHomotopyMatrix_def {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    linearHomotopyMatrix k f p x t = homotopyMatrix k (fun _ ↦ f) p x t := by rfl

/-- Entrywise reduction of `linearHomotopyMatrix` to `homotopyMatrix`. -/
@[simp, grind =]
theorem linearHomotopyMatrix_apply {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (r c : Fin n) :
    linearHomotopyMatrix k f p x t r c = homotopyMatrix k (fun _ ↦ f) p x t r c := by rfl

/-- Specialization of `homotopyRhs` to a time-independent continuous linear objective `f`. -/
noncomputable def linearHomotopyRhs {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Fin n → ℝ :=
  homotopyRhs k (fun _ ↦ f) p x t

/-- Definitional expansion of `linearHomotopyRhs`. -/
theorem linearHomotopyRhs_def {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    linearHomotopyRhs k f p x t = homotopyRhs k (fun _ ↦ f) p x t := by rfl

/-- Entrywise reduction of `linearHomotopyRhs` to `homotopyRhs`. -/
@[simp, grind =]
theorem linearHomotopyRhs_apply {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (r : Fin n) :
    linearHomotopyRhs k f p x t r = homotopyRhs k (fun _ ↦ f) p x t r := by rfl

/-- Whenever `g : ℝ → ℝ` is differentiable at `t ∈ Set.Icc 0 1`, `derivWithin g (Set.Icc 0 1) t`
coincides with the ambient derivative `deriv g t`. -/
theorem derivWithin_Icc_zero_one_eq_deriv {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hg : DifferentiableAt ℝ g t) : derivWithin g (Icc 0 1) t = deriv g t :=
  hg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Row-by-row characterization of `(homotopyMatrix k f p x t *ᵥ v.ofLp) + w = 0`. -/
theorem homotopyMatrix_mulVec_add_eq_zero_iff {n : ℕ} (k : Fin n)
    (f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (t : ℝ) (w : Fin n → ℝ) :
    homotopyMatrix k f p x t *ᵥ v.ofLp + w = 0 ↔
      ⟪∇ (p t) x, v⟫_ℝ + w ⟨0, k.pos⟩ = 0 ∧
        ∀ i : Fin n, i ≠ k →
          ⟪∇ (parallelQ k i (f t) (p t)) x, v⟫_ℝ +
            w (if hik : i.val < k.val then ⟨i.val + 1, by omega⟩ else i) = 0 := by
  have hdot : ∀ u : EuclideanSpace ℝ (Fin n), u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := fun u ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  refine ⟨fun h ↦ ⟨?_, fun i hik ↦ ?_⟩, fun ⟨h0, hrest⟩ ↦ ?_⟩
  · have hr0 := congr_fun h ⟨0, k.pos⟩
    simpa only [Pi.add_apply, Pi.zero_apply, mulVec, homotopyMatrix_apply, dite_true, hdot]
      using hr0
  · by_cases hlt : i.val < k.val
    · let r : Fin n := ⟨i.val + 1, by omega⟩
      have hr := congr_fun h r
      have hr0 : r.val ≠ 0 := by simp [r]
      have hrk : r.val ≤ k.val := by simp [r]; omega
      have hidx : (⟨r.val - 1, by omega⟩ : Fin n) = i := by ext; simp [r]
      simp only [hlt, dite_true]
      simpa only [Pi.add_apply, Pi.zero_apply, mulVec, homotopyMatrix_apply, hr0, dite_false,
        hrk, dite_true, hidx, hdot] using hr
    · have hklt : k.val < i.val := by
        have hne_val : i.val ≠ k.val := fun hv ↦ hik (Fin.ext hv)
        omega
      have hr := congr_fun h i
      have hi0 : i.val ≠ 0 := by omega
      have hik_le : ¬ i.val ≤ k.val := by omega
      simp only [hlt, dite_false]
      simpa only [Pi.add_apply, Pi.zero_apply, mulVec, homotopyMatrix_apply, hi0, dite_false,
        hik_le, hdot] using hr
  · ext r
    simp only [Pi.add_apply, Pi.zero_apply, mulVec]
    by_cases hr0 : r.val = 0
    · have hreq : r = ⟨0, k.pos⟩ := Fin.ext hr0
      subst hreq
      simpa only [homotopyMatrix_apply, dite_true, hdot] using h0
    · by_cases hrk : r.val ≤ k.val
      · let i : Fin n := ⟨r.val - 1, by omega⟩
        have hilt : i.val < k.val := by simp [i]; omega
        have hik : i ≠ k := fun heq ↦ by have := congr_arg Fin.val heq; simp [i] at this; omega
        have hri : (if h : i.val < k.val then (⟨i.val + 1, by omega⟩ : Fin n) else i) = r := by
          simp only [hilt, dite_true]; ext; simp [i]; omega
        have hi_eq := hrest i hik; rw [hri] at hi_eq
        simpa only [homotopyMatrix_apply, hr0, dite_false, hrk, dite_true, hdot] using hi_eq
      · have hklt : k.val < r.val := by omega
        have hr_ne_k : r ≠ k := fun heq ↦ by subst heq; omega
        have hnlt : ¬ r.val < k.val := by omega
        have hr_eq := hrest r hr_ne_k; simp only [hnlt, dite_false] at hr_eq
        simpa only [homotopyMatrix_apply, hr0, dite_false, hrk, hdot] using hr_eq

/-- Nullspace characterization of `homotopyMatrix k f p x t`. -/
theorem homotopyMatrix_mulVec_eq_zero_iff {n : ℕ} (k : Fin n)
    (f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    homotopyMatrix k f p x t *ᵥ v.ofLp = 0 ↔
      ⟪∇ (p t) x, v⟫_ℝ = 0 ∧
        ∀ i : Fin n, i ≠ k → ⟪∇ (parallelQ k i (f t) (p t)) x, v⟫_ℝ = 0 := by
  simpa using homotopyMatrix_mulVec_add_eq_zero_iff k f p x v t 0

private lemma fderivWithin_uncurry_partials {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n)) :
    let S := Icc (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))
    let L := fderivWithin ℝ (Function.uncurry g) S (t, x)
    HasFDerivWithinAt (Function.uncurry g) L S (t, x) ∧
      derivWithin (fun s ↦ g s x) (Icc 0 1) t = L (1, 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin n), ⟪∇ (g t) x, v⟫_ℝ = L (0, v) := by
  intro S L
  have hmem : (t, x) ∈ S := ⟨ht, mem_univ x⟩
  have hfd : HasFDerivWithinAt (Function.uncurry g) L S (t, x) :=
    ((hg (t, x) hmem).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have ht_deriv : HasDerivWithinAt (fun s : ℝ ↦ g s x) (L (1, 0)) (Icc 0 1) t := by
    have hp : HasFDerivWithinAt (fun s : ℝ ↦ (s, x))
        (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin n))) (Icc 0 1) t :=
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)).hasFDerivWithinAt
    have hmt : MapsTo (fun s : ℝ ↦ (s, x)) (Icc 0 1) S := fun s hs ↦ ⟨hs, mem_univ x⟩
    have hcomp := (hfd.comp t hp hmt).hasDerivWithinAt
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hcomp
    exact hcomp
  have hx_fd : HasFDerivAt (g t)
      (L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) x := by
    have hinr : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) univ x :=
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
    have hmt : MapsTo (fun y : EuclideanSpace ℝ (Fin n) ↦ (t, y)) univ S :=
      fun y _ ↦ ⟨ht, mem_univ y⟩
    exact hasFDerivWithinAt_univ.mp (hfd.comp x hinr hmt)
  refine ⟨hfd, ht_deriv.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), fun v ↦ ?_⟩
  rw [inner_gradient_eq_fderiv, hx_fd.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

/-- If `Function.uncurry h` is $C^{m+1}$ on `Set.Icc 0 1 ×ˢ Set.univ`, then each spatial gradient
coordinate `(t, x) ↦ (∇ (h t) x).ofLp j` is $C^m$ on `Set.Icc 0 1 ×ˢ Set.univ`. -/
theorem contDiffOn_uncurry_gradient_coord {n : ℕ} {m : ℕ∞}
    {h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiffOn ℝ (m + 1) (Function.uncurry h) (Icc (0 : ℝ) 1 ×ˢ univ)) (j : Fin n) :
    ContDiffOn ℝ m (Function.uncurry fun t x ↦ (∇ (h t) x).ofLp j) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  let S := Icc (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))
  have hS_ud : UniqueDiffOn ℝ S :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one) uniqueDiffOn_univ
  have hfd_c : ContDiffOn ℝ m (fderivWithin ℝ (Function.uncurry h) S) S :=
    hh.fderivWithin hS_ud (m := m) le_rfl
  let ev := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))
  have hcomp : ContDiffOn ℝ m (fun tx ↦ ev (fderivWithin ℝ (Function.uncurry h) S tx)) S :=
    ev.contDiff.comp_contDiffOn hfd_c
  refine hcomp.congr fun ⟨t, x⟩ htx ↦ ?_
  have hh1 : ContDiffOn ℝ 1 (Function.uncurry h) S := hh.of_le (by exact_mod_cast le_add_self)
  obtain ⟨_, _, hgrad⟩ := fderivWithin_uncurry_partials hh1 htx.1 x
  have hsingle := hgrad (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right, one_mul] at hsingle
  exact hsingle

/-- If `Function.uncurry h` is $C^{m+1}$ on `Set.Icc 0 1 ×ˢ Set.univ`, then the time derivative
`(t, x) ↦ derivWithin (fun s ↦ h s x) (Set.Icc 0 1) t` is $C^m$ on `Set.Icc 0 1 ×ˢ Set.univ`. -/
theorem contDiffOn_uncurry_derivWithin_time {n : ℕ} {m : ℕ∞}
    {h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiffOn ℝ (m + 1) (Function.uncurry h) (Icc (0 : ℝ) 1 ×ˢ univ)) :
    ContDiffOn ℝ m (Function.uncurry fun t x ↦ derivWithin (fun s ↦ h s x) (Icc 0 1) t)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  let S := Icc (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))
  have hS_ud : UniqueDiffOn ℝ S :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one) uniqueDiffOn_univ
  have hfd_c : ContDiffOn ℝ m (fderivWithin ℝ (Function.uncurry h) S) S :=
    hh.fderivWithin hS_ud (m := m) le_rfl
  let ev := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
  have hcomp : ContDiffOn ℝ m (fun tx ↦ ev (fderivWithin ℝ (Function.uncurry h) S tx)) S :=
    ev.contDiff.comp_contDiffOn hfd_c
  refine hcomp.congr fun ⟨t, x⟩ htx ↦ ?_
  have hh1 : ContDiffOn ℝ 1 (Function.uncurry h) S := hh.of_le (by exact_mod_cast le_add_self)
  exact (fderivWithin_uncurry_partials hh1 htx.1 x).2.1

/-- Chain rule along a $C^1$ curve `a` on `J ⊆ Set.Icc 0 1` for a time-varying function `g` with
`Function.uncurry g` $C^1$ on `Set.Icc 0 1 ×ˢ Set.univ`. -/
theorem hasDerivWithinAt_along_curve {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ univ))
    {J : Set ℝ} (hJ_sub : J ⊆ Icc 0 1)
    {a : ℝ → EuclideanSpace ℝ (Fin n)} (ha : ContDiffOn ℝ 1 a J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ g s (a s))
      (⟪∇ (g t) (a t), derivWithin a J t⟫_ℝ + derivWithin (fun s ↦ g s (a t)) (Icc 0 1) t)
      J t := by
  obtain ⟨hfd, ht_d, hx_g⟩ := fderivWithin_uncurry_partials hg (hJ_sub ht) (a t)
  have ha_fd : HasFDerivWithinAt a
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (derivWithin a J t)) J t :=
    (((ha t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt).hasFDerivWithinAt
  have hpair : HasFDerivWithinAt (fun s : ℝ ↦ (s, a s))
      ((ContinuousLinearMap.id ℝ ℝ).prod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (derivWithin a J t))) J t :=
    (hasFDerivWithinAt_id t J).prodMk ha_fd
  have hmt : MapsTo (fun s : ℝ ↦ (s, a s)) J (Icc 0 1 ×ˢ univ) :=
    fun s hs ↦ ⟨hJ_sub hs, mem_univ _⟩
  have hcomp := (hfd.comp t hpair hmt).hasDerivWithinAt
  have hval : (fderivWithin ℝ (Function.uncurry g) (Icc 0 1 ×ˢ univ) (t, a t)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (derivWithin a J t))) 1 =
      ⟪∇ (g t) (a t), derivWithin a J t⟫_ℝ + derivWithin (fun s ↦ g s (a t)) (Icc 0 1) t := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul]
    have hsplit : ((1 : ℝ), derivWithin a J t) = (0, derivWithin a J t) + (1, 0) := by
      ext <;> simp
    rw [hsplit, map_add, ← ht_d, ← hx_g (derivWithin a J t)]
  exact hval ▸ hcomp

private lemma const_on_convex_of_hasDerivWithinAt_zero {J : Set ℝ} (hJ_conv : Convex ℝ J)
    {φ : ℝ → ℝ} (hderiv : ∀ t ∈ J, HasDerivWithinAt φ 0 J t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) : φ t = φ t₀ := by
  have huIcc : uIcc t₀ t ⊆ J := hJ_conv.ordConnected.uIcc_subset ht₀ ht
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · have hIcc : Icc t₀ t ⊆ J := by rwa [uIcc_of_le hlt.le] at huIcc
    have hcont : ContinuousOn φ (Icc t₀ t) :=
      fun s hs ↦ (hderiv s (hIcc hs)).continuousWithinAt.mono hIcc
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hlt hcont fun s hs ↦
      ((hderiv s (hIcc (Ioo_subset_Icc_self hs))).mono hIcc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
  · rfl
  · have hIcc : Icc t t₀ ⊆ J := by rwa [uIcc_of_ge hgt.le] at huIcc
    have hcont : ContinuousOn φ (Icc t t₀) :=
      fun s hs ↦ (hderiv s (hIcc hs)).continuousWithinAt.mono hIcc
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hgt hcont fun s hs ↦
      ((hderiv s (hIcc (Ioo_subset_Icc_self hs))).mono hIcc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hgt.ne')]

/-- Any $C^1$ path `a` on a convex subinterval `J ⊆ Set.Icc 0 1` solving the homotopy differential
equation `K(a t, t) a'(t) + m(a t, t) = 0` from a stationary initial point `a t₀` remains a
stationary point for all `t ∈ J`. -/
theorem isStationaryPoint_of_homotopy_ode {n : ℕ} {k : Fin n}
    {f p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ContDiffOn ℝ 2 (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hp_c2 : ContDiffOn ℝ 2 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ))
    {J : Set ℝ} (hJ_sub : J ⊆ Icc 0 1) (hJ_conv : Convex ℝ J)
    {a : ℝ → EuclideanSpace ℝ (Fin n)} (ha_c1 : ContDiffOn ℝ 1 a J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (ha₀ : IsStationaryPoint (f t₀) (p t₀) (a t₀))
    (hfk : ∀ t ∈ J, (∇ (f t) (a t)).ofLp k ≠ 0)
    (hp_grad : ∀ t ∈ J, ∇ (p t) (a t) ≠ 0)
    (hode : ∀ t ∈ J,
      homotopyMatrix k f p (a t) t *ᵥ (derivWithin a J t).ofLp +
        homotopyRhs k f p (a t) t = 0) :
    ∀ t ∈ J, IsStationaryPoint (f t) (p t) (a t) := by
  intro t ht
  by_cases hJ_nt : J.Nontrivial
  · have hp_c1 : ContDiffOn ℝ 1 (Function.uncurry p) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      hp_c2.of_le (by norm_num)
    have hQ_c1 : ∀ i : Fin n,
        ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ parallelQ k i (f s) (p s) x)
          (Icc (0 : ℝ) 1 ×ˢ univ) := fun i ↦
      ((contDiffOn_uncurry_gradient_coord (m := 1) hf_c2 k).mul
        (contDiffOn_uncurry_gradient_coord (m := 1) hp_c2 i)).sub
        ((contDiffOn_uncurry_gradient_coord (m := 1) hf_c2 i).mul
          (contDiffOn_uncurry_gradient_coord (m := 1) hp_c2 k))
    have hp_d0 : ∀ s ∈ J, HasDerivWithinAt (fun τ ↦ p τ (a τ)) 0 J s := fun s hs ↦ by
      have hd := hasDerivWithinAt_along_curve hp_c1 hJ_sub ha_c1 hs
      obtain ⟨h0, _⟩ := (homotopyMatrix_mulVec_add_eq_zero_iff k f p (a s)
        (derivWithin a J s) s (homotopyRhs k f p (a s) s)).mp (hode s hs)
      simp only [homotopyRhs_apply, dite_true] at h0
      rwa [h0] at hd
    have hQ_d0 : ∀ i : Fin n, i ≠ k →
        ∀ s ∈ J, HasDerivWithinAt (fun τ ↦ parallelQ k i (f τ) (p τ) (a τ)) 0 J s :=
      fun i hik s hs ↦ by
        have hd := hasDerivWithinAt_along_curve (hQ_c1 i) hJ_sub ha_c1 hs
        obtain ⟨_, hrest⟩ := (homotopyMatrix_mulVec_add_eq_zero_iff k f p (a s)
          (derivWithin a J s) s (homotopyRhs k f p (a s) s)).mp (hode s hs)
        have hi_eq := hrest i hik
        have hrhs_i : homotopyRhs k f p (a s) s
            (if hlt : i.val < k.val then ⟨i.val + 1, by omega⟩ else i) =
            derivWithin (fun τ ↦ parallelQ k i (f τ) (p τ) (a s)) (Icc 0 1) s := by
          by_cases hlt : i.val < k.val
          · have h0 : (i.val + 1) ≠ 0 := by omega
            have hle : i.val + 1 ≤ k.val := by omega
            simp only [hlt, dite_true, homotopyRhs_apply, h0, dite_false, hle]; rfl
          · have hklt : k.val < i.val := by
              have hne_val : i.val ≠ k.val := fun hv ↦ hik (Fin.ext hv)
              omega
            have hi0 : i.val ≠ 0 := by omega
            have hnle : ¬ i.val ≤ k.val := by omega
            simp only [hlt, dite_false, homotopyRhs_apply, hi0, hnle]
        rw [hrhs_i] at hi_eq
        rwa [hi_eq] at hd
    have ha₀_Q := (isStationaryPoint_iff_parallelQ (hfk t₀ ht₀) (hp_grad t₀ ht₀)).mp ha₀
    refine (isStationaryPoint_iff_parallelQ (hfk t ht) (hp_grad t ht)).mpr ⟨?_, fun i hik ↦ ?_⟩
    · rw [const_on_convex_of_hasDerivWithinAt_zero hJ_conv hp_d0 ht₀ ht]; exact ha₀_Q.1
    · rw [const_on_convex_of_hasDerivWithinAt_zero hJ_conv (hQ_d0 i hik) ht₀ ht]
      exact ha₀_Q.2 i hik
  · rw [(not_nontrivial_iff.mp hJ_nt) ht ht₀]; exact ha₀

end Papers.arxiv_2403_02095
