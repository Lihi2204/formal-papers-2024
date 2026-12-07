module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v2), https://arxiv.org/abs/2405.18199v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18199.CoordinateConversion
public import Papers.arxiv_2405_18199.Global

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate-Wise Adaptivity via Clipped Adam and Heterogeneous Comparison

Formalization of Section 6 (`\label{sec:coordinate}`: `\label{adam}`, and
Section 6.3 comparison) and Appendix B.2 of Ahn and Cutkosky
(`arXiv:2405.18199v2`), under standard Lean axioms.

## Formalization Notes

In `\label{thm:coordinate}` and `\label{pf:thm:coordinate}` of `arXiv:2405.18199v2`, the EMA
variance `λ E[‖y_t - x̄_t‖²]` is omitted from the final sum, giving `(1 + ‖G + σ‖₁ / C) ε`.
`coordinate_clippedAdam_stationarity_paper_params` proves `(9 / 8 + l1Norm (Gvec + σvec) / C) ε`
under the paper's parameters; `coordinate_clippedAdam_stationarity` recovers
`(1 + l1Norm (Gvec + σvec) / C) ε` by tightening the first branch of `T` from `4` to `8`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

private lemma measurable_coordEval {d : ℕ} (i : Fin d) :
    Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
  ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable

/-! ### Clipped-Adam Definition and Coordinate-Wise Discounted FTRL -/

section ClippedAdam

/-- Scalar clipped-Adam update (`\label{adam}`, `β₁ = β`, `β₂ = β^2`, 0 if past gradients are 0). -/
def clippedAdam (D β : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  -Optimization.clipBall D ((D / Real.sqrt (∑ s ∈ Finset.range t, (β ^ 2) ^ (t - 1 - s) *
    g s ^ 2)) * ∑ s ∈ Finset.range t, β ^ (t - 1 - s) * g s)

/-- Definitional formula for `clippedAdam`. -/
theorem clippedAdam_def (D β : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    clippedAdam D β g t = -Optimization.clipBall D ((D / Real.sqrt (∑ s ∈ Finset.range t,
      (β ^ 2) ^ (t - 1 - s) * g s ^ 2)) * ∑ s ∈ Finset.range t, β ^ (t - 1 - s) * g s) := rfl

/-- At step `0`, `clippedAdam D β g 0 = 0`. -/
@[simp, grind =] theorem clippedAdam_zero (D β : ℝ) (g : ℕ → ℝ) :
    clippedAdam D β g 0 = 0 := by simp [clippedAdam_def]

private lemma clipBall_real_eq_clamp {D : ℝ} (hD : 0 ≤ D) (r : ℝ) :
    Optimization.clipBall D r = max (-D) (min r D) := by
  rw [Optimization.clipBall_real_eq]; rcases eq_or_ne r 0 with rfl | hr0; · simp [hD]
  by_cases hr : |r| ≤ D
  · obtain ⟨hlo, hhi⟩ := abs_le.1 hr; rw [min_eq_right ((one_le_div (abs_pos.2 hr0)).2 hr),
      one_mul, min_eq_left hhi, max_eq_right hlo]
  · have hlt := not_le.1 hr; rw [min_eq_left ((div_le_one (abs_pos.2 hr0)).2 hlt.le)]
    rcases lt_or_gt_of_ne hr0 with hn | hp
    · rw [abs_of_neg hn] at hlt ⊢; rw [show D / (-r) * r = -D by field_simp [hn.ne],
        min_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [abs_of_pos hp] at hlt ⊢
      rw [div_mul_cancel₀ D hr0, min_eq_right hlt.le, max_eq_right (by linarith)]

/-- Explicit scalar clamping representation of `clippedAdam` for `0 ≤ D`. -/
theorem clippedAdam_eq_clamp {D : ℝ} (hD : 0 ≤ D) (β : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    clippedAdam D β g t = -max (-D) (min ((D / Real.sqrt (∑ s ∈ Finset.range t,
      (β ^ 2) ^ (t - 1 - s) * g s ^ 2)) * ∑ s ∈ Finset.range t, β ^ (t - 1 - s) * g s) D) := by
  rw [clippedAdam_def, clipBall_real_eq_clamp hD]

/-- For `0 < β`, `clippedAdam D β g t` coincides with 1D `Optimization.discountedFTRL D β g t`. -/
theorem clippedAdam_eq_discountedFTRL (D : ℝ) {β : ℝ} (hβ : 0 < β) (g : ℕ → ℝ) (t : ℕ) :
    clippedAdam D β g t = Optimization.discountedFTRL D β g t := by
  rw [Optimization.discountedFTRL_eq_neg_clipBall D hβ g t, clippedAdam_def]
  simp only [pow_mul, Real.norm_eq_abs, sq_abs, smul_eq_mul]

/-- **Coordinate-wise scale invariance**: for `0 < β`, `0 < c`, `clippedAdam` is invariant under
`g ↦ c * g`. -/
theorem clippedAdam_const_smul (D : ℝ) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (g : ℕ → ℝ) (t : ℕ) :
    clippedAdam D β (fun s ↦ c * g s) t = clippedAdam D β g t := by
  rw [clippedAdam_eq_discountedFTRL D hβ, clippedAdam_eq_discountedFTRL D hβ]
  exact Optimization.discountedFTRL_const_smul D β hc g t

/-- Coordinate-wise discounted FTRL (`clipped-Adam`) online learner for Algorithm 1. -/
def clippedAdamAlg {d : ℕ} (D : ℝ) (k : ℕ) (vs : Fin k → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    Optimization.scaleFreeFTRL D (fun s ↦ if h : s < k then vs ⟨s, h⟩ i else 0) k

/-- Coordinate evaluation of `clippedAdamAlg`. -/
@[simp] theorem clippedAdamAlg_apply {d : ℕ} (D : ℝ) (k : ℕ)
    (vs : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin d) : clippedAdamAlg D k vs i =
      Optimization.scaleFreeFTRL D (fun s ↦ if h : s < k then vs ⟨s, h⟩ i else 0) k := rfl

/-- Borel measurability of `clippedAdamAlg D k`. -/
theorem measurable_clippedAdamAlg {d : ℕ} (D : ℝ) (k : ℕ) :
    Measurable (clippedAdamAlg (d := d) D k) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  simp only [Optimization.scaleFreeFTRL_def]
  have hc s (hs : s ∈ Finset.range k) : Measurable fun vs : Fin k → EuclideanSpace ℝ (Fin d) ↦
      if h : s < k then vs ⟨s, h⟩ i else 0 := by
    have hsk := Finset.mem_range.mp hs; simp only [hsk, ↓reduceDIte]
    exact (measurable_coordEval i).comp (measurable_pi_apply (⟨s, hsk⟩ : Fin k))
  exact continuous_neg.measurable.comp ((Optimization.measurable_clipBall D).comp
    ((measurable_const.div (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _
      fun s hs ↦ (hc s hs).norm.pow_const 2))).smul (Finset.measurable_sum _ hc)))

/-- Per-coordinate bound `|clippedAdamAlg D k vs i| ≤ D` for `0 ≤ D`. -/
theorem abs_clippedAdamAlg_le {d : ℕ} {D : ℝ} (hD : 0 ≤ D) (k : ℕ)
    (vs : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin d) : |clippedAdamAlg D k vs i| ≤ D :=
  by simpa [Real.norm_eq_abs] using Optimization.norm_scaleFreeFTRL_le (E := ℝ) hD _ k

/-- Euclidean norm bound `‖clippedAdamAlg D k vs‖ ≤ √d * D` for `0 ≤ D`. -/
theorem norm_clippedAdamAlg_le {d : ℕ} {D : ℝ} (hD : 0 ≤ D) (k : ℕ)
    (vs : Fin k → EuclideanSpace ℝ (Fin d)) : ‖clippedAdamAlg D k vs‖ ≤ Real.sqrt (d : ℝ) * D :=
  nonneg_le_nonneg_of_sq_le_sq (by positivity) <| by
    simpa [sq] using (show ‖clippedAdamAlg D k vs‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * D) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact (Finset.sum_le_sum (g := fun _ ↦ D ^ 2) fun i _ ↦ Real.norm_eq_abs _ ▸
        pow_le_pow_left₀ (abs_nonneg _) (abs_clippedAdamAlg_le hD k vs i) 2).trans_eq (by simp))

/-- Algorithm 1 with `clippedAdamAlg D` gives coordinate-wise 1D `Optimization.discountedFTRL`. -/
theorem o2ncZ_clippedAdamAlg_apply_eq_discountedFTRL {d : ℕ} {𝒵 : Type*}
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (β D : ℝ) (k : ℕ) (ω : ℕ → ℝ × 𝒵) (i : Fin d) :
    o2ncZ x₀ stoGrad β (clippedAdamAlg D) k ω i = Optimization.discountedFTRL D β
      (fun s ↦ o2ncG x₀ stoGrad β (clippedAdamAlg D) s ω i) k := by
  rw [o2ncZ_eq, clippedAdamAlg_apply, Optimization.discountedFTRL_def]
  exact Optimization.scaleFreeFTRL_congr fun s hs ↦ by simp [hs, PiLp.smul_apply, smul_eq_mul]

/-- For `0 < β`, Algorithm 1 with `clippedAdamAlg D` gives coordinate-wise `clippedAdam`. -/
theorem o2ncZ_clippedAdamAlg_apply_eq_clippedAdam {d : ℕ} {𝒵 : Type*}
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    {β : ℝ} (hβ : 0 < β) (D : ℝ) (k : ℕ) (ω : ℕ → ℝ × 𝒵) (i : Fin d) :
    o2ncZ x₀ stoGrad β (clippedAdamAlg D) k ω i =
      clippedAdam D β (fun s ↦ o2ncG x₀ stoGrad β (clippedAdamAlg D) s ω i) k :=
  by rw [o2ncZ_clippedAdamAlg_apply_eq_discountedFTRL, clippedAdam_eq_discountedFTRL D hβ]

/-- **Coordinate-wise diagonal rescaling invariance**: scaling each coordinate `i` by `c i > 0`
leaves `clippedAdamAlg D` unchanged. -/
theorem clippedAdamAlg_diag_smul {d : ℕ} (D : ℝ) (k : ℕ) {c : Fin d → ℝ} (hc : ∀ i, 0 < c i)
    (vs : Fin k → EuclideanSpace ℝ (Fin d)) :
    clippedAdamAlg D k (fun s ↦ WithLp.toLp 2 fun i ↦ c i * vs s i) = clippedAdamAlg D k vs := by
  ext i; simp only [clippedAdamAlg_apply]
  rw [show (fun s ↦ if h : s < k then (WithLp.toLp 2 fun j ↦ c j * vs ⟨s, h⟩ j) i else 0) =
      fun s ↦ c i • (if h : s < k then vs ⟨s, h⟩ i else 0) by ext s; split_ifs <;> simp]
  exact Optimization.scaleFreeFTRL_const_smul D (hc i) _ k

/-- Per-coordinate increment bound `|o2ncZ ... (clippedAdamAlg D) k ω i| ≤ D` for `0 ≤ D`. -/
theorem abs_o2ncZ_clippedAdamAlg_le {d : ℕ} {𝒵 : Type*} {D : ℝ} (hD : 0 ≤ D)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (k : ℕ) (ω : ℕ → ℝ × 𝒵) (i : Fin d) :
    |o2ncZ x₀ stoGrad β (clippedAdamAlg D) k ω i| ≤ D :=
  by rw [o2ncZ_eq]; exact abs_clippedAdamAlg_le hD k _ i

/-- Euclidean increment bound `‖o2ncZ ... (clippedAdamAlg D) k ω‖ ≤ √d * D` for `0 ≤ D`. -/
theorem norm_o2ncZ_clippedAdamAlg_le {d : ℕ} {𝒵 : Type*} {D : ℝ} (hD : 0 ≤ D)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (k : ℕ) (ω : ℕ → ℝ × 𝒵) :
    ‖o2ncZ x₀ stoGrad β (clippedAdamAlg D) k ω‖ ≤ Real.sqrt (d : ℝ) * D :=
  by rw [o2ncZ_eq]; exact norm_clippedAdamAlg_le hD k _

/-- Integrability of `o2ncZ ... (clippedAdamAlg D) k` under `o2ncMeasure ν`. -/
theorem integrable_o2ncZ_clippedAdamAlg {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {D : ℝ} (hD : 0 ≤ D) (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad)) (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    (β : ℝ) (k : ℕ) : Integrable (o2ncZ x₀ stoGrad β (clippedAdamAlg D) k) (o2ncMeasure ν) :=
  Integrable.of_bound (measurable_o2ncZ x₀ stoGrad β (clippedAdamAlg D)
    (measurable_clippedAdamAlg D) hsto k).aestronglyMeasurable (Real.sqrt (d : ℝ) * D)
    (Eventually.of_forall fun ω ↦ norm_o2ncZ_clippedAdamAlg_le hD x₀ stoGrad β k ω)

end ClippedAdam

/-! ### Expected Coordinate Discounted Regret -/

section CoordinateRegret

private lemma sum_sq_pow_reflect_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, β ^ (2 * (n - 1 - t)) ≤ 1 / (1 - β ^ 2) := by
  have hβ2 : β ^ 2 < 1 := by nlinarith
  rw [show ∑ t ∈ Finset.range n, β ^ (2 * (n - 1 - t)) = ∑ s ∈ Finset.range n, (β ^ 2) ^ s from
    (Finset.sum_congr rfl fun t _ ↦ by rw [pow_mul]).trans
      (by simpa using Finset.sum_range_reflect ((β ^ 2) ^ ·) n), geom_sum_eq hβ2.ne,
    show ((β ^ 2) ^ n - 1) / (β ^ 2 - 1) = (1 - (β ^ 2) ^ n) / (1 - β ^ 2) by
      field_simp [sub_ne_zero.2 hβ2.ne]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg β) n]) (sub_pos.2 hβ2).le

private lemma seven_halves_mul_div_le_four {c d b : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    (7 / 2 : ℝ) * c * d / b ≤ 4 * c * d / b :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num) hc) hd) hb

/-- Decomposition of Euclidean discounted regret as the sum of per-coordinate discounted regrets. -/
theorem discountedRegret_eq_sum_coord {d : ℕ} (β : ℝ) (g z : ℕ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (u : EuclideanSpace ℝ (Fin d)) : Optimization.discountedRegret β g z n u =
      ∑ i : Fin d, Optimization.discountedRegret β (fun s ↦ g s i) (fun s ↦ z s i) n (u i) := by
  rw [Optimization.discountedRegret_def]; simp_rw [Optimization.discountedRegret_def,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

variable {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
  {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
  {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
  {ν : Measure 𝒵} {Gvec σvec : EuclideanSpace ℝ (Fin d)}

private lemma integrable_discountedRegret_clippedAdam_coord
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (β : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (n : ℕ) (i : Fin d) {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)}
    (hu_meas : Measurable u) (hu_bd : ∀ ω, |u ω i| ≤ D) :
    Integrable (fun ω ↦ Optimization.discountedRegret β
      (fun s ↦ o2ncG x₀ stoGrad β (clippedAdamAlg D) s ω i)
      (fun s ↦ o2ncZ x₀ stoGrad β (clippedAdamAlg D) s ω i) n (u ω i)) (o2ncMeasure ν) := by
  have _ := hF.isProb; have halg := measurable_clippedAdamAlg (d := d) D
  simp_rw [Optimization.discountedRegret_def, RCLike.inner_apply, conj_trivial]
  refine integrable_finsetSum (Finset.range n) fun s _ ↦ (((integrable_abs_o2ncG_coord hF β _
    halg s i).const_mul (2 * D)).const_mul |β ^ (n - 1 - s)|).mono' (measurable_const.mul
      ((((measurable_coordEval i).comp (measurable_o2ncZ x₀ stoGrad β _ halg
        hF.measurable_stoGrad s)).sub ((measurable_coordEval i).comp hu_meas)).mul
        ((measurable_coordEval i).comp (measurable_o2ncG x₀ stoGrad β _ halg
        hF.measurable_stoGrad s)))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ((add_le_add
    (abs_o2ncZ_clippedAdamAlg_le hD x₀ stoGrad β s ω i) (hu_bd ω)).trans_eq (two_mul D).symm))
    (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)

/-- **Per-coordinate expected discounted regret bound (sharp `7 / 2` constant)**:
`E[dReg_{n, i}(u[i])] ≤ (7 / 2) * D * (Gvec i + σvec i) / √(1 - β²)`. -/
theorem integral_discountedRegret_clippedAdam_coord_le_seven_halves
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (i : Fin d)
    {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    (hu_bd : ∀ ω, |u ω i| ≤ D) :
    ∫ ω, Optimization.discountedRegret β
        (fun s ↦ o2ncG x₀ stoGrad β (clippedAdamAlg D) s ω i)
        (fun s ↦ o2ncZ x₀ stoGrad β (clippedAdamAlg D) s ω i) n (u ω i) ∂(o2ncMeasure ν) ≤
      (7 / 2 : ℝ) * D * (Gvec i + σvec i) / Real.sqrt (1 - β ^ 2) := by
  have _ := hF.isProb; have halg := measurable_clippedAdamAlg (d := d) D
  let g := o2ncG x₀ stoGrad β (clippedAdamAlg D); let z := o2ncZ x₀ stoGrad β (clippedAdamAlg D)
  let S ω := ∑ t ∈ Finset.range n, β ^ (2 * (n - 1 - t)) * g t ω i ^ 2
  have hS_nn : ∀ ω, 0 ≤ S ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hti t (_ : t ∈ Finset.range n) : Integrable (fun ω ↦ β ^ (2 * (n - 1 - t)) * g t ω i ^ 2)
      (o2ncMeasure ν) := (integrable_sq_o2ncG_coord hF β _ halg t i).const_mul _
  have hS_int : Integrable S (o2ncMeasure ν) := integrable_finsetSum (Finset.range n) hti
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (S ω)) (o2ncMeasure ν) :=
    ((integrable_const (1 : ℝ)).add hS_int).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hS_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        change Real.sqrt (S ω) ≤ 1 + S ω
        exact Real.sqrt_le_iff.2 ⟨by linarith [hS_nn ω], by nlinarith [hS_nn ω]⟩)
  have hmono : ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω i) (fun s ↦ z s ω i) n
        (u ω i) ∂(o2ncMeasure ν) ≤ (7 / 2 : ℝ) * D * ∫ ω, Real.sqrt (S ω) ∂(o2ncMeasure ν) := by
    rw [← integral_const_mul]; refine integral_mono (integrable_discountedRegret_clippedAdam_coord
      hF β hD n i hu_meas hu_bd) (hsqrt_int.const_mul _) fun ω ↦ ?_
    rw [show (fun s ↦ z s ω i) = Optimization.discountedFTRL D β (fun s ↦ g s ω i) from
      funext fun s ↦ o2ncZ_clippedAdamAlg_apply_eq_discountedFTRL x₀ stoGrad β D s ω i]
    simpa [Real.norm_eq_abs] using Optimization.discountedFTRL_regret_le_seven_halves hD hβ0 n
      (fun s ↦ g s ω i) (by simpa [Real.norm_eq_abs] using hu_bd ω)
  have hsq : (fun ω ↦ Real.sqrt (S ω) ^ 2) = S := funext fun ω ↦ Real.sq_sqrt (hS_nn ω)
  have hjensen := Real.le_sqrt_of_sq_le <| by
    simpa [hsq] using sq_integral_le_integral_sq hsqrt_int (hsq.symm ▸ hS_int)
  have hgs : Gvec i ^ 2 + σvec i ^ 2 ≤ (Gvec i + σvec i) ^ 2 := by
    nlinarith [hF.gradCoord_nonneg i, hF.sigmaCoord_nonneg i]
  have hS_bound : ∫ ω, S ω ∂(o2ncMeasure ν) ≤ (Gvec i + σvec i) ^ 2 / (1 - β ^ 2) := by
    rw [show ∫ ω, S ω ∂(o2ncMeasure ν) = ∑ t ∈ Finset.range n, β ^ (2 * (n - 1 - t)) *
        ∫ ω, g t ω i ^ 2 ∂(o2ncMeasure ν) by
      rw [integral_finsetSum _ hti]; simp_rw [integral_const_mul]]
    exact ((Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ((integral_sq_o2ncG_coord_le hF
      β _ halg t i).trans hgs) (pow_nonneg hβ0.le _)).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (sum_sq_pow_reflect_le hβ0 hβ1 n) (sq_nonneg _)).trans_eq
        (by ring))
  exact (hmono.trans (mul_le_mul_of_nonneg_left (hjensen.trans ((Real.sqrt_le_sqrt
    hS_bound).trans_eq (by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (add_nonneg
    (hF.gradCoord_nonneg i) (hF.sigmaCoord_nonneg i))]))) (by positivity))).trans_eq (by ring)

/-- **Per-coordinate expected discounted regret bound (paper `4` constant)**:
`E[dReg_{n, i}(u[i])] ≤ 4 * D * (Gvec i + σvec i) / √(1 - β²)`. -/
theorem integral_discountedRegret_clippedAdam_coord_le
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (i : Fin d)
    {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    (hu_bd : ∀ ω, |u ω i| ≤ D) :
    ∫ ω, Optimization.discountedRegret β
        (fun s ↦ o2ncG x₀ stoGrad β (clippedAdamAlg D) s ω i)
        (fun s ↦ o2ncZ x₀ stoGrad β (clippedAdamAlg D) s ω i) n (u ω i) ∂(o2ncMeasure ν) ≤
      4 * D * (Gvec i + σvec i) / Real.sqrt (1 - β ^ 2) :=
  (integral_discountedRegret_clippedAdam_coord_le_seven_halves hF hD hβ0 hβ1 n i hu_meas
    hu_bd).trans (seven_halves_mul_div_le_four hD
      (add_nonneg (hF.gradCoord_nonneg i) (hF.sigmaCoord_nonneg i)) (Real.sqrt_nonneg _))

private lemma l1Norm_add_eq_sum (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) :
    l1Norm (Gvec + σvec) = ∑ i : Fin d, (Gvec i + σvec i) := by
  simp only [l1Norm_def, PiLp.add_apply]; exact Finset.sum_congr rfl fun i _ ↦
    abs_of_nonneg (add_nonneg (hF.gradCoord_nonneg i) (hF.sigmaCoord_nonneg i))

/-- **Expected coordinate discounted regret bound (sharp `7 / 2` constant)**:
`E[dReg_n(u)] ≤ (7 / 2) * D * l1Norm (Gvec + σvec) / √(1 - β²)`. -/
theorem integral_discountedRegret_clippedAdam_le_seven_halves
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ)
    {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    (hu_bd : ∀ ω i, |u ω i| ≤ D) :
    ∫ ω, Optimization.discountedRegret β (fun s ↦ o2ncG x₀ stoGrad β (clippedAdamAlg D) s ω)
        (fun s ↦ o2ncZ x₀ stoGrad β (clippedAdamAlg D) s ω) n (u ω) ∂(o2ncMeasure ν) ≤
      (7 / 2 : ℝ) * D * l1Norm (Gvec + σvec) / Real.sqrt (1 - β ^ 2) := by
  simp_rw [discountedRegret_eq_sum_coord]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_discountedRegret_clippedAdam_coord hF β hD n i hu_meas (fun ω ↦ hu_bd ω i)]
  exact (Finset.sum_le_sum fun i _ ↦ integral_discountedRegret_clippedAdam_coord_le_seven_halves hF
    hD hβ0 hβ1 n i hu_meas (fun ω ↦ hu_bd ω i)).trans_eq
    (by rw [← Finset.sum_div, ← Finset.mul_sum, ← l1Norm_add_eq_sum hF])

/-- **Expected coordinate discounted regret bound (`4`)**:
`E[dReg_n(u)] ≤ 4 * D * l1Norm (Gvec + σvec) / √(1 - β²)`. -/
theorem integral_discountedRegret_clippedAdam_le
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ)
    {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    (hu_bd : ∀ ω i, |u ω i| ≤ D) :
    ∫ ω, Optimization.discountedRegret β (fun s ↦ o2ncG x₀ stoGrad β (clippedAdamAlg D) s ω)
        (fun s ↦ o2ncZ x₀ stoGrad β (clippedAdamAlg D) s ω) n (u ω) ∂(o2ncMeasure ν) ≤
      4 * D * l1Norm (Gvec + σvec) / Real.sqrt (1 - β ^ 2) :=
  (integral_discountedRegret_clippedAdam_le_seven_halves hF hD hβ0 hβ1 n hu_meas hu_bd).trans
    (seven_halves_mul_div_le_four hD (l1Norm_nonneg (Gvec + σvec)) (Real.sqrt_nonneg _))

/-- **Expected coordinate discounted regret bound**:
`E[dReg_n(u)] ≤ 4 * D * l1Norm (Gvec + σvec) / √(1 - β)`. -/
theorem integral_discountedRegret_clippedAdam_le_sqrt_sub
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ)
    {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    (hu_bd : ∀ ω i, |u ω i| ≤ D) :
    ∫ ω, Optimization.discountedRegret β (fun s ↦ o2ncG x₀ stoGrad β (clippedAdamAlg D) s ω)
        (fun s ↦ o2ncZ x₀ stoGrad β (clippedAdamAlg D) s ω) n (u ω) ∂(o2ncMeasure ν) ≤
      4 * D * l1Norm (Gvec + σvec) / Real.sqrt (1 - β) :=
  (integral_discountedRegret_clippedAdam_le hF hD hβ0 hβ1 n hu_meas hu_bd).trans
    (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hD) (l1Norm_nonneg _))
      (Real.sqrt_pos.2 (sub_pos.2 hβ1)) (Real.sqrt_le_sqrt (by nlinarith)))

end CoordinateRegret

/-! ### Coordinate EMA Variance, Master Bound, and Main Theorem -/

section CoordinateAnalysis

/-- **Averaged EMA variance bound for `clippedAdamAlg` (sharp constant `2`)**:
`T⁻¹ ∑_{k < T} E[∫ ‖y - x̄_{k+1}‖² ∂y_{k+1}] ≤ 2 * d * D² / (1 - β)²`. -/
theorem averaged_emaVariance_clippedAdam_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad)) (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T, ∫ ω, (∫ y, ‖y - o2ncXBar x₀ stoGrad β (clippedAdamAlg D) (k + 1) ω‖ ^ 2
        ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β (clippedAdamAlg D) s ω) (k + 1)))
        ∂(o2ncMeasure ν)) / (T : ℝ) ≤ 2 * (d : ℝ) * D ^ 2 / (1 - β) ^ 2 := by
  rw [div_le_iff₀ (Nat.cast_pos.2 hT)]
  refine (Finset.sum_le_sum fun k hk ↦ integral_emaVariance_o2nc_le x₀ stoGrad hsto ν hβ0 hβ1
    (clippedAdamAlg D) (measurable_clippedAdamAlg D) (fun k _ ω ↦ norm_o2ncZ_clippedAdamAlg_le hD
      x₀ stoGrad β k ω) (Finset.mem_range.1 hk)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  ring

/-- **Averaged EMA variance bound for `clippedAdamAlg` (paper `12`)**:
`T⁻¹ ∑_{k < T} E[∫ ‖y - x̄_{k+1}‖² ∂y_{k+1}] ≤ 12 * d * D² / (1 - β)²`. -/
theorem averaged_emaVariance_clippedAdam_le_twelve {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad)) (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    {β D : ℝ} (hD : 0 ≤ D) (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T, ∫ ω, (∫ y, ‖y - o2ncXBar x₀ stoGrad β (clippedAdamAlg D) (k + 1) ω‖ ^ 2
        ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β (clippedAdamAlg D) s ω) (k + 1)))
        ∂(o2ncMeasure ν)) / (T : ℝ) ≤ 12 * (d : ℝ) * D ^ 2 / (1 - β) ^ 2 :=
  (averaged_emaVariance_clippedAdam_le x₀ stoGrad hsto ν hD hβ0 hβ1 hT).trans
    (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg D])
      (sq_nonneg (1 - β)))

variable {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
  {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
  {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
  {ν : Measure 𝒵} {Gvec σvec : EuclideanSpace ℝ (Fin d)}

/-- Integrability of `ω ↦ regStationNormL1 lam F (o2ncXBar ... k ω)` under `AssumpCoordinate`. -/
theorem integrable_regStationNormL1_o2ncXBar (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    Integrable (fun ω ↦ regStationNormL1 lam F (o2ncXBar x₀ stoGrad β alg k ω))
      (o2ncMeasure ν) := by
  have _ := hF.isProb
  refine Integrable.of_bound ((measurable_regStationNormL1_of_wellBehaved hlam hF.differentiable
    hF.wellBehaved hF.toAssump.gradNorm_le).comp (measurable_o2ncXBar x₀ stoGrad β alg halg
    hF.measurable_stoGrad k)).aestronglyMeasurable (l1Norm Gvec) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (regStationNormL1_nonneg hlam F _)]
  exact (regStationNormL1_le_l1Norm_gradient hlam F _).trans <| by
    simp only [l1Norm_def]; exact Finset.sum_le_sum fun i _ ↦ (hF.gradCoord_le _ i).trans_eq
      (abs_of_nonneg (hF.gradCoord_nonneg i)).symm

private lemma l1Norm_add_eq_add (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) :
    l1Norm (Gvec + σvec) = l1Norm Gvec + l1Norm σvec := by
  rw [l1Norm_add_eq_sum hF, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [abs_of_nonneg (hF.gradCoord_nonneg i), abs_of_nonneg (hF.sigmaCoord_nonneg i)]

/-- **Combined master `L₁`-stationarity bound for Algorithm 1 with `clippedAdamAlg D`**: combines
`o2nc_averaged_grad_l1Norm_le_sharp`, `integral_discountedRegret_clippedAdam_le_sqrt_sub`, and
`averaged_emaVariance_clippedAdam_le`. -/
theorem averaged_regStationNormL1_clippedAdam_le (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {lam β D : ℝ} (hlam : 0 ≤ lam) (hD : 0 < D) (hβ0 : 0 < β) (hβ1 : β < 1)
    {T : ℕ} (hT : 0 < T) :
    (∑ k ∈ Finset.range T, ∫ ω, regStationNormL1 lam F
        (o2ncXBar x₀ stoGrad β (clippedAdamAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      hF.delta / (D * (T : ℝ)) + (6 * l1Norm Gvec + 5 * l1Norm σvec) / ((1 - β) * (T : ℝ)) +
        (4 * l1Norm Gvec + 5 * l1Norm σvec) * Real.sqrt (1 - β) +
        2 * lam * (d : ℝ) * D ^ 2 / (1 - β) ^ 2 := by
  have _ := hF.isProb; let alg := clippedAdamAlg (d := d) D
  have halg := measurable_clippedAdamAlg (d := d) D
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT; have h1β_pos : 0 < 1 - β := sub_pos.2 hβ1
  have hsqrt_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.2 h1β_pos
  let ema k ω := emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)
  have hsplit : (∑ k ∈ Finset.range T, ∫ ω, regStationNormL1 lam F (o2ncXBar x₀ stoGrad β alg
        (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤ (∑ k ∈ Finset.range T, ∫ ω, l1Norm (∫ y,
        gradient F y ∂(ema k ω)) ∂(o2ncMeasure ν)) / (T : ℝ) + lam * ((∑ k ∈ Finset.range T,
        ∫ ω, (∫ y, ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2 ∂(ema k ω))
        ∂(o2ncMeasure ν)) / (T : ℝ)) := by
    rw [← mul_div_assoc, ← add_div]; refine div_le_div_of_nonneg_right ?_ hT_pos.le
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have h2 := integrable_emaGradL1Norm_o2nc hF hβ0 hβ1 alg halg k
    have h3 := integrable_emaVariance_o2nc x₀ stoGrad hF.measurable_stoGrad ν hβ0 hβ1 alg halg
      (fun k _ ω ↦ norm_o2ncZ_clippedAdamAlg_le hD.le x₀ stoGrad β k ω) (Finset.mem_range.1 hk)
    refine (integral_mono (integrable_regStationNormL1_o2ncXBar hF hlam β alg halg (k + 1))
      (h2.add (h3.const_mul lam)) fun ω ↦ regStationNormL1_le_of_mem hlam
        (emaPointMeasure_mem_admissibleMeasures F x₀ stoGrad hβ0 hβ1 alg k ω)).trans_eq ?_
    dsimp only [Pi.add_apply]; rw [integral_add h2 (h3.const_mul lam), integral_const_mul]
  have hvar : lam * ((∑ k ∈ Finset.range T, ∫ ω, (∫ y, ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2
        ∂(ema k ω)) ∂(o2ncMeasure ν)) / (T : ℝ)) ≤ 2 * lam * (d : ℝ) * D ^ 2 / (1 - β) ^ 2 :=
    (mul_le_mul_of_nonneg_left (averaged_emaVariance_clippedAdam_le x₀ stoGrad
      hF.measurable_stoGrad ν hD.le hβ0 hβ1 hT) hlam).trans_eq (by ring)
  dsimp only [ema] at hsplit hvar
  have hGσ_nn : 0 ≤ l1Norm Gvec + l1Norm σvec := add_nonneg (l1Norm_nonneg _) (l1Norm_nonneg _)
  let reg (n : ℕ) := ∫ ω, Optimization.discountedRegret β (fun s ↦ o2ncG x₀ stoGrad β alg s ω)
    (fun s ↦ o2ncZ x₀ stoGrad β alg s ω) n (o2ncCoordComparator D β F (fun s ↦ o2ncX x₀ stoGrad β
    alg s ω) n) ∂(o2ncMeasure ν)
  let R : ℝ := 4 * D * (l1Norm Gvec + l1Norm σvec) / Real.sqrt (1 - β)
  have hR_nn : 0 ≤ R := by positivity
  have hreg_le : ∀ n, reg n ≤ R := fun n ↦ (integral_discountedRegret_clippedAdam_le_sqrt_sub hF
    hD.le hβ0 hβ1 n (measurable_o2ncCoordComparator_o2nc D β hF.differentiable x₀ stoGrad
      hF.measurable_stoGrad alg halg n) (fun ω i ↦ abs_o2ncCoordComparator_le hD.le β F _ n
      i)).trans_eq (by simp only [R, l1Norm_add_eq_add hF])
  have hreg_combo : (β * reg T + (1 - β) * ∑ k ∈ Finset.range T, reg (k + 1)) / (D * (T : ℝ)) ≤
      4 * (l1Norm Gvec + l1Norm σvec) / ((1 - β) * (T : ℝ)) +
        4 * (l1Norm Gvec + l1Norm σvec) * Real.sqrt (1 - β) := by
    have h1 : β * reg T ≤ R := (mul_le_mul_of_nonneg_left (hreg_le T) hβ0.le).trans
      ((mul_le_mul_of_nonneg_right hβ1.le hR_nn).trans_eq (one_mul R))
    have hdiv : (R + (1 - β) * ((T : ℝ) * R)) / (D * (T : ℝ)) = 4 * (l1Norm Gvec + l1Norm σvec) /
        (Real.sqrt (1 - β) * (T : ℝ)) + 4 * (l1Norm Gvec + l1Norm σvec) * Real.sqrt (1 - β) := by
      dsimp [R]; field_simp [hD.ne', hT_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt h1β_pos.le]
    exact ((div_le_div_of_nonneg_right (add_le_add h1 (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun k _ ↦ hreg_le (k + 1)).trans_eq (by simp)) h1β_pos.le))
      (by positivity)).trans_eq hdiv).trans (add_le_add (div_le_div_of_nonneg_left
      (by positivity) (mul_pos h1β_pos hT_pos) (mul_le_mul_of_nonneg_right
      (Real.le_sqrt_of_sq_le (by nlinarith)) hT_pos.le)) le_rfl)
  have hgrad := o2nc_averaged_grad_l1Norm_le_sharp hF alg halg hT hD hβ0 hβ1 fun k _ ↦
    integrable_o2ncZ_clippedAdamAlg hD.le x₀ stoGrad hF.measurable_stoGrad ν β k
  linarith [show (2 * l1Norm Gvec + l1Norm σvec) / ((1 - β) * (T : ℝ)) + 4 * (l1Norm Gvec +
      l1Norm σvec) / ((1 - β) * (T : ℝ)) = (6 * l1Norm Gvec + 5 * l1Norm σvec) /
      ((1 - β) * (T : ℝ)) by field_simp [hT_pos.ne', h1β_pos.ne']; ring]

private lemma coord_beta_D_pos_of_params {d : ℕ} (hd : 0 < d) {lam C ε β D : ℝ} (hlam : 0 < lam)
    (hC : 0 < C) (hε : 0 < ε) (hεC : ε < 10 * C) (hβ : β = 1 - (ε / (10 * C)) ^ 2)
    (hD : D = (1 - β) * Real.sqrt ε / (4 * Real.sqrt (d : ℝ) * Real.sqrt lam)) :
    0 < β ∧ β < 1 ∧ 0 < 1 - β ∧ 0 < D := by
  have hq_pos : 0 < ε / (10 * C) := by positivity
  have hq_lt : ε / (10 * C) < 1 := (div_lt_one (by positivity)).2 hεC
  have h1β_pos : 0 < 1 - β := by rw [hβ]; nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  exact ⟨by rw [hβ]; nlinarith, by rw [hβ]; nlinarith, h1β_pos, by rw [hD]; positivity⟩

private lemma coordinate_clippedAdam_stationarity_aux
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (hd : 0 < d)
    {lam C ε β D c : ℝ} (hlam : 0 < lam) (hC : 0 < C) (hε : 0 < ε) (hεC : ε < 10 * C)
    (hc : 0 < c) (hβ : β = 1 - (ε / (10 * C)) ^ 2)
    (hD : D = (1 - β) * Real.sqrt ε / (4 * Real.sqrt (d : ℝ) * Real.sqrt lam)) {T : ℕ}
    (hT : (1 - β)⁻¹ * max (c * hF.delta * Real.sqrt (d : ℝ) * Real.sqrt lam /
        (ε * Real.sqrt ε)) (12 * C / ε) ≤ (T : ℝ)) :
    (∑ k ∈ Finset.range T, ∫ ω, regStationNormL1 lam F
        (o2ncXBar x₀ stoGrad β (clippedAdamAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      (4 / c + 1 / 8 + l1Norm (Gvec + σvec) / C) * ε := by
  obtain ⟨hβ0, hβ1, h1β_pos, hD_pos⟩ := coord_beta_D_pos_of_params hd hlam hC hε hεC hβ hD
  have hsqrt_1β : Real.sqrt (1 - β) = ε / (10 * C) := by
    rw [show 1 - β = (ε / (10 * C)) ^ 2 by rw [hβ]; ring, Real.sqrt_sq (by positivity)]
  have hsqrt_ε := Real.sqrt_pos.2 hε; have hsqrt_d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hsqrt_lam := Real.sqrt_pos.2 hlam; have hl1_eq := l1Norm_add_eq_add hF
  have hT_ge1 := (inv_mul_le_iff₀ h1β_pos).1 <|
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.2 h1β_pos.le)).trans hT)
  have hT_ge2 := (inv_mul_le_iff₀ h1β_pos).1 <|
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.2 h1β_pos.le)).trans hT)
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hT_ge2) h1β_pos.le
  have hmaster := averaged_regStationNormL1_clippedAdam_le hF hlam.le hD_pos hβ0 hβ1
    (Nat.cast_pos.1 hT_pos)
  have hterm1 : hF.delta / (D * (T : ℝ)) ≤ (4 / c) * ε := by
    rw [show hF.delta / (D * (T : ℝ)) = (4 / c) * (c * hF.delta * Real.sqrt (d : ℝ) *
        Real.sqrt lam) / ((1 - β) * Real.sqrt ε * (T : ℝ)) by rw [hD]; field_simp
          [h1β_pos.ne', hsqrt_ε.ne', hsqrt_d.ne', hsqrt_lam.ne', hT_pos.ne', hc.ne']]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_iff₀
      (mul_pos hε hsqrt_ε)).1 hT_ge1) (by positivity)) (by positivity)).trans_eq
      (by field_simp [h1β_pos.ne', hsqrt_ε.ne', hT_pos.ne'])
  have hterm2 : (6 * l1Norm Gvec + 5 * l1Norm σvec) / ((1 - β) * (T : ℝ)) ≤
      (l1Norm (Gvec + σvec) / (2 * C)) * ε := ((div_le_div_of_nonneg_right (show 6 * l1Norm Gvec +
    5 * l1Norm σvec ≤ 6 * l1Norm (Gvec + σvec) by rw [hl1_eq]; linarith [l1Norm_nonneg σvec])
    (mul_pos h1β_pos hT_pos).le).trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
      (l1Norm_nonneg _)) (by positivity) hT_ge2)).trans_eq (by field_simp [hC.ne', hε.ne']; ring)
  have hterm3 : (4 * l1Norm Gvec + 5 * l1Norm σvec) * Real.sqrt (1 - β) ≤
      (l1Norm (Gvec + σvec) / (2 * C)) * ε := by
    rw [hsqrt_1β]; exact (mul_le_mul_of_nonneg_right (show 4 * l1Norm Gvec + 5 * l1Norm σvec ≤
      5 * l1Norm (Gvec + σvec) by rw [hl1_eq]; linarith [l1Norm_nonneg Gvec])
      (by positivity)).trans_eq (by field_simp [hC.ne']; ring)
  have hterm4 : 2 * lam * (d : ℝ) * D ^ 2 / (1 - β) ^ 2 = (1 / 8 : ℝ) * ε := by
    rw [hD, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hε.le,
      Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hlam.le]
    field_simp [h1β_pos.ne', hlam.ne', (Nat.cast_pos (α := ℝ).2 hd).ne']; ring
  exact (hmaster.trans (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3)
    hterm4.le)).trans_eq (by field_simp [hC.ne', hc.ne']; ring)

/-- **Main Coordinate Theorem `\label{thm:coordinate}` with the paper's exact parameters**:
yields averaged expected `(λ, (9 / 8 + l1Norm (Gvec + σvec) / C) ε)`-`L₁`-stationarity. -/
theorem coordinate_clippedAdam_stationarity_paper_params
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (hd : 0 < d)
    {lam C ε β D : ℝ} (hlam : 0 < lam) (hC : 0 < C) (hε : 0 < ε) (hεC : ε < 10 * C)
    (hβ : β = 1 - (ε / (10 * C)) ^ 2)
    (hD : D = (1 - β) * Real.sqrt ε / (4 * Real.sqrt (d : ℝ) * Real.sqrt lam)) {T : ℕ}
    (hT : (1 - β)⁻¹ * max (4 * hF.delta * Real.sqrt (d : ℝ) * Real.sqrt lam / (ε * Real.sqrt ε))
        (12 * C / ε) ≤ (T : ℝ)) :
    (∑ k ∈ Finset.range T, ∫ ω, regStationNormL1 lam F
        (o2ncXBar x₀ stoGrad β (clippedAdamAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      (9 / 8 + l1Norm (Gvec + σvec) / C) * ε :=
  (coordinate_clippedAdam_stationarity_aux hF hd hlam hC hε hεC (by norm_num : (0 : ℝ) < 4)
    hβ hD hT).trans_eq (by ring)

/-- **Main Coordinate Theorem `\label{thm:coordinate}` (repaired horizon)**: tightening the first
branch of `T` from `4` to `8` achieves `(1 + l1Norm (Gvec + σvec) / C) ε`. -/
theorem coordinate_clippedAdam_stationarity
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (hd : 0 < d)
    {lam C ε β D : ℝ} (hlam : 0 < lam) (hC : 0 < C) (hε : 0 < ε) (hεC : ε < 10 * C)
    (hβ : β = 1 - (ε / (10 * C)) ^ 2)
    (hD : D = (1 - β) * Real.sqrt ε / (4 * Real.sqrt (d : ℝ) * Real.sqrt lam)) {T : ℕ}
    (hT : (1 - β)⁻¹ * max (8 * hF.delta * Real.sqrt (d : ℝ) * Real.sqrt lam / (ε * Real.sqrt ε))
        (12 * C / ε) ≤ (T : ℝ)) :
    (∑ k ∈ Finset.range T, ∫ ω, regStationNormL1 lam F
        (o2ncXBar x₀ stoGrad β (clippedAdamAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      (1 + l1Norm (Gvec + σvec) / C) * ε :=
  (coordinate_clippedAdam_stationarity_aux hF hd hlam hC hε hεC (by norm_num : (0 : ℝ) < 8)
    hβ hD hT).trans (by nlinarith)

/-! ### Optimal Complexity and Section 6.3 Comparison -/

private lemma rpow_seven_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (7 / 2 : ℝ) = x ^ 3 * Real.sqrt x := by
  rw [show (7 / 2 : ℝ) = 3 + 1 / 2 by norm_num, Real.rpow_add hx,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Real.sqrt_eq_rpow]

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private lemma large_lam_branch_le {A B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hdom : 9 * A ^ 2 * ε ≤ 8 * B ^ 2) :
    24 * A ^ 3 / ε ^ 3 ≤ 16 * Real.sqrt 2 * A ^ 2 * B / ε ^ (7 / 2 : ℝ) := by
  have hsqrt_le : 3 * A * Real.sqrt ε ≤ 2 * Real.sqrt 2 * B :=
    nonneg_le_nonneg_of_sq_le_sq (by positivity) <| by
      nlinarith [Real.sq_sqrt hε.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [rpow_seven_halves_eq hε, div_le_div_iff₀ (pow_pos hε 3) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ 8 * A ^ 2 * ε ^ 3)]

/-- **Optimal iteration complexity**: choosing `C = l1Norm (Gvec + σvec)`
at target `ε / 2` gives `T ≤ 1 + 400 * max(16 √2 ‖G + σ‖₁² Δ √d √λ / ε^(7/2), 24 ‖G + σ‖₁³ / ε³)`
achieving averaged expected `(λ, ε)`-`L₁`-stationarity. -/
theorem coordinate_clippedAdam_optimal_complexity
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (hd : 0 < d)
    {lam ε : ℝ} (hL1 : 0 < l1Norm (Gvec + σvec)) (hlam : 0 < lam) (hε : 0 < ε)
    (hε_lt : ε < 20 * l1Norm (Gvec + σvec)) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧ (T : ℝ) ≤ 1 + 400 * max
        (16 * Real.sqrt 2 * l1Norm (Gvec + σvec) ^ 2 * hF.delta * Real.sqrt (d : ℝ) *
          Real.sqrt lam / ε ^ (7 / 2 : ℝ)) (24 * l1Norm (Gvec + σvec) ^ 3 / ε ^ 3) ∧
      (∑ k ∈ Finset.range T, ∫ ω, regStationNormL1 lam F
          (o2ncXBar x₀ stoGrad β (clippedAdamAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        ε := by
  let C := l1Norm (Gvec + σvec); let ε' := ε / 2; have hε'_pos : 0 < ε' := by positivity
  have hε'C : ε' < 10 * C := by dsimp [ε', C]; linarith
  let β := 1 - (ε' / (10 * C)) ^ 2
  let D := (1 - β) * Real.sqrt ε' / (4 * Real.sqrt (d : ℝ) * Real.sqrt lam)
  let B₁ := 16 * Real.sqrt 2 * C ^ 2 * hF.delta * Real.sqrt (d : ℝ) * Real.sqrt lam /
    ε ^ (7 / 2 : ℝ); let B₂ := 24 * C ^ 3 / ε ^ 3; let T₀ := 400 * max B₁ B₂
  obtain ⟨hβ0, hβ1, h1β_pos, hD_pos⟩ := coord_beta_D_pos_of_params hd hlam hL1 hε'_pos hε'C rfl rfl
  have hinv : (1 - β)⁻¹ = 100 * C ^ 2 / ε' ^ 2 := by
    rw [show 1 - β = (ε' / (10 * C)) ^ 2 by dsimp [β]; ring]
    field_simp [hε'_pos.ne', hL1.ne']; ring
  have hT₀_eq : (1 - β)⁻¹ * max (8 * hF.delta * Real.sqrt (d : ℝ) * Real.sqrt lam /
      (ε' * Real.sqrt ε')) (12 * C / ε') = T₀ := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 h1β_pos.le)]; dsimp [T₀]
    rw [mul_max_of_nonneg B₁ B₂ (by norm_num : (0 : ℝ) ≤ 400)]; congr 1
    · rw [hinv]; dsimp [B₁, ε']; rw [rpow_seven_halves_eq hε, Real.sqrt_div hε.le 2]
      field_simp [hε.ne', (Real.sqrt_pos.2 hε).ne', (Real.sqrt_pos.2 two_pos).ne']; ring
    · rw [hinv]; dsimp [B₂, ε']; field_simp [hε.ne']; ring
  have hT₀_pos : 0 < T₀ := mul_pos (by norm_num)
    (lt_of_lt_of_le (by dsimp [B₂]; positivity) (le_max_right _ _))
  exact ⟨Nat.ceil T₀, β, D, Nat.ceil_pos.2 hT₀_pos, hβ0, hβ1, hD_pos,
    by linarith [Nat.ceil_lt_add_one hT₀_pos.le], (coordinate_clippedAdam_stationarity hF hd hlam
      hL1 hε'_pos hε'C rfl rfl (hT₀_eq.symm ▸ Nat.le_ceil T₀)).trans_eq
        (by dsimp [C, ε']; rw [div_self hL1.ne']; ring)⟩

/-- **Optimal `λ ≳ ε` specialization of `\label{cor:coordinate}`**: when
`9 ‖G + σ‖₁² ε ≤ 8 Δ² d λ`, gives `O(‖G + σ‖₁² Δ d^(1/2) √λ ε^(-7/2))` complexity. -/
theorem coordinate_clippedAdam_optimal_complexity_large_lam
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (hd : 0 < d)
    {lam ε : ℝ} (hL1 : 0 < l1Norm (Gvec + σvec)) (hlam : 0 < lam) (hε : 0 < ε)
    (hε_lt : ε < 20 * l1Norm (Gvec + σvec))
    (hdom : 9 * l1Norm (Gvec + σvec) ^ 2 * ε ≤ 8 * hF.delta ^ 2 * (d : ℝ) * lam) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      (T : ℝ) ≤ 1 + 6400 * Real.sqrt 2 * l1Norm (Gvec + σvec) ^ 2 * hF.delta *
        Real.sqrt (d : ℝ) * Real.sqrt lam / ε ^ (7 / 2 : ℝ) ∧
      (∑ k ∈ Finset.range T, ∫ ω, regStationNormL1 lam F
          (o2ncXBar x₀ stoGrad β (clippedAdamAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        ε := by
  obtain ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le, hstat⟩ :=
    coordinate_clippedAdam_optimal_complexity hF hd hL1 hlam hε hε_lt
  have hB : 8 * hF.delta ^ 2 * (d : ℝ) * lam =
      8 * (hF.delta * Real.sqrt (d : ℝ) * Real.sqrt lam) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hlam.le]; ring
  rw [max_eq_left (by simpa [mul_assoc] using large_lam_branch_le (mul_nonneg (mul_nonneg
    hF.delta_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hε (hB ▸ hdom))] at hT_le
  exact ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le.trans_eq (by ring), hstat⟩

/-- **Non-coordinate global-learner `(λ, ε)`-`L₁`-stationarity complexity**: via
`global_discountedFTRL_optimal_complexity` at `(λ / √d, ε / √d)` and
`regStationNormL1_le_sqrt_mul_regStationNorm`. -/
theorem global_via_two_stationary_optimal_complexity
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (hd : 0 < d)
    {lam ε : ℝ} (hGσ : 0 < ‖Gvec‖ + ‖σvec‖) (hlam : 0 < lam) (hε : 0 < ε)
    (hε_lt : ε < 20 * Real.sqrt (d : ℝ) * (‖Gvec‖ + ‖σvec‖)) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧ (T : ℝ) ≤ 1 + 400 * max
        (16 * Real.sqrt 2 * (‖Gvec‖ + ‖σvec‖) ^ 2 * hF.delta * (d : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt lam / ε ^ (7 / 2 : ℝ)) (24 * (‖Gvec‖ + ‖σvec‖) ^ 3 * (d : ℝ) ^
            (3 / 2 : ℝ) / ε ^ 3) ∧
      (∑ k ∈ Finset.range T, ∫ ω, regStationNormL1 lam F
          (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        ε := by
  have _ := hF.isProb; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hsd := Real.sqrt_pos.2 hd_pos
  have hsd3 : Real.sqrt (d : ℝ) ^ 3 = (d : ℝ) ^ (3 / 2 : ℝ) := by
    rw [rpow_three_halves_eq hd_pos, pow_succ', Real.sq_sqrt hd_pos.le, mul_comm]
  obtain ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le, hstat⟩ := global_discountedFTRL_optimal_complexity
    hF.toAssump hGσ (div_pos hlam hsd) (div_pos hε hsd) ((div_lt_iff₀ hsd).2 (by linarith))
  have hb1 : 16 * Real.sqrt 2 * (‖Gvec‖ + ‖σvec‖) ^ 2 * hF.toAssump.delta * Real.sqrt (lam /
      Real.sqrt (d : ℝ)) / (ε / Real.sqrt (d : ℝ)) ^ (7 / 2 : ℝ) = 16 * Real.sqrt 2 * (‖Gvec‖ +
      ‖σvec‖) ^ 2 * hF.delta * (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam / ε ^ (7 / 2 : ℝ) := by
    rw [← hF.delta_eq_toAssump_delta, rpow_seven_halves_eq (div_pos hε hsd),
      rpow_seven_halves_eq hε, Real.sqrt_div hlam.le, Real.sqrt_div hε.le, ← hsd3]
    field_simp [hsd.ne', (Real.sqrt_pos.2 hsd).ne', hε.ne', (Real.sqrt_pos.2 hε).ne']
  have hb2 : 24 * (‖Gvec‖ + ‖σvec‖) ^ 3 / (ε / Real.sqrt (d : ℝ)) ^ 3 = 24 * (‖Gvec‖ + ‖σvec‖) ^ 3 *
      (d : ℝ) ^ (3 / 2 : ℝ) / ε ^ 3 := by
    rw [← hsd3, div_pow]; field_simp [hε.ne', hsd.ne']
  rw [hb1, hb2] at hT_le
  have hsum := (Finset.sum_le_sum (s := Finset.range T) fun k _ ↦ (integral_mono
    (integrable_regStationNormL1_o2ncXBar hF hlam.le β _ (measurable_scaleFreeFTRLAlg D) (k + 1))
    ((integrable_regStationNorm_o2ncXBar hF.toAssump (div_nonneg hlam.le hsd.le) β _
      (measurable_scaleFreeFTRLAlg D) (k + 1)).const_mul _)
    fun ω ↦ regStationNormL1_le_sqrt_mul_regStationNorm hd hlam.le F _).trans_eq
      (integral_const_mul _ _)).trans_eq (Finset.mul_sum (Finset.range T) _ _).symm
  exact ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le, (((div_le_div_of_nonneg_right hsum
    (Nat.cast_pos.2 hT).le).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hstat
      hsd.le)).trans_eq (mul_div_cancel₀ ε hsd.ne')⟩

/-- **`λ ≳ ε` specialization of `global_via_two_stationary_optimal_complexity`**: whenever
`9 (‖Gvec‖ + ‖σvec‖)² ε ≤ 8 Δ² λ`, gives `O((‖Gvec‖ + ‖σvec‖)² Δ d^(3/2) √λ ε^(-7/2))`
complexity. -/
theorem global_via_two_stationary_optimal_complexity_large_lam
    (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (hd : 0 < d)
    {lam ε : ℝ} (hGσ : 0 < ‖Gvec‖ + ‖σvec‖) (hlam : 0 < lam) (hε : 0 < ε)
    (hε_lt : ε < 20 * Real.sqrt (d : ℝ) * (‖Gvec‖ + ‖σvec‖))
    (hdom : 9 * (‖Gvec‖ + ‖σvec‖) ^ 2 * ε ≤ 8 * hF.delta ^ 2 * lam) :
    ∃ (T : ℕ) (β D : ℝ), 0 < T ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      (T : ℝ) ≤ 1 + 6400 * Real.sqrt 2 * (‖Gvec‖ + ‖σvec‖) ^ 2 * hF.delta *
        (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam / ε ^ (7 / 2 : ℝ) ∧
      (∑ k ∈ Finset.range T, ∫ ω, regStationNormL1 lam F
          (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
        ε := by
  obtain ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le, hstat⟩ :=
    global_via_two_stationary_optimal_complexity hF hd hGσ hlam hε hε_lt
  have hB : 8 * hF.delta ^ 2 * lam = 8 * (hF.delta * Real.sqrt lam) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam.le]; ring
  have hbr := mul_le_mul_of_nonneg_right (large_lam_branch_le (mul_nonneg hF.delta_nonneg
    (Real.sqrt_nonneg _)) hε (hB ▸ hdom)) (Real.rpow_nonneg (Nat.cast_nonneg d) (3 / 2 : ℝ))
  rw [show 24 * (‖Gvec‖ + ‖σvec‖) ^ 3 / ε ^ 3 * (d : ℝ) ^ (3 / 2 : ℝ) = 24 * (‖Gvec‖ + ‖σvec‖) ^ 3 *
      (d : ℝ) ^ (3 / 2 : ℝ) / ε ^ 3 by ring,
    show 16 * Real.sqrt 2 * (‖Gvec‖ + ‖σvec‖) ^ 2 * (hF.delta * Real.sqrt lam) / ε ^ (7 / 2 : ℝ) *
      (d : ℝ) ^ (3 / 2 : ℝ) = 16 * Real.sqrt 2 * (‖Gvec‖ + ‖σvec‖) ^ 2 * hF.delta *
      (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam / ε ^ (7 / 2 : ℝ) by ring] at hbr
  rw [max_eq_left hbr] at hT_le
  exact ⟨T, β, D, hT, hβ0, hβ1, hD, hT_le.trans_eq (by ring), hstat⟩

end CoordinateAnalysis

/-- **Section 6.3 heterogeneous-coordinate separation**: for sparse `Gvec = single 0 G₀` and
`σvec = single 0 σ₀`, `l1Norm (Gvec + σvec) = ‖Gvec‖ + ‖σvec‖`, so in the `λ ≳ ε` regime the
`clippedAdam` complexity scales as `d ^ (1 / 2)` vs `d ^ (3 / 2)` (ratio `d`). -/
theorem coordinate_vs_global_sparse_separation {d : ℕ} [NeZero d] {𝒵 : Type*}
    [MeasurableSpace 𝒵] {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G₀ σ₀ lam ε : ℝ}
    (hF : AssumpCoordinate F x₀ stoGrad ν (EuclideanSpace.single 0 G₀)
      (EuclideanSpace.single 0 σ₀))
    (hGσ : 0 < G₀ + σ₀) (hlam : 0 < lam) (hε : 0 < ε) (hε_lt : ε < 20 * (G₀ + σ₀))
    (hdom : 9 * (G₀ + σ₀) ^ 2 * ε ≤ 8 * hF.delta ^ 2 * lam) :
    let Gvec : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 G₀
    let σvec : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 σ₀
    let Bcoord := 6400 * Real.sqrt 2 * l1Norm (Gvec + σvec) ^ 2 * hF.delta *
      Real.sqrt (d : ℝ) * Real.sqrt lam / ε ^ (7 / 2 : ℝ)
    let Bglobal := 6400 * Real.sqrt 2 * (‖Gvec‖ + ‖σvec‖) ^ 2 * hF.delta *
      (d : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam / ε ^ (7 / 2 : ℝ)
    l1Norm (Gvec + σvec) = ‖Gvec‖ + ‖σvec‖ ∧
      (∃ (Tc : ℕ) (βc Dc : ℝ), 0 < Tc ∧ 0 < βc ∧ βc < 1 ∧ 0 < Dc ∧ (Tc : ℝ) ≤ 1 + Bcoord ∧
        (∑ k ∈ Finset.range Tc, ∫ ω, regStationNormL1 lam F (o2ncXBar x₀ stoGrad βc
          (clippedAdamAlg Dc) (k + 1) ω) ∂(o2ncMeasure ν)) / (Tc : ℝ) ≤ ε) ∧
      (∃ (Tg : ℕ) (βg Dg : ℝ), 0 < Tg ∧ 0 < βg ∧ βg < 1 ∧ 0 < Dg ∧ (Tg : ℝ) ≤ 1 + Bglobal ∧
        (∑ k ∈ Finset.range Tg, ∫ ω, regStationNormL1 lam F (o2ncXBar x₀ stoGrad βg
          (scaleFreeFTRLAlg Dg) (k + 1) ω) ∂(o2ncMeasure ν)) / (Tg : ℝ) ≤ ε) ∧
      Bglobal = (d : ℝ) * Bcoord ∧ Bglobal / Bcoord = (d : ℝ) := by
  dsimp only; let Gvec : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 G₀
  let σvec : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 σ₀
  have hG₀ : 0 ≤ G₀ := by simpa [Gvec, PiLp.single_apply] using hF.gradCoord_nonneg 0
  have hσ₀ : 0 ≤ σ₀ := by simpa [σvec, PiLp.single_apply] using hF.sigmaCoord_nonneg 0
  have hG_norm : ‖Gvec‖ = G₀ := by
    simp [Gvec, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hG₀]
  have hσ_norm : ‖σvec‖ = σ₀ := by
    simp [σvec, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hσ₀]
  have hl1_eq : l1Norm (Gvec + σvec) = G₀ + σ₀ := by
    rw [show Gvec + σvec = EuclideanSpace.single 0 (G₀ + σ₀) from (PiLp.single_add 2 0).symm,
      l1Norm_def, Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [EuclideanSpace.single, hi])
        (by simp)]; simp [EuclideanSpace.single, abs_of_nonneg (add_nonneg hG₀ hσ₀)]
  have hl1_2_eq : l1Norm (Gvec + σvec) = ‖Gvec‖ + ‖σvec‖ := by rw [hl1_eq, hG_norm, hσ_norm]
  have hd : 0 < d := NeZero.pos d; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hsqrt_d : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdom_c : 9 * l1Norm (Gvec + σvec) ^ 2 * ε ≤ 8 * hF.delta ^ 2 * (d : ℝ) * lam := by
    rw [hl1_eq]; exact hdom.trans (by nlinarith [mul_nonneg (sq_nonneg hF.delta) hlam.le, hd_ge1])
  have hdelta_pos : 0 < hF.delta := lt_of_le_of_ne hF.delta_nonneg fun h ↦ by
    have hsq : 0 < hF.delta ^ 2 := by nlinarith [sq_pos_of_pos hGσ]
    simp [← h] at hsq
  let Bcoord := 6400 * Real.sqrt 2 * l1Norm (Gvec + σvec) ^ 2 * hF.delta * Real.sqrt (d : ℝ) *
    Real.sqrt lam / ε ^ (7 / 2 : ℝ)
  let Bglobal := 6400 * Real.sqrt 2 * (‖Gvec‖ + ‖σvec‖) ^ 2 * hF.delta * (d : ℝ) ^ (3 / 2 : ℝ) *
    Real.sqrt lam / ε ^ (7 / 2 : ℝ)
  have hB_eq : Bglobal = (d : ℝ) * Bcoord := by
    dsimp [Bglobal, Bcoord]; rw [hl1_2_eq, rpow_three_halves_eq hd_pos]; ring
  have hBcoord_pos : 0 < Bcoord := by dsimp [Bcoord]; rw [hl1_eq]; positivity
  exact ⟨hl1_2_eq, coordinate_clippedAdam_optimal_complexity_large_lam hF hd (hl1_eq ▸ hGσ) hlam
    hε (hl1_eq ▸ hε_lt) hdom_c, global_via_two_stationary_optimal_complexity_large_lam hF hd
    (by rw [hG_norm, hσ_norm]; exact hGσ) hlam hε (by rw [← hl1_2_eq, hl1_eq]; nlinarith)
    (by rw [hG_norm, hσ_norm]; exact hdom), hB_eq,
    by change Bglobal / Bcoord = (d : ℝ); rw [hB_eq, mul_div_cancel_right₀ _ hBcoord_pos.ne']⟩

end Papers.arxiv_2405_18199

end
