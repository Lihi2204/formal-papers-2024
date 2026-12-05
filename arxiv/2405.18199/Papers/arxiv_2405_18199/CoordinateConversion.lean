module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v1), https://arxiv.org/abs/2405.18199v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18199.Conversion
public import Papers.arxiv_2405_18199.Stationarity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Coordinate-Wise Standing Assumptions and L1 Discounted-to-Nonconvex Conversion

Formalization of `\label{assump_coordinate}`, coordinate-wise trajectory moment and
martingale-difference bounds, `o2ncCoordComparator`, and the coordinate-wise conversion lemma from
Ahn and Cutkosky (`arXiv:2405.18199v1`), under standard Lean axioms. Source discrepancies: None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

private lemma measurable_coordEval {d : ℕ} (i : Fin d) :
    Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
  ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable

private lemma sum_smul_apply {d : ℕ} (n : ℕ) (w : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin d))
    (i : Fin d) : (∑ s ∈ Finset.range n, w s • v s) i = ∑ s ∈ Finset.range n, w s * v s i := by
  rw [← EuclideanSpace.basisFun_inner (Fin d) ℝ _ i, inner_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [real_inner_smul_right, EuclideanSpace.basisFun_inner]

private lemma integrable_coord_sq_of_norm_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin d)} (hm : Measurable f)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) (i : Fin d) : Integrable (fun ω ↦ f ω i ^ 2) μ :=
  hf.mono' (((measurable_coordEval i).comp hm).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f ω) i) 2)

private lemma integral_le_const_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {C : ℝ} (h0 : ∀ ω, 0 ≤ g ω) (hC : ∀ ω, g ω ≤ C) :
    ∫ ω, g ω ∂μ ≤ C :=
  (integral_mono_of_nonneg (Eventually.of_forall h0) (integrable_const C)
    (Eventually.of_forall hC)).trans (by rw [integral_const, probReal_univ, one_smul])

private lemma integral_sum_mul {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    (c : ι → ℝ) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, c i * f i ω ∂μ = ∑ i ∈ s, c i * ∫ ω, f i ω ∂μ := by
  rw [integral_finsetSum s fun i hi ↦ (hf i hi).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

private lemma integral_abs_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (h1 : Integrable (fun ω ↦ |f ω|) μ)
    (h2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hle : ∫ ω, f ω ^ 2 ∂μ ≤ C ^ 2) : ∫ ω, |f ω| ∂μ ≤ C := by
  have hsq : (∫ ω, |f ω| ∂μ) ^ 2 ≤ C ^ 2 :=
    (sq_integral_le_integral_sq h1 (by simpa [sq_abs] using h2)).trans (by simpa [sq_abs] using hle)
  nlinarith [integral_nonneg (μ := μ) fun ω ↦ abs_nonneg (f ω)]

private lemma sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    field_simp [sub_ne_zero.2 hr1.ne, (sub_pos.2 hr1).ne']; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (sub_pos.2 hr1).le

private lemma mul_sum_geom_le {β C : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC : 0 ≤ C) (T : ℕ) :
    β * (∑ j ∈ Finset.range T, β ^ j) * C ≤ C / (1 - β) :=
  (mul_le_mul_of_nonneg_right (mul_le_mul hβ1.le (sum_geom_le hβ0 hβ1 T)
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hβ0 _) zero_le_one) hC).trans_eq (by ring)

/-! ### Coordinate-Wise Standing Assumptions (`assump_coordinate`) -/

/-- Coordinate-wise standing assumptions with per-coordinate
Lipschitz bounds `Gvec i` and variance bounds `σvec i`. -/
structure AssumpCoordinate {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (ν : Measure 𝒵) (Gvec σvec : EuclideanSpace ℝ (Fin d)) : Prop where
  isProb : IsProbabilityMeasure ν
  differentiable : Differentiable ℝ F
  bddBelow : BddBelow (Set.range F)
  wellBehaved : ∀ x y, F y - F x = ∫ t in (0 : ℝ)..1, ⟪gradient F (x + t • (y - x)), y - x⟫
  gradCoord_nonneg : ∀ i, 0 ≤ Gvec i
  gradCoord_le : ∀ x i, |gradient F x i| ≤ Gvec i
  measurable_stoGrad : Measurable (Function.uncurry stoGrad)
  sigmaCoord_nonneg : ∀ i, 0 ≤ σvec i
  memLp_stoGrad_sub : ∀ x, MemLp (fun r ↦ stoGrad x r - gradient F x) 2 ν
  integral_stoGrad_coord : ∀ x i, ∫ r, stoGrad x r i ∂ν = gradient F x i
  integral_sq_sub_coord_le : ∀ x i, ∫ r, (stoGrad x r i - gradient F x i) ^ 2 ∂ν ≤ σvec i ^ 2

/-! ### Coordinate-Wise Comparator Sequence (`o2ncCoordComparator`) -/

/-- Coordinate-wise optimal comparator `u_n[i] = -D * S_i / |S_i|` targeting
`S_i = ∑ s < n, β ^ (n - 1 - s) * ∂_i F(x_{s+1})` (auto-zero when `S_i = 0`). -/
def o2ncCoordComparator {d : ℕ} (D β : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    -(D * (∑ s ∈ Finset.range n, β ^ (n - 1 - s) * gradient F (xs (s + 1)) i) /
      |∑ s ∈ Finset.range n, β ^ (n - 1 - s) * gradient F (xs (s + 1)) i|)

/-- Coordinate evaluation of `o2ncCoordComparator`. -/
@[simp] theorem o2ncCoordComparator_apply {d : ℕ} (D β : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin d) :
    o2ncCoordComparator D β F xs n i =
      -(D * (∑ s ∈ Finset.range n, β ^ (n - 1 - s) * gradient F (xs (s + 1)) i) /
        |∑ s ∈ Finset.range n, β ^ (n - 1 - s) * gradient F (xs (s + 1)) i|) := rfl

/-- Per-coordinate bound `|o2ncCoordComparator D β F xs n i| ≤ D` for `0 ≤ D`. -/
theorem abs_o2ncCoordComparator_le {d : ℕ} {D : ℝ} (hD : 0 ≤ D) (β : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (xs : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin d) :
    |o2ncCoordComparator D β F xs n i| ≤ D := by
  let S := ∑ s ∈ Finset.range n, β ^ (n - 1 - s) * gradient F (xs (s + 1)) i
  change |-(D * S / |S|)| ≤ D; rw [abs_neg, abs_div, abs_mul, abs_abs, abs_of_nonneg hD]
  exact if hS : |S| = 0 then by simp [hS, hD] else by rw [mul_div_cancel_right₀ D hS]

/-- Euclidean norm bound `‖o2ncCoordComparator D β F xs n‖ ≤ √d * D` for `0 ≤ D`. -/
theorem norm_o2ncCoordComparator_le {d : ℕ} {D : ℝ} (hD : 0 ≤ D) (β : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (xs : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖o2ncCoordComparator D β F xs n‖ ≤ Real.sqrt (d : ℝ) * D :=
  nonneg_le_nonneg_of_sq_le_sq (by positivity) (by
    simpa [sq] using (show ‖o2ncCoordComparator D β F xs n‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * D) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      refine (Finset.sum_le_sum (g := fun _ ↦ D ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_o2ncCoordComparator_le hD β F xs n i) 2))

/-- Exact pairing identity `⟪∑ s < n, β ^ (n - 1 - s) • ∇F(x_{s+1}), u_n⟫ = -D * l1Norm (...)`. -/
theorem inner_sum_o2ncCoordComparator_eq {d : ℕ} (D β : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (xs : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ⟪∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1)),
        o2ncCoordComparator D β F xs n⟫ =
      -D * l1Norm (∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1))) := by
  let S := ∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1))
  change ⟪S, o2ncCoordComparator D β F xs n⟫ = -D * l1Norm S
  rw [PiLp.inner_apply, l1Norm_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hSi : S i = _ :=
    sum_smul_apply n (fun s ↦ β ^ (n - 1 - s)) (fun s ↦ gradient F (xs (s + 1))) i
  simp only [RCLike.inner_apply, conj_trivial, o2ncCoordComparator_apply, ← hSi]
  exact if h0 : S i = 0 then by simp [h0] else by field_simp [abs_ne_zero.2 h0]; rw [sq_abs]

/-- Borel measurability of `ω ↦ o2ncCoordComparator D β F (fun s ↦ o2ncX ... s ω) n`. -/
theorem measurable_o2ncCoordComparator_o2nc {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (D β : ℝ) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad))
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (n : ℕ) :
    Measurable (fun ω ↦ o2ncCoordComparator D β F (fun s ↦ o2ncX x₀ stoGrad β alg s ω) n) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  have hm_S := Finset.measurable_sum (Finset.range n) fun s _ ↦
    (measurable_const (a := β ^ (n - 1 - s))).mul ((measurable_coordEval i).comp
      ((measurable_gradient_of_differentiable hF).comp
        (measurable_o2ncX x₀ stoGrad β alg halg hsto (s + 1))))
  exact ((measurable_const.mul hm_S).div hm_S.norm).neg

section WithAssumpCoordinate

variable {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
  {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
  {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
  {ν : Measure 𝒵} {Gvec σvec : EuclideanSpace ℝ (Fin d)}

namespace AssumpCoordinate

private lemma integrable_stoGrad_aux (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (stoGrad x) ν := by
  have _ := hF.isProb
  convert ((hF.memLp_stoGrad_sub x).integrable one_le_two).add
    (integrable_const (gradient F x)) using 1; funext r; simp

private lemma integrable_stoGrad_coord_aux (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : Integrable (fun r ↦ stoGrad x r i) ν :=
  ((innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).integrable_comp
    (hF.integrable_stoGrad_aux x)).congr (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [innerSL_apply_apply, EuclideanSpace.basisFun_inner])

private lemma integrable_sq_sub_coord_aux (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Integrable (fun r ↦ (stoGrad x r i - gradient F x i) ^ 2) ν := by
  simpa [PiLp.sub_apply] using integrable_coord_sq_of_norm_sq
    ((hF.measurable_stoGrad.comp ((measurable_const (a := x)).prodMk measurable_id)).sub
      measurable_const) ((memLp_two_iff_integrable_sq_norm
        (hF.memLp_stoGrad_sub x).aestronglyMeasurable).1 (hF.memLp_stoGrad_sub x)) i

/-- Vector-valued unbiasedness `∫ r, stoGrad x r ∂ν = gradient F x` deduced coordinate-wise. -/
theorem integral_stoGrad (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    (x : EuclideanSpace ℝ (Fin d)) : ∫ r, stoGrad x r ∂ν = gradient F x := by
  ext i; let e := EuclideanSpace.basisFun (Fin d) ℝ i
  have hev : ∀ v : EuclideanSpace ℝ (Fin d), innerSL ℝ e v = v i := fun _ ↦ by
    rw [innerSL_apply_apply, EuclideanSpace.basisFun_inner]
  rw [← hev, ← (innerSL ℝ e).integral_comp_comm (hF.integrable_stoGrad_aux x)]
  simpa only [hev] using hF.integral_stoGrad_coord x i

/-- Coordinate-wise assumptions imply `Assump` with `G = ‖Gvec‖` and `σ = ‖σvec‖`. -/
theorem toAssump (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) :
    Assump F x₀ stoGrad ν ‖Gvec‖ ‖σvec‖ where
  isProb := hF.isProb; differentiable := hF.differentiable; bddBelow := hF.bddBelow
  wellBehaved := hF.wellBehaved; gradNorm_nonneg := norm_nonneg Gvec
  gradNorm_le x := nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by
    simpa [sq] using (show ‖gradient F x‖ ^ 2 ≤ ‖Gvec‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hF.gradCoord_nonneg i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF.gradCoord_le x i) 2))
  measurable_stoGrad := hF.measurable_stoGrad; sigma_nonneg := norm_nonneg σvec
  memLp_stoGrad_sub := hF.memLp_stoGrad_sub; integral_stoGrad := hF.integral_stoGrad
  integral_norm_sq_sub_le x := by
    simp_rw [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hF.integrable_sq_sub_coord_aux x i)]
    exact Finset.sum_le_sum fun i _ ↦ hF.integral_sq_sub_coord_le x i

/-- Initial suboptimality gap `Δ := F x₀ - inf_x F x`. -/
def delta (_hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) : ℝ := F x₀ - sInf (Set.range F)

/-- Definitional formula for `AssumpCoordinate.delta`. -/
theorem delta_def (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) :
    hF.delta = F x₀ - sInf (Set.range F) := rfl

/-- `AssumpCoordinate.delta` agrees with `hF.toAssump.delta`. -/
theorem delta_eq_toAssump_delta (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) :
    hF.delta = hF.toAssump.delta := rfl

/-- Nonnegativity of `AssumpCoordinate.delta`. -/
theorem delta_nonneg (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) : 0 ≤ hF.delta :=
  hF.toAssump.delta_nonneg

/-- Square-integrability of `r ↦ stoGrad x r i ^ 2` under `ν`. -/
theorem integrable_sq_stoGrad_coord (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : Integrable (fun r ↦ stoGrad x r i ^ 2) ν :=
  integrable_coord_sq_of_norm_sq
    (hF.measurable_stoGrad.comp ((measurable_const (a := x)).prodMk measurable_id))
    (hF.toAssump.integrable_norm_sq_stoGrad x) i

/-- Coordinate-wise second-moment bound `E[stoGrad x r i ^ 2] ≤ Gvec i ^ 2 + σvec i ^ 2`. -/
theorem integral_sq_stoGrad_coord_le (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∫ r, stoGrad x r i ^ 2 ∂ν ≤ Gvec i ^ 2 + σvec i ^ 2 := by
  have _ := hF.isProb; have hc := hF.integrable_stoGrad_coord_aux x i
  have hsub := hF.integrable_sq_sub_coord_aux x i
  have hcr : Integrable (fun r ↦ (2 * gradient F x i) * (stoGrad x r i - gradient F x i)) ν :=
    (hc.sub (integrable_const _)).const_mul _
  have h12 : Integrable (fun r ↦ (stoGrad x r i - gradient F x i) ^ 2 +
      (2 * gradient F x i) * (stoGrad x r i - gradient F x i)) ν := hsub.add hcr
  have hcr0 : ∫ r, (2 * gradient F x i) * (stoGrad x r i - gradient F x i) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub hc (integrable_const _), hF.integral_stoGrad_coord x i,
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  rw [show (fun r ↦ stoGrad x r i ^ 2) = fun r ↦ ((stoGrad x r i - gradient F x i) ^ 2 +
        (2 * gradient F x i) * (stoGrad x r i - gradient F x i)) + gradient F x i ^ 2 by
      funext r; ring, integral_add h12 (integrable_const _), integral_add hsub hcr, hcr0, add_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [hF.integral_sq_sub_coord_le x i,
    sq_abs (gradient F x i) ▸ pow_le_pow_left₀ (abs_nonneg _) (hF.gradCoord_le x i) 2]

/-- Coordinate-wise first-moment bound `E[|stoGrad x r i|] ≤ Gvec i + σvec i`. -/
theorem integral_abs_stoGrad_coord_le (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ∫ r, |stoGrad x r i| ∂ν ≤ Gvec i + σvec i := by
  have _ := hF.isProb
  exact integral_abs_le_of_sq_le (add_nonneg (hF.gradCoord_nonneg i) (hF.sigmaCoord_nonneg i))
    (hF.integrable_stoGrad_coord_aux x i).norm (hF.integrable_sq_stoGrad_coord x i)
    ((hF.integral_sq_stoGrad_coord_le x i).trans
      (by nlinarith [hF.gradCoord_nonneg i, hF.sigmaCoord_nonneg i]))

end AssumpCoordinate

/-- Positive heterogeneous non-vacuity witness for `AssumpCoordinate` on `EuclideanSpace ℝ (Fin 2)`
with nonconvex `F(x) = sin(x₀) + 10 sin(x₁)`, uniform Rademacher noise on `Bool × Bool`,
distinct `Gvec 0 ≠ Gvec 1`, `σvec 0 ≠ σvec 1`, and strictly positive `0 < hF.delta`. -/
theorem exists_nondegenerate_assumpCoordinate :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (stoGrad : EuclideanSpace ℝ (Fin 2) → Bool × Bool → EuclideanSpace ℝ (Fin 2))
      (ν : Measure (Bool × Bool)) (Gvec σvec : EuclideanSpace ℝ (Fin 2))
      (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec),
      0 < Gvec 0 ∧ 0 < Gvec 1 ∧ Gvec 0 ≠ Gvec 1 ∧ 0 < σvec 0 ∧ 0 < σvec 1 ∧ σvec 0 ≠ σvec 1 ∧
      0 < hF.delta ∧ ¬ConvexOn ℝ Set.univ F := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sin (x 0) + 10 * Real.sin (x 1)
  let Gvec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 10]
  let σvec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3]
  let noise : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun r ↦
    WithLp.toLp 2 ![if r.1 then (1 : ℝ) else -1, if r.2 then (3 : ℝ) else -3]
  let stoGrad (x : EuclideanSpace ℝ (Fin 2)) (r : Bool × Bool) := gradient F x + noise r
  let ν : Measure (Bool × Bool) := (4⁻¹ : ℝ≥0∞) • Measure.count
  have hν : IsProbabilityMeasure ν := ⟨by
    simp [ν, Measure.count_apply_finite _ Set.finite_univ, ENNReal.inv_mul_cancel]⟩
  have hintν (f : Bool × Bool → ℝ) : ∫ r, f r ∂ν = 4⁻¹ * ∑ r : Bool × Bool, f r := by
    rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [ν, Measure.real, Measure.count_singleton', ENNReal.toReal_inv]
  have hFgrad (x) : HasGradientAt F (WithLp.toLp 2 ![Real.cos (x 0), 10 * Real.cos (x 1)]) x :=
    hasGradientAt_iff_hasFDerivAt.2 (by
      have hp (i : Fin 2) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
          (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)) x := by
        convert (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)).hasFDerivAt using 1
        funext y; exact (EuclideanSpace.basisFun_inner (Fin 2) ℝ y i).symm
      convert (hp 0).sin.add ((hp 1).sin.const_mul (10 : ℝ)) using 1
      ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring)
  have hFdiff : Differentiable ℝ F := fun x ↦ (hFgrad x).differentiableAt
  have hgrad_eq (x) : gradient F x = WithLp.toLp 2 ![Real.cos (x 0), 10 * Real.cos (x 1)] :=
    (hFgrad x).gradient
  have hgrad_cont : Continuous (gradient F) := (funext hgrad_eq).symm ▸
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hAssump : AssumpCoordinate F 0 stoGrad ν Gvec σvec := by
    refine ⟨hν, hFdiff, ⟨-11, forall_mem_range.2 fun x ↦ by
        linarith [Real.neg_one_le_sin (x 0), Real.neg_one_le_sin (x 1)]⟩,
      wellBehaved_of_continuous_grad hFdiff hgrad_cont,
      fun i ↦ by fin_cases i <;> norm_num [Gvec], fun x i ↦ ?_,
      (hgrad_cont.measurable.comp measurable_fst).add
        ((measurable_of_finite noise).comp measurable_snd),
      fun i ↦ by fin_cases i <;> norm_num [σvec], fun x ↦ ?_, fun x i ↦ ?_,
      fun x i ↦ by rw [hintν]; fin_cases i <;> simp [stoGrad, noise, σvec]⟩
    · fin_cases i
      · simpa [hgrad_eq, Gvec] using Real.abs_cos_le_one (x 0)
      · simp [hgrad_eq, Gvec, abs_mul]; linarith [Real.abs_cos_le_one (x 1)]
    · exact MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 4
        (Eventually.of_forall fun ⟨a, b⟩ ↦ by
          simp only [stoGrad, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two, noise]
          cases a <;> cases b <;> exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    · rw [hintν]; fin_cases i <;> simp [Fintype.sum_prod_type, stoGrad, noise] <;> ring
  have hdelta_pos : 0 < hAssump.delta := by
    have hle := hAssump.toAssump.sub_apply_le_delta (WithLp.toLp 2 ![-Real.pi / 2, -Real.pi / 2])
    rw [hAssump.delta_eq_toAssump_delta]; simp [F, neg_div, Real.sin_pi_div_two] at hle; linarith
  have hnonconv : ¬ConvexOn ℝ Set.univ F := fun hc ↦ by
    have h := hc.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (Set.mem_univ (WithLp.toLp 2 ![Real.pi, 0]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp [F, inv_mul_eq_div, Real.sin_pi_div_two] at h; linarith
  refine ⟨F, 0, stoGrad, ν, Gvec, σvec, hAssump, ?_, ?_, ?_, ?_, ?_, ?_, hdelta_pos, hnonconv⟩ <;>
    norm_num [Gvec, σvec]

/-! ### Coordinate-Wise Trajectory Moment and Martingale-Difference Bounds -/

private lemma integral_o2ncG_step_le (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ)
    (hφ_meas : Measurable (Function.uncurry φ)) (hφ_nn : ∀ x v, 0 ≤ φ x v)
    (hφ_int : Integrable (fun ω ↦ φ (o2ncX x₀ stoGrad β alg (k + 1) ω)
      (o2ncG x₀ stoGrad β alg k ω)) (o2ncMeasure ν))
    (hφ_le : ∀ x, ∫ r, φ x (stoGrad x r) ∂ν ≤ C) :
    ∫ ω, φ (o2ncX x₀ stoGrad β alg (k + 1) ω) (o2ncG x₀ stoGrad β alg k ω)
      ∂(o2ncMeasure ν) ≤ C := by
  have _ := hF.isProb; have _ := isProbabilityMeasure_expMeasure one_pos
  let xFac (h : Fin k → ℝ × 𝒵) (α : ℝ) :=
    (o2ncPrefix x₀ stoGrad β alg k h).1 + α • o2ncZPast x₀ stoGrad β alg k h
  have hm_x : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ xFac q.1 q.2.1) :=
    (measurable_fst.comp ((measurable_o2ncPrefix x₀ stoGrad β alg halg hF.measurable_stoGrad k).comp
      measurable_fst)).add ((measurable_fst.comp measurable_snd).smul
      ((measurable_o2ncZPast x₀ stoGrad β alg halg hF.measurable_stoGrad k).comp measurable_fst))
  let f h α r := φ (xFac h α) (stoGrad (xFac h α) r)
  have hm : AEStronglyMeasurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ f q.1 q.2.1 q.2.2)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
    (hφ_meas.comp (hm_x.prodMk (hF.measurable_stoGrad.comp
      (hm_x.prodMk (measurable_snd.comp measurable_snd))))).aestronglyMeasurable
  have heq : (fun ω ↦ φ (o2ncX x₀ stoGrad β alg (k + 1) ω) (o2ncG x₀ stoGrad β alg k ω)) =
      fun ω ↦ f (o2ncPast k ω) (ω k).1 (ω k).2 := by
    ext ω; simp only [f, xFac, o2ncG_eq, o2ncX_succ_eq_factor]
  rw [heq, integral_past_alpha_noise k hm (heq ▸ hφ_int)]
  exact integral_le_const_of_nonneg
    (fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ hφ_nn _ _)
    fun ω ↦ integral_le_const_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ hφ_nn _ _)
      fun α ↦ hφ_le (xFac (o2ncPast k ω) α)

/-- Square-integrability of `o2ncG ... k ω i ^ 2` under `o2ncMeasure ν`. -/
theorem integrable_sq_o2ncG_coord (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) (i : Fin d) :
    Integrable (fun ω ↦ o2ncG x₀ stoGrad β alg k ω i ^ 2) (o2ncMeasure ν) :=
  integrable_coord_sq_of_norm_sq (measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad k)
    (integrable_norm_sq_o2ncG hF.toAssump β alg halg k) i

/-- Coordinate-wise second-moment bound `E[g_k[i]^2] ≤ Gvec i ^ 2 + σvec i ^ 2`. -/
theorem integral_sq_o2ncG_coord_le (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) (i : Fin d) :
    ∫ ω, o2ncG x₀ stoGrad β alg k ω i ^ 2 ∂(o2ncMeasure ν) ≤ Gvec i ^ 2 + σvec i ^ 2 :=
  integral_o2ncG_step_le hF β alg halg k (fun _ v ↦ v i ^ 2) (Gvec i ^ 2 + σvec i ^ 2)
    (((measurable_coordEval i).comp measurable_snd).pow_const 2) (fun _ _ ↦ sq_nonneg _)
    (integrable_sq_o2ncG_coord hF β alg halg k i) (fun x ↦ hF.integral_sq_stoGrad_coord_le x i)

/-- Integrability of `|o2ncG ... k ω i|` under `o2ncMeasure ν`. -/
theorem integrable_abs_o2ncG_coord (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) (i : Fin d) :
    Integrable (fun ω ↦ |o2ncG x₀ stoGrad β alg k ω i|) (o2ncMeasure ν) :=
  (integrable_norm_o2ncG hF.toAssump β alg halg k).mono' ((measurable_coordEval i).comp
    (measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad k)).norm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (o2ncG x₀ stoGrad β alg k ω) i)

/-- Coordinate-wise first-moment bound `E[|g_k[i]|] ≤ Gvec i + σvec i`. -/
theorem integral_abs_o2ncG_coord_le (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) (i : Fin d) :
    ∫ ω, |o2ncG x₀ stoGrad β alg k ω i| ∂(o2ncMeasure ν) ≤ Gvec i + σvec i :=
  integral_o2ncG_step_le hF β alg halg k (fun _ v ↦ |v i|) (Gvec i + σvec i)
    ((measurable_coordEval i).comp measurable_snd).norm (fun _ _ ↦ abs_nonneg _)
    (integrable_abs_o2ncG_coord hF β alg halg k i) (fun x ↦ hF.integral_abs_stoGrad_coord_le x i)

private lemma memLp_sub_o2ncG_coord (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (s : ℕ) (i : Fin d) :
    MemLp (fun ω ↦ gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) i -
      o2ncG x₀ stoGrad β alg s ω i) 2 (o2ncMeasure ν) := by
  have hm := ((measurable_gradient_of_differentiable hF.differentiable).comp
    (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad (s + 1))).sub
    (measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad s)
  refine (memLp_two_iff_integrable_sq ((measurable_coordEval i).comp hm).aestronglyMeasurable).2 ?_
  simpa [PiLp.sub_apply] using
    integrable_coord_sq_of_norm_sq hm (integrable_norm_sq_sub_o2ncG hF.toAssump β alg halg s) i

private lemma integral_sq_sub_o2ncG_coord_le (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    (β : ℝ) (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (s : ℕ) (i : Fin d) :
    ∫ ω, (gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) i -
      o2ncG x₀ stoGrad β alg s ω i) ^ 2 ∂(o2ncMeasure ν) ≤ σvec i ^ 2 :=
  integral_o2ncG_step_le hF β alg halg s (fun x v ↦ (gradient F x i - v i) ^ 2) (σvec i ^ 2)
    ((((measurable_coordEval i).comp
      ((measurable_gradient_of_differentiable hF.differentiable).comp measurable_fst)).sub
      ((measurable_coordEval i).comp measurable_snd)).pow_const 2) (fun _ _ ↦ sq_nonneg _)
    (memLp_sub_o2ncG_coord hF β alg halg s i).integrable_sq fun x ↦ by
      simpa [show ∀ r, (gradient F x i - stoGrad x r i) ^ 2 =
        (stoGrad x r i - gradient F x i) ^ 2 from fun _ ↦ by ring]
        using hF.integral_sq_sub_coord_le x i

/-- Coordinate-wise martingale-difference bound: for `0 ≤ β < 1`, `n : ℕ`, and `i : Fin d`,
`E[(∑ s < n, β ^ (n - 1 - s) * (∂_i F(x_{s+1}) - g_s[i])) ^ 2] ≤ σvec i ^ 2 / (1 - β ^ 2)`. -/
theorem integral_sum_sub_o2ncG_coord_sq_le (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (n : ℕ) (i : Fin d) :
    ∫ ω, (∑ s ∈ Finset.range n, β ^ (n - 1 - s) *
      (gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) i -
        o2ncG x₀ stoGrad β alg s ω i)) ^ 2 ∂(o2ncMeasure ν) ≤ σvec i ^ 2 / (1 - β ^ 2) := by
  have _ := hF.isProb; let μ := o2ncMeasure ν
  let e s ω := gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) i - o2ncG x₀ stoGrad β alg s ω i
  have hm_grad := measurable_gradient_of_differentiable hF.differentiable
  have hm_e : ∀ s, Measurable (e s) := fun s ↦ ((measurable_coordEval i).comp (hm_grad.comp
    (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad (s + 1)))).sub
    ((measurable_coordEval i).comp (measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad s))
  have hint_prod : ∀ s j, Integrable (fun ω ↦ e s ω * e j ω) μ := fun s j ↦
    (((memLp_sub_o2ncG_coord hF β alg halg s i).integrable_sq.add
      (memLp_sub_o2ncG_coord hF β alg halg j i).integrable_sq).div_const 2).mono'
      ((hm_e s).mul (hm_e j)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply, e]
        nlinarith [sq_nonneg (|e s ω| - |e j ω|), sq_abs (e s ω), sq_abs (e j ω)])
  have horth : ∀ {s j : ℕ}, j < s → ∫ ω, e s ω * e j ω ∂μ = 0 := fun {s j} hjs ↦ by
    let bi := EuclideanSpace.basisFun (Fin d) ℝ i
    let v (h : Fin s → ℝ × 𝒵) (_ : ℝ) := (gradient F (o2ncPrefix x₀ stoGrad β alg (j + 1)
      (fun m : Fin (j + 1) ↦ h ⟨m.1, by omega⟩)).1 i -
      (o2ncPrefix x₀ stoGrad β alg s h).2 ⟨j, hjs⟩ i) • bi
    have hv_meas : Measurable (Function.uncurry v) := by
      have hsub : Measurable (fun h : Fin s → ℝ × 𝒵 ↦ fun m : Fin (j + 1) ↦ h ⟨m.1, by omega⟩) :=
        Measurable.of_eval fun m ↦ measurable_pi_apply (⟨m.1, by omega⟩ : Fin s)
      have h1 := (measurable_coordEval i).comp (hm_grad.comp (measurable_fst.comp
        ((measurable_o2ncPrefix x₀ stoGrad β alg halg hF.measurable_stoGrad (j + 1)).comp hsub)))
      have h2 := (measurable_coordEval i).comp ((measurable_pi_apply (⟨j, hjs⟩ : Fin s)).comp
        (measurable_snd.comp (measurable_o2ncPrefix x₀ stoGrad β alg halg hF.measurable_stoGrad s)))
      exact ((h1.sub h2).smul_const bi).comp measurable_fst
    have hv_eq : (fun ω ↦ v (o2ncPast s ω) (ω s).1) = fun ω ↦ e j ω • bi := funext fun ω ↦ by
      dsimp only [v, e]; rw [← o2ncX_le_eq_factor x₀ stoGrad β alg (by omega : j + 1 ≤ s) ω,
        ← o2ncG_eq_factor x₀ stoGrad β alg hjs ω]
    have hv_int : Integrable (fun ω ↦ v (o2ncPast s ω) (ω s).1) μ := hv_eq ▸
      ((integrable_const (Gvec i)).add (integrable_abs_o2ncG_coord hF β alg halg j i)).mono'
        ((hm_e j).smul_const bi).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs,
            (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i, mul_one]
          exact (abs_sub _ _).trans (add_le_add (hF.gradCoord_le _ i) le_rfl))
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).symm.trans
      (integral_inner_sub_o2ncG_past_alpha_eq_zero hF.toAssump β alg halg s hv_meas hv_int)
    rw [congr_fun hv_eq ω, real_inner_smul_right, real_inner_comm, EuclideanSpace.basisFun_inner,
      PiLp.sub_apply, mul_comm]
  have hexpand : ∀ ω, (∑ s ∈ Finset.range n, β ^ (n - 1 - s) * e s ω) ^ 2 =
      ∑ s ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (β ^ (n - 1 - s) * β ^ (n - 1 - j)) * (e s ω * e j ω) := fun ω ↦ by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ∫ ω, (∑ s ∈ Finset.range n, β ^ (n - 1 - s) * e s ω) ^ 2 ∂μ ≤ _; simp_rw [hexpand]
  rw [integral_finsetSum (Finset.range n) fun s _ ↦ integrable_finsetSum (Finset.range n)
    fun j _ ↦ (hint_prod s j).const_mul _]
  have hsum_eq : ∑ s ∈ Finset.range n, ∫ ω, ∑ j ∈ Finset.range n,
        (β ^ (n - 1 - s) * β ^ (n - 1 - j)) * (e s ω * e j ω) ∂μ =
      ∑ s ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (β ^ (n - 1 - s) * β ^ (n - 1 - j)) * ∫ ω, e s ω * e j ω ∂μ :=
    Finset.sum_congr rfl fun s _ ↦ integral_sum_mul _ _ _ fun j _ ↦ hint_prod s j
  have hterm : ∀ s ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (β ^ (n - 1 - s) * β ^ (n - 1 - j)) * ∫ ω, e s ω * e j ω ∂μ ≤
      (β ^ 2) ^ (n - 1 - s) * σvec i ^ 2 := fun s hs ↦ by
    rw [← show ∑ j ∈ Finset.range n, (if j = s then (β ^ 2) ^ (n - 1 - s) * σvec i ^ 2 else 0) =
      (β ^ 2) ^ (n - 1 - s) * σvec i ^ 2 by simp [Finset.sum_ite_eq', hs]]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases lt_trichotomy j s with hlt | rfl | hgt
    · rw [horth hlt, mul_zero, ite_eq_right hlt.ne]
    · simp only [↓reduceIte, show β ^ (n - 1 - j) * β ^ (n - 1 - j) = (β ^ 2) ^ (n - 1 - j) by ring]
      simp_rw [← sq]; exact mul_le_mul_of_nonneg_left
        (integral_sq_sub_o2ncG_coord_le hF β alg halg j i) (pow_nonneg (sq_nonneg β) _)
    · rw [show ∫ ω, e s ω * e j ω ∂μ = 0 by simpa [mul_comm] using horth hgt,
        mul_zero, ite_eq_right hgt.ne']
  rw [hsum_eq]; refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, show ∑ s ∈ Finset.range n, (β ^ 2) ^ (n - 1 - s) =
    ∑ j ∈ Finset.range n, (β ^ 2) ^ j by simpa using Finset.sum_range_reflect ((β ^ 2) ^ ·) n]
  exact (mul_le_mul_of_nonneg_right (sum_geom_le (sq_nonneg β) (by nlinarith) n)
    (sq_nonneg _)).trans_eq (by ring)

private lemma l1Norm_integral_emaPointMeasure_le (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (xs : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    l1Norm (∫ y, gradient F y ∂(emaPointMeasure β xs (k + 1))) ≤ l1Norm Gvec := by
  rw [integral_emaPointMeasure hβ0 hβ1 xs (Nat.succ_pos k) (gradient F), l1Norm_def, l1Norm_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sum_smul_apply, abs_of_nonneg (hF.gradCoord_nonneg i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun s ↦ emaWeight β (k + 1) s * Gvec i) fun s _ ↦ by
    have hw := emaWeight_nonneg hβ0 hβ1 (Nat.succ_pos k) s
    rw [abs_mul, abs_of_nonneg hw]; exact mul_le_mul_of_nonneg_left (hF.gradCoord_le _ i) hw
    ).trans_eq (by rw [← Finset.sum_mul, sum_emaWeight_eq_one hβ0 hβ1 (Nat.succ_pos k), one_mul]))

/-- Integrability of `ω ↦ l1Norm (∫ y, ∇F y ∂y_{k+1})` under `o2ncMeasure ν`. -/
theorem integrable_emaGradL1Norm_o2nc (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    Integrable (fun ω ↦ l1Norm (∫ y, gradient F y ∂(emaPointMeasure β
      (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)))) (o2ncMeasure ν) := by
  have _ := hF.isProb
  exact Integrable.of_bound (continuous_l1Norm.measurable.comp
    (measurable_emaGrad_o2nc hF.differentiable x₀ stoGrad hF.measurable_stoGrad hβ0 hβ1
      alg halg k)).aestronglyMeasurable (l1Norm Gvec) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (l1Norm_nonneg _)]
        exact l1Norm_integral_emaPointMeasure_le hF hβ0 hβ1 _ k)

/-! ### Coordinate-Wise Discounted-to-Nonconvex Conversion (`lem:o2nc_coordinate`) -/

private lemma coord_sum_by_parts (β : ℝ) (a : ℕ → ℝ) : ∀ T : ℕ,
    ∑ k ∈ Finset.range T, (1 - β) * ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * a s +
      ∑ s ∈ Finset.range T, β ^ (T - s) * a s = ∑ s ∈ Finset.range T, a s
  | 0 => by simp
  | T + 1 => by
      have ih := coord_sum_by_parts β a T
      have hsplit : ∑ s ∈ Finset.range (T + 1), β ^ (T + 1 - s) * a s =
          β * (∑ s ∈ Finset.range T, β ^ (T - s) * a s) + β * a T := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun s hs ↦ by
          have := Finset.mem_range.1 hs; rw [show T + 1 - s = T - s + 1 by omega, pow_succ']; ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun s ↦ β ^ (T - s) * a s),
        Nat.sub_self, pow_zero, one_mul, hsplit, Finset.sum_range_succ]; linarith

/-- **Sharp `L₁` discounted-to-nonconvex conversion lemma**:
for Algorithm 1 under `AssumpCoordinate` with `β ∈ (0, 1)`, horizon `T > 0`, and integrable
increments `o2ncZ k` (`k < T`), gives the sharp `(2 * l1Norm Gvec + l1Norm σvec) / ((1 - β) * T)`
bound on the averaged expected EMA gradient `L₁` norm. -/
theorem o2nc_averaged_grad_l1Norm_le_sharp (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {β D : ℝ} (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k))
    {T : ℕ} (hT : 0 < T) (hD : 0 < D) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hz_int : ∀ k < T, Integrable (o2ncZ x₀ stoGrad β alg k) (o2ncMeasure ν)) :
    (∑ k ∈ Finset.range T, ∫ ω, l1Norm (∫ y, gradient F y ∂(emaPointMeasure β
        (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      hF.delta / (D * (T : ℝ)) + (2 * l1Norm Gvec + l1Norm σvec) / ((1 - β) * (T : ℝ)) +
        l1Norm σvec * Real.sqrt (1 - β) +
        (β * ∫ ω, Optimization.discountedRegret β (fun s ↦ o2ncG x₀ stoGrad β alg s ω)
            (fun s ↦ o2ncZ x₀ stoGrad β alg s ω) T (o2ncCoordComparator D β F
              (fun s ↦ o2ncX x₀ stoGrad β alg s ω) T) ∂(o2ncMeasure ν) +
          (1 - β) * ∑ k ∈ Finset.range T, ∫ ω, Optimization.discountedRegret β
            (fun s ↦ o2ncG x₀ stoGrad β alg s ω) (fun s ↦ o2ncZ x₀ stoGrad β alg s ω) (k + 1)
            (o2ncCoordComparator D β F (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))
            ∂(o2ncMeasure ν)) / (D * (T : ℝ)) := by
  have _ := hF.isProb; let μ := o2ncMeasure ν; let hFA := hF.toAssump
  let x := o2ncX x₀ stoGrad β alg; let z := o2ncZ x₀ stoGrad β alg; let g := o2ncG x₀ stoGrad β alg
  let u n ω := o2ncCoordComparator D β F (fun s ↦ x s ω) n
  let ema k ω := emaPointMeasure β (fun s ↦ x s ω) (k + 1)
  let Egrad k := ∫ ω, l1Norm (∫ y, gradient F y ∂(ema k ω)) ∂μ
  let Ereg n := ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω) n (u n ω) ∂μ
  let Ediff s := ∫ ω, (F (x (s + 1) ω) - F (x s ω)) ∂μ
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have hEdiff : ∀ s < T, Ediff s = ∫ ω, ⟪g s ω, z s ω⟫ ∂μ := fun s hs ↦
    (integral_sub_o2ncX_eq_integral_inner hFA β alg halg s (hz_int s hs)).trans
      (integral_inner_o2ncG_o2ncZ_eq hFA β alg halg s (hz_int s hs)).symm
  have hgz_int s (hs : s < T) := integrable_inner_o2ncG_o2ncZ hFA β alg halg s (hz_int s hs)
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦ measurable_o2ncCoordComparator_o2nc D β
    hF.differentiable x₀ stoGrad hF.measurable_stoGrad alg halg n
  have hu_norm n ω : ‖u n ω‖ ≤ Real.sqrt (d : ℝ) * D := norm_o2ncCoordComparator_le hD.le β F _ n
  have hsqrt_le : (1 - β) / Real.sqrt (1 - β ^ 2) ≤ Real.sqrt (1 - β) :=
    nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) (by
      rw [← sq, ← sq, div_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - β ^ 2), Real.sq_sqrt h1β.le,
        show 1 - β ^ 2 = (1 - β) * (1 + β) by ring, div_le_iff₀ (by nlinarith)]; nlinarith)
  have hsbp : -hF.delta ≤ ∑ k ∈ Finset.range T, (1 - β) * ∑ s ∈ Finset.range (k + 1),
      β ^ (k - s) * Ediff s + ∑ s ∈ Finset.range T, β ^ (T - s) * Ediff s := by
    have hd s (hs : s ∈ Finset.range T) :=
      integrable_sub_o2ncX_of_integrable_o2ncZ hFA β alg halg s (hz_int s (Finset.mem_range.1 hs))
    rw [coord_sum_by_parts β Ediff T, ← integral_finsetSum (Finset.range T) hd]
    refine (by rw [integral_const, probReal_univ, one_smul] : -hF.delta = ∫ _ω, (-hF.delta) ∂μ)
      |>.trans_le (integral_mono (integrable_const _) (integrable_finsetSum _ hd) fun ω ↦ by
        rw [show ∑ s ∈ Finset.range T, (F (x (s + 1) ω) - F (x s ω)) = F (x T ω) - F x₀ by
          simpa [x, o2ncX_zero] using Finset.sum_range_sub (fun s ↦ F (x s ω)) T,
          hF.delta_eq_toAssump_delta]; linarith [hFA.sub_apply_le_delta (x T ω)])
  have htermA : ∀ k ∈ Finset.range T, (1 - β) * ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * Ediff s ≤
      -D * Egrad k + D * l1Norm Gvec * β ^ (k + 1) +
        D * l1Norm σvec * Real.sqrt (1 - β) + (1 - β) * Ereg (k + 1) := fun k hk ↦ by
    have hkT : k < T := Finset.mem_range.1 hk
    let S i ω := ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * (gradient F (x (s + 1) ω) i - g s ω i)
    have hS_Lp : ∀ i, MemLp (S i) 2 μ := fun i ↦ memLp_finsetSum (Finset.range (k + 1)) fun s _ ↦
      (memLp_sub_o2ncG_coord hF β alg halg s i).const_mul (β ^ (k - s))
    have hint_S1 i : Integrable (fun ω ↦ |S i ω|) μ := ((hS_Lp i).integrable one_le_two).norm
    let f1 ω := -D * l1Norm (∫ y, gradient F y ∂(ema k ω)) + D * l1Norm Gvec * β ^ (k + 1)
    let f2 ω := (1 - β) * ∑ i : Fin d, D * |S i ω|
    let f3 ω := (1 - β) * Optimization.discountedRegret β (g · ω) (z · ω) (k + 1) (u (k + 1) ω)
    have hf1 : Integrable f1 μ :=
      ((integrable_emaGradL1Norm_o2nc hF hβ0 hβ1 alg halg k).const_mul _).add (integrable_const _)
    have hf2 : Integrable f2 μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ (hint_S1 i).const_mul D).const_mul (1 - β)
    have hf3 : Integrable f3 μ := (integrable_discountedRegret_o2nc hFA β alg halg (k + 1)
      (fun s hs ↦ hz_int s (by omega)) (hu_meas (k + 1)) (hu_norm (k + 1))).const_mul (1 - β)
    have hpt : ∀ ω, (1 - β) * ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * ⟪g s ω, z s ω⟫ ≤
        (f1 ω + f2 ω) + f3 ω := fun ω ↦ by
      let G := ∑ s ∈ Finset.range (k + 1), β ^ (k - s) • gradient F (x (s + 1) ω)
      have hsum_id : ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * ⟪g s ω, z s ω⟫ =
          ⟪G, u (k + 1) ω⟫ + ∑ i : Fin d, (-u (k + 1) ω i) * S i ω +
          Optimization.discountedRegret β (g · ω) (z · ω) (k + 1) (u (k + 1) ω) := by
        rw [sum_inner, Optimization.discountedRegret_def,
          show ∑ i : Fin d, (-u (k + 1) ω i) * S i ω = ∑ s ∈ Finset.range (k + 1),
              β ^ (k - s) * (⟪g s ω, u (k + 1) ω⟫ - ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫) by
            simp_rw [S, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib,
              Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by
          rw [real_inner_smul_left, inner_sub_right, Nat.add_sub_cancel]; ring
      have ht1 : (1 - β) * ⟪G, u (k + 1) ω⟫ ≤ f1 ω := by
        have h1βk : 0 < 1 - β ^ (k + 1) := sub_pos.2 (pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero k))
        have hpair := inner_sum_o2ncCoordComparator_eq D β F (fun t ↦ x t ω) (k + 1)
        have hema : ∫ y, gradient F y ∂(ema k ω) = ((1 - β) / (1 - β ^ (k + 1))) • G := by
          rw [integral_emaPointMeasure hβ0 hβ1 _ (Nat.succ_pos k) (gradient F), Finset.smul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by simp [emaWeight_def, smul_smul]
        have heq1 : (1 - β) * ⟪G, u (k + 1) ω⟫ =
            -D * (1 - β ^ (k + 1)) * l1Norm (∫ y, gradient F y ∂(ema k ω)) := by
          simp only [Nat.add_sub_cancel] at hpair
          rw [hpair, hema, l1Norm_smul, abs_of_pos (div_pos h1β h1βk)]; field_simp [h1βk.ne']; rfl
        dsimp only [f1]; nlinarith [l1Norm_integral_emaPointMeasure_le hF hβ0 hβ1 (x · ω) k,
          mul_nonneg hD.le (pow_nonneg hβ0.le (k + 1))]
      have ht2 : ∑ i : Fin d, (-u (k + 1) ω i) * S i ω ≤ ∑ i : Fin d, D * |S i ω| :=
        Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (by
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right
            (abs_o2ncCoordComparator_le hD.le β F _ (k + 1) i) (abs_nonneg _))
      dsimp only [f2, f3]; rw [hsum_id]; nlinarith [ht1, ht2, h1β.le]
    have hint_le : (1 - β) * ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * Ediff s ≤
        (-D * Egrad k + D * l1Norm Gvec * β ^ (k + 1)) +
          (1 - β) * (∑ i : Fin d, D * ∫ ω, |S i ω| ∂μ) + (1 - β) * Ereg (k + 1) := by
      have hgzi : ∀ s ∈ Finset.range (k + 1), Integrable (fun ω ↦ ⟪g s ω, z s ω⟫) μ :=
        fun s hs ↦ hgz_int s (by have := Finset.mem_range.1 hs; omega)
      rw [show (1 - β) * ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * Ediff s =
          ∫ ω, (1 - β) * ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * ⟪g s ω, z s ω⟫ ∂μ by
        rw [integral_const_mul, integral_sum_mul _ _ _ hgzi]; congr 1
        exact Finset.sum_congr rfl fun s hs ↦ by
          rw [hEdiff s (by have := Finset.mem_range.1 hs; omega)]]
      have hf12 : Integrable (fun ω ↦ f1 ω + f2 ω) μ := hf1.add hf2
      refine (integral_mono ((integrable_finsetSum _ fun s hs ↦
          (hgzi s hs).const_mul _).const_mul _) (hf12.add hf3) hpt).trans_eq ?_
      dsimp only [Pi.add_apply]; rw [integral_add hf12 hf3, integral_add hf1 hf2]
      dsimp only [f1, f2, f3]
      rw [integral_add ((integrable_emaGradL1Norm_o2nc hF hβ0 hβ1 alg halg k).const_mul _)
          (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_sum_mul _ _ _ (fun i _ ↦ hint_S1 i), integral_const_mul]
    have hsum_σ : ∑ i : Fin d, D * ∫ ω, |S i ω| ∂μ ≤ D * l1Norm σvec / Real.sqrt (1 - β ^ 2) :=
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (integral_abs_le_of_sq_le (div_nonneg (hF.sigmaCoord_nonneg i) (Real.sqrt_nonneg _))
          (hint_S1 i) (hS_Lp i).integrable_sq (by
            rw [div_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - β ^ 2)]
            simpa [Nat.add_sub_cancel, S] using
              integral_sum_sub_o2ncG_coord_sq_le hF hβ0.le hβ1 alg halg (k + 1) i)) hD.le).trans_eq
        (by rw [l1Norm_def, Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [abs_of_nonneg (hF.sigmaCoord_nonneg i)]; ring)
    linarith [((mul_le_mul_of_nonneg_left hsum_σ h1β.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hD.le (l1Norm_nonneg _)))]
  have hsum_A : ∑ k ∈ Finset.range T, (1 - β) * ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * Ediff s ≤
      -D * ∑ k ∈ Finset.range T, Egrad k + D * l1Norm Gvec / (1 - β) +
        (T : ℝ) * (D * l1Norm σvec * Real.sqrt (1 - β)) +
        (1 - β) * ∑ k ∈ Finset.range T, Ereg (k + 1) := by
    have h1 := Finset.sum_le_sum htermA
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hgeomA := (show ∑ k ∈ Finset.range T, D * l1Norm Gvec * β ^ (k + 1) =
        β * (∑ k ∈ Finset.range T, β ^ k) * (D * l1Norm Gvec) by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring).trans_le
      (mul_sum_geom_le hβ0.le hβ1 (mul_nonneg hD.le (l1Norm_nonneg _)) T)
    linarith [(Finset.mul_sum (Finset.range T) Egrad (-D)).symm,
      (Finset.mul_sum (Finset.range T) (fun k ↦ Ereg (k + 1)) (1 - β)).symm]
  have htermB : ∑ s ∈ Finset.range T, β ^ (T - s) * Ediff s ≤
      β * Ereg T + D * (l1Norm Gvec + l1Norm σvec) / (1 - β) := by
    have hguT s := integrable_inner_o2ncG_const hFA β alg halg s (hu_meas T) (hu_norm T)
    have hB_eq : ∑ s ∈ Finset.range T, β ^ (T - s) * Ediff s =
        β * Ereg T + β * ∑ s ∈ Finset.range T, β ^ (T - 1 - s) * ∫ ω, ⟪g s ω, u T ω⟫ ∂μ := by
      simp_rw [Ereg, Optimization.discountedRegret_def]
      rw [integral_sum_mul _ _ _ (fun s hs ↦ by
            simp_rw [inner_sub_right]; exact (hgz_int s (Finset.mem_range.1 hs)).sub (hguT s)),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsT := Finset.mem_range.1 hs
      rw [hEdiff s hsT, show ∫ ω, ⟪g s ω, z s ω - u T ω⟫ ∂μ =
          ∫ ω, ⟪g s ω, z s ω⟫ ∂μ - ∫ ω, ⟪g s ω, u T ω⟫ ∂μ by
            simp_rw [inner_sub_right]; exact integral_sub (hgz_int s hsT) (hguT s),
        show T - s = T - 1 - s + 1 by omega, pow_succ']; ring
    have hgu_bd : ∀ s, ∫ ω, ⟪g s ω, u T ω⟫ ∂μ ≤ D * (l1Norm Gvec + l1Norm σvec) := fun s ↦
      ((integral_mono (hguT s) (integrable_finsetSum Finset.univ fun i _ ↦
          (integrable_abs_o2ncG_coord hF β alg halg s i).const_mul D) fun ω ↦ by
        dsimp only [g]; rw [PiLp.inner_apply]; refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
        exact (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            (abs_o2ncCoordComparator_le hD.le β F _ T i) (abs_nonneg _))).trans_eq
        (integral_sum_mul _ _ _ fun i _ ↦ integrable_abs_o2ncG_coord hF β alg halg s i)).trans
        ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (integral_abs_o2ncG_coord_le hF β alg halg s i) hD.le).trans_eq (by
          rw [l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_of_nonneg (hF.gradCoord_nonneg i), abs_of_nonneg (hF.sigmaCoord_nonneg i)]))
    have hB2 := ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hgu_bd s) (pow_nonneg hβ0.le _)) hβ0.le).trans_eq (by
      rw [← Finset.sum_mul, show ∑ s ∈ Finset.range T, β ^ (T - 1 - s) =
        ∑ j ∈ Finset.range T, β ^ j by simpa using Finset.sum_range_reflect (β ^ ·) T]; ring))
      |>.trans (mul_sum_geom_le hβ0.le hβ1
        (mul_nonneg hD.le (add_nonneg (l1Norm_nonneg Gvec) (l1Norm_nonneg σvec))) T)
    linarith
  have hcomb : D * ∑ k ∈ Finset.range T, Egrad k ≤
      hF.delta + D * (2 * l1Norm Gvec + l1Norm σvec) / (1 - β) +
        (T : ℝ) * (D * l1Norm σvec * Real.sqrt (1 - β)) +
        (β * Ereg T + (1 - β) * ∑ k ∈ Finset.range T, Ereg (k + 1)) := by
    linarith [show D * l1Norm Gvec / (1 - β) + D * (l1Norm Gvec + l1Norm σvec) / (1 - β) =
      D * (2 * l1Norm Gvec + l1Norm σvec) / (1 - β) by ring]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT; dsimp only [Ereg, u, g, z, x, μ] at hcomb
  calc (∑ k ∈ Finset.range T, Egrad k) / (T : ℝ)
      = (D * ∑ k ∈ Finset.range T, Egrad k) / (D * (T : ℝ)) := by field_simp [hD.ne', hT_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hcomb (mul_pos hD hT_pos).le
    _ = _ := by field_simp [hD.ne', hT_pos.ne', h1β.ne']

/-- **Coordinate-wise discounted-to-nonconvex conversion lemma**:
for Algorithm 1 under `AssumpCoordinate` with `β ∈ (0, 1)`, horizon `T > 0`, and integrable
increments `o2ncZ k` (`k < T`), gives the exact bound of Lemma `\label{lem:o2nc_coordinate}` with
`2 * l1Norm (Gvec + σvec) / ((1 - β) * T)`. -/
theorem o2nc_averaged_grad_l1Norm_le (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec)
    {β D : ℝ} (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k))
    {T : ℕ} (hT : 0 < T) (hD : 0 < D) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hz_int : ∀ k < T, Integrable (o2ncZ x₀ stoGrad β alg k) (o2ncMeasure ν)) :
    (∑ k ∈ Finset.range T, ∫ ω, l1Norm (∫ y, gradient F y ∂(emaPointMeasure β
        (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))) ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      hF.delta / (D * (T : ℝ)) + 2 * l1Norm (Gvec + σvec) / ((1 - β) * (T : ℝ)) +
        l1Norm σvec * Real.sqrt (1 - β) +
        (β * ∫ ω, Optimization.discountedRegret β (fun s ↦ o2ncG x₀ stoGrad β alg s ω)
            (fun s ↦ o2ncZ x₀ stoGrad β alg s ω) T (o2ncCoordComparator D β F
              (fun s ↦ o2ncX x₀ stoGrad β alg s ω) T) ∂(o2ncMeasure ν) +
          (1 - β) * ∑ k ∈ Finset.range T, ∫ ω, Optimization.discountedRegret β
            (fun s ↦ o2ncG x₀ stoGrad β alg s ω) (fun s ↦ o2ncZ x₀ stoGrad β alg s ω) (k + 1)
            (o2ncCoordComparator D β F (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))
            ∂(o2ncMeasure ν)) / (D * (T : ℝ)) := by
  have hl1_add : l1Norm (Gvec + σvec) = l1Norm Gvec + l1Norm σvec := by
    simp only [l1Norm_def, PiLp.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_of_nonneg (hF.gradCoord_nonneg i), abs_of_nonneg (hF.sigmaCoord_nonneg i),
        abs_of_nonneg (add_nonneg (hF.gradCoord_nonneg i) (hF.sigmaCoord_nonneg i))]
  linarith [o2nc_averaged_grad_l1Norm_le_sharp hF alg halg hT hD hβ0 hβ1 hz_int,
    div_le_div_of_nonneg_right (show 2 * l1Norm Gvec + l1Norm σvec ≤ 2 * l1Norm (Gvec + σvec) by
      rw [hl1_add]; linarith [l1Norm_nonneg σvec])
      (mul_pos (sub_pos.2 hβ1) (Nat.cast_pos.2 hT)).le]

end WithAssumpCoordinate

end Papers.arxiv_2405_18199

end
