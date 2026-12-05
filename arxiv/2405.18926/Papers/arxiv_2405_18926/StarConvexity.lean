module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v1), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.GreedyLinesearch
public import Papers.arxiv_2405_18926.StarConvexityDefs
public import Papers.arxiv_2405_18926.ThirdOrderOptamiModel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform Star-Convexity in Local Norms and Global Superlinear Convergence

Definition 3, the regularized third-order local-norm model
(`p = 3`), rate polynomial `starConvexRatePoly` and root `starConvexRateRoot`, and Theorem 7
establishing global linear (`q = s`) and global superlinear
(`q > s`) convergence on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms
(`UN.tex`, `arXiv:2405.18926v1`, lines 687–712 and 1136–1171).
Positive witnesses and compiled-TeX discrepancy counterexamples are formalized in
`StarConvexityWitnesses.lean`.

## Formalization notes

- For `p = 2` with general `ν ∈ [0, 1]`, the second-order Taylor remainder constant is
  `M_q / ((1 + ν) * (2 + ν))` rather than `M_q / (p + 1)!`; for `p = 3`, Theorem 7 requires
  `localThirdOrderTaylor` (`regThirdOrderModel` with `M_q / ((1 + ν) * (2 + ν)) ≤ σ`) rather
  than `secondOrderTaylor`; `0 < μ_s` is required for existence of a positive root of
  `starConvexRatePoly`; and for `p = 2` the analysis applies to `regTaylorStep` / `Greedy Newton`
  rather than `rnSeq` with arbitrary `σ ≥ M_q`.
-/

public section

namespace Papers.arxiv_2405_18926

open Optimization Set Filter
open scoped ContDiff Gradient InnerProductSpace Topology


/-! ### Contraction polynomial `starConvexRatePoly`, root analysis, and abstract contraction -/

section StarConvexRateAnalysis

/-- Auxiliary contraction polynomial `E(η) = (1 - η) * (μ_s / s) - η ^ (q - 1) * C * r ^ (q - s)`
from Theorem 7. -/
noncomputable def starConvexRatePoly (q s μ_s C r η : ℝ) : ℝ :=
  (1 - η) * (μ_s / s) - η ^ (q - 1) * C * r ^ (q - s)

lemma starConvexRatePoly_def (q s μ_s C r η : ℝ) :
    starConvexRatePoly q s μ_s C r η = (1 - η) * (μ_s / s) - η ^ (q - 1) * C * r ^ (q - s) := by
  unfold starConvexRatePoly; rfl

@[simp]
lemma starConvexRatePoly_zero {q : ℝ} (hq : 1 < q) (s μ_s C r : ℝ) :
    starConvexRatePoly q s μ_s C r 0 = μ_s / s := by
  rw [starConvexRatePoly_def, sub_zero, one_mul, Real.zero_rpow (by linarith : q - 1 ≠ 0),
    zero_mul, zero_mul, sub_zero]

@[simp]
lemma starConvexRatePoly_one (q s μ_s C r : ℝ) :
    starConvexRatePoly q s μ_s C r 1 = -(C * r ^ (q - s)) := by
  rw [starConvexRatePoly_def, sub_self, zero_mul, Real.one_rpow, one_mul, zero_sub]

/-- Continuity of `η ↦ starConvexRatePoly q s μ_s C r η` when `1 ≤ q`. -/
theorem continuous_starConvexRatePoly {q : ℝ} (hq : 1 ≤ q) (s μ_s C r : ℝ) :
    Continuous (starConvexRatePoly q s μ_s C r) := by
  have heq : starConvexRatePoly q s μ_s C r = fun η ↦
      (1 - η) * (μ_s / s) - η ^ (q - 1) * C * r ^ (q - s) :=
    funext (starConvexRatePoly_def q s μ_s C r)
  rw [heq]
  exact ((continuous_const.sub continuous_id).mul continuous_const).sub
    (((Real.continuous_rpow_const (by linarith)).mul continuous_const).mul continuous_const)

/-- Strict antitonicity of `η ↦ starConvexRatePoly q s μ_s C r η` on `Set.Ici 0`. -/
theorem strictAntiOn_starConvexRatePoly {q s μ_s C r : ℝ}
    (hμ : 0 < μ_s) (hs : 2 ≤ s) (hsq : s ≤ q) (hC : 0 ≤ C) (hr : 0 ≤ r) :
    StrictAntiOn (starConvexRatePoly q s μ_s C r) (Ici 0) := by
  intro η₁ hη₁ η₂ _ hlt
  rw [starConvexRatePoly_def, starConvexRatePoly_def]
  have hlin : (1 - η₂) * (μ_s / s) < (1 - η₁) * (μ_s / s) :=
    mul_lt_mul_of_pos_right (by linarith) (div_pos hμ (by linarith))
  have hpow : η₁ ^ (q - 1) ≤ η₂ ^ (q - 1) := (Real.rpow_lt_rpow hη₁ hlt (by linarith)).le
  have hterm : η₁ ^ (q - 1) * C * r ^ (q - s) ≤ η₂ ^ (q - 1) * C * r ^ (q - s) := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hpow (mul_nonneg hC (Real.rpow_nonneg hr _))
  linarith

/-- Existence and uniqueness of a positive root `η ∈ (0, 1]` of `starConvexRatePoly q s μ_s C r`
for `0 < μ_s`, `2 ≤ s ≤ q`, `0 ≤ C`, and `0 ≤ r`. -/
theorem existsUnique_pos_root_starConvexRatePoly {q s μ_s C r : ℝ}
    (hμ : 0 < μ_s) (hs : 2 ≤ s) (hsq : s ≤ q) (hC : 0 ≤ C) (hr : 0 ≤ r) :
    ∃! η : ℝ, 0 < η ∧ starConvexRatePoly q s μ_s C r η = 0 := by
  have hs_pos : 0 < s := by linarith
  have hq1 : 1 < q := by linarith
  have h0 : starConvexRatePoly q s μ_s C r 0 = μ_s / s := starConvexRatePoly_zero hq1 s μ_s C r
  have h1 : starConvexRatePoly q s μ_s C r 1 ≤ 0 := by
    rw [starConvexRatePoly_one]; exact neg_nonpos.mpr (mul_nonneg hC (Real.rpow_nonneg hr _))
  obtain ⟨η, hη_mem, hη_root⟩ := intermediate_value_Icc' zero_le_one
    (continuous_starConvexRatePoly hq1.le s μ_s C r).continuousOn
    ⟨h1, by rw [h0]; exact (div_pos hμ hs_pos).le⟩
  have hη_pos : 0 < η := lt_of_le_of_ne hη_mem.1 fun h0' ↦ by
    rw [← h0', h0] at hη_root; exact (div_pos hμ hs_pos).ne' hη_root
  refine ⟨η, ⟨hη_pos, hη_root⟩, fun η' ⟨hη'_pos, hη'_root⟩ ↦ ?_⟩
  exact (strictAntiOn_starConvexRatePoly hμ hs hsq hC hr).injOn hη'_pos.le hη_pos.le
    (hη'_root.trans hη_root.symm)

/-- Unique positive root `η̂ ∈ (0, 1]` of `starConvexRatePoly q s μ_s C r`, defaulting to `1`. -/
noncomputable def starConvexRateRoot (q s μ_s C r : ℝ) : ℝ := by
  classical
  exact if h : 0 < μ_s ∧ 2 ≤ s ∧ s ≤ q ∧ 0 ≤ C ∧ 0 ≤ r then
    (existsUnique_pos_root_starConvexRatePoly h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else 1

lemma starConvexRateRoot_def (q s μ_s C r : ℝ) :
    starConvexRateRoot q s μ_s C r = by
      classical
      exact if h : 0 < μ_s ∧ 2 ≤ s ∧ s ≤ q ∧ 0 ≤ C ∧ 0 ≤ r then
        (existsUnique_pos_root_starConvexRatePoly h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
      else 1 := by
  unfold starConvexRateRoot; rfl

/-- `starConvexRateRoot q s μ_s C r` is strictly positive. -/
theorem starConvexRateRoot_pos (q s μ_s C r : ℝ) : 0 < starConvexRateRoot q s μ_s C r := by
  classical
  rw [starConvexRateRoot_def]; split_ifs with h
  · exact (existsUnique_pos_root_starConvexRatePoly
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose_spec.1.1
  · exact zero_lt_one

/-- `starConvexRateRoot q s μ_s C r` is bounded above by `1`. -/
theorem starConvexRateRoot_le_one (q s μ_s C r : ℝ) : starConvexRateRoot q s μ_s C r ≤ 1 := by
  classical
  rw [starConvexRateRoot_def]; split_ifs with h
  · obtain ⟨hpos, hroot⟩ := (existsUnique_pos_root_starConvexRatePoly
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose_spec.1
    by_contra! hgt
    have hlt := strictAntiOn_starConvexRatePoly h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      zero_le_one hpos.le hgt
    have h1 : starConvexRatePoly q s μ_s C r 1 ≤ 0 := by
      rw [starConvexRatePoly_one]
      exact neg_nonpos.mpr (mul_nonneg h.2.2.2.1 (Real.rpow_nonneg h.2.2.2.2 _))
    linarith
  · exact le_rfl

/-- `starConvexRateRoot q s μ_s C r` lies in `Set.Ioc 0 1`. -/
theorem starConvexRateRoot_mem_Ioc (q s μ_s C r : ℝ) :
    starConvexRateRoot q s μ_s C r ∈ Ioc 0 1 :=
  ⟨starConvexRateRoot_pos q s μ_s C r, starConvexRateRoot_le_one q s μ_s C r⟩

/-- `starConvexRateRoot q s μ_s C r` is a root of `starConvexRatePoly q s μ_s C r`. -/
theorem starConvexRatePoly_starConvexRateRoot {q s μ_s C r : ℝ}
    (hμ : 0 < μ_s) (hs : 2 ≤ s) (hsq : s ≤ q) (hC : 0 ≤ C) (hr : 0 ≤ r) :
    starConvexRatePoly q s μ_s C r (starConvexRateRoot q s μ_s C r) = 0 := by
  classical
  rw [starConvexRateRoot_def, dite_eq_left_of_eq_true (eq_true ⟨hμ, hs, hsq, hC, hr⟩)]
  exact (existsUnique_pos_root_starConvexRatePoly hμ hs hsq hC hr).choose_spec.1.2

/-- Uniqueness characterization of `starConvexRateRoot`. -/
theorem eq_starConvexRateRoot_of_pos_of_starConvexRatePoly_eq_zero {q s μ_s C r η : ℝ}
    (hμ : 0 < μ_s) (hs : 2 ≤ s) (hsq : s ≤ q) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hη : 0 < η) (hroot : starConvexRatePoly q s μ_s C r η = 0) :
    η = starConvexRateRoot q s μ_s C r := by
  classical
  rw [starConvexRateRoot_def, dite_eq_left_of_eq_true (eq_true ⟨hμ, hs, hsq, hC, hr⟩)]
  exact (existsUnique_pos_root_starConvexRatePoly hμ hs hsq hC hr).choose_spec.2 η ⟨hη, hroot⟩

/-- When `q = s`, `starConvexRateRoot s s μ_s C r` is independent of `r ≥ 0`. -/
theorem starConvexRateRoot_eq_of_q_eq_s {s μ_s C r : ℝ}
    (hμ : 0 < μ_s) (hs : 2 ≤ s) (hC : 0 ≤ C) (hr : 0 ≤ r) :
    starConvexRateRoot s s μ_s C r = starConvexRateRoot s s μ_s C 0 := by
  refine eq_starConvexRateRoot_of_pos_of_starConvexRatePoly_eq_zero hμ hs le_rfl hC le_rfl
    (starConvexRateRoot_pos s s μ_s C r) ?_
  simpa [starConvexRatePoly_def, sub_self, Real.rpow_zero] using
    starConvexRatePoly_starConvexRateRoot hμ hs le_rfl hC hr

/-- When `C = 0`, `starConvexRateRoot q s μ_s 0 r = 1`. -/
theorem starConvexRateRoot_eq_one_of_C_eq_zero {q s μ_s r : ℝ}
    (hμ : 0 < μ_s) (hs : 2 ≤ s) (hsq : s ≤ q) (hr : 0 ≤ r) :
    starConvexRateRoot q s μ_s 0 r = 1 :=
  (eq_starConvexRateRoot_of_pos_of_starConvexRatePoly_eq_zero hμ hs hsq le_rfl hr zero_lt_one
    (by simp [starConvexRatePoly_one])).symm

/-- When `s < q` and `r = 0`, `starConvexRateRoot q s μ_s C 0 = 1`. -/
theorem starConvexRateRoot_eq_one_of_r_eq_zero {q s μ_s C : ℝ}
    (hμ : 0 < μ_s) (hs : 2 ≤ s) (hsq : s < q) (hC : 0 ≤ C) :
    starConvexRateRoot q s μ_s C 0 = 1 :=
  (eq_starConvexRateRoot_of_pos_of_starConvexRatePoly_eq_zero hμ hs hsq.le hC le_rfl zero_lt_one
    (by rw [starConvexRatePoly_one, Real.zero_rpow (by linarith : q - s ≠ 0), mul_zero,
      neg_zero])).symm

/-- Antitonicity of `starConvexRateRoot q s μ_s C` in `r ≥ 0`. -/
theorem starConvexRateRoot_antitone {q s μ_s C r₁ r₂ : ℝ}
    (hμ : 0 < μ_s) (hs : 2 ≤ s) (hsq : s ≤ q) (hC : 0 ≤ C) (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂) :
    starConvexRateRoot q s μ_s C r₂ ≤ starConvexRateRoot q s μ_s C r₁ := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans hrr
  set η₁ := starConvexRateRoot q s μ_s C r₁
  set η₂ := starConvexRateRoot q s μ_s C r₂
  have h1 := starConvexRatePoly_starConvexRateRoot hμ hs hsq hC hr₁
  have h2 := starConvexRatePoly_starConvexRateRoot hμ hs hsq hC hr₂
  have hpoly : starConvexRatePoly q s μ_s C r₂ η₂ ≤ starConvexRatePoly q s μ_s C r₁ η₂ := by
    rw [starConvexRatePoly_def, starConvexRatePoly_def]
    have hmul := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₁ hrr (sub_nonneg.mpr hsq))
      (mul_nonneg (Real.rpow_nonneg (starConvexRateRoot_pos q s μ_s C r₂).le (q - 1)) hC)
    linarith
  by_contra! hgt
  have hlt := strictAntiOn_starConvexRatePoly hμ hs hsq hC hr₁
    (starConvexRateRoot_pos _ _ _ _ _).le (starConvexRateRoot_pos _ _ _ _ _).le hgt
  linarith

/-- When `s < q`, `starConvexRateRoot q s μ_s C r → 1` as `r → 0⁺`. -/
theorem tendsto_starConvexRateRoot_one {q s μ_s C : ℝ}
    (hμ : 0 < μ_s) (hs : 2 ≤ s) (hsq : s < q) (hC : 0 ≤ C) :
    Tendsto (fun r ↦ starConvexRateRoot q s μ_s C r) (𝓝[≥] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η₀ : ℝ := max (1 / 2) (1 - ε / 2)
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hη₀_lt : η₀ < 1 := max_lt (by norm_num) (by linarith)
  have hnum_pos : 0 < (1 - η₀) * (μ_s / s) := mul_pos (by linarith) (div_pos hμ (by linarith))
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · exact ⟨1, one_pos, fun r hr _ ↦ by
      rw [starConvexRateRoot_eq_one_of_C_eq_zero hμ hs hsq.le hr, dist_self]; exact hε⟩
  · have hqs_pos : 0 < q - s := sub_pos.mpr hsq
    let δ : ℝ := (((1 - η₀) * (μ_s / s)) / (2 * C)) ^ (1 / (q - s))
    refine ⟨δ, Real.rpow_pos_of_pos (div_pos hnum_pos (by positivity)) _, fun r hr hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr] at hdist
    have hδ_pow : δ ^ (q - s) = ((1 - η₀) * (μ_s / s)) / (2 * C) := by
      dsimp [δ]; rw [← Real.rpow_mul (div_pos hnum_pos (by positivity)).le,
        one_div_mul_cancel hqs_pos.ne', Real.rpow_one]
    have hcr : η₀ ^ (q - 1) * C * r ^ (q - s) < (1 - η₀) * (μ_s / s) := calc
      η₀ ^ (q - 1) * C * r ^ (q - s) ≤ 1 * C * r ^ (q - s) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_one hη₀_pos.le hη₀_lt.le (by linarith))
          hC_pos.le) (Real.rpow_nonneg hr _)
      _ < C * (((1 - η₀) * (μ_s / s)) / (2 * C)) := by
          rw [one_mul, ← hδ_pow]
          exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr hdist hqs_pos) hC_pos
      _ = ((1 - η₀) * (μ_s / s)) / 2 := by field_simp [hC_pos.ne']
      _ < (1 - η₀) * (μ_s / s) := by linarith
    have hpoly_pos : 0 < starConvexRatePoly q s μ_s C r η₀ := by
      rw [starConvexRatePoly_def]; linarith
    have hpoly_root := starConvexRatePoly_starConvexRateRoot hμ hs hsq.le hC_pos.le hr
    have hlt_root : η₀ < starConvexRateRoot q s μ_s C r := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq, hpoly_root] at hpoly_pos; exact lt_irrefl 0 hpoly_pos
      · have := strictAntiOn_starConvexRatePoly hμ hs hsq.le hC_pos.le hr
          (starConvexRateRoot_pos _ _ _ _ _).le hη₀_pos.le hlt
        linarith
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (starConvexRateRoot_le_one _ _ _ _ _)),
      neg_sub]
    linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]

/-- When `s < q`, `1 - starConvexRateRoot q s μ_s C r → 0` as `r → 0⁺`. -/
theorem tendsto_one_sub_starConvexRateRoot_zero {q s μ_s C : ℝ}
    (hμ : 0 < μ_s) (hs : 2 ≤ s) (hsq : s < q) (hC : 0 ≤ C) :
    Tendsto (fun r ↦ 1 - starConvexRateRoot q s μ_s C r) (𝓝[≥] 0) (𝓝 0) := by
  simpa only [sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_starConvexRateRoot_one hμ hs hsq hC)

/-- Exact one-step contraction lemma for any model `M` majorizing `f` at `x_next`, minimized at
`x_next`, and upper-bounded by `f y + C * localNorm f x (y - x) ^ q`. -/
theorem one_step_starConvex_contraction
    {d : ℕ} {f M : EuclideanSpace ℝ (Fin d) → ℝ} {x x_next x_star : EuclideanSpace ℝ (Fin d)}
    {q s μ_s C : ℝ} (hconv : IsUniformlyStarConvex f x_star s μ_s)
    (hμ : 0 < μ_s) (hsq : s ≤ q) (hC : 0 ≤ C)
    (hmaj : f x_next ≤ M x_next) (hminM : IsMinOn M Set.univ x_next)
    (hupper : ∀ y, M y ≤ f y + C * localNorm f x (y - x) ^ q) :
    f x_next - f x_star ≤
      (1 - starConvexRateRoot q s μ_s C (localNorm f x (x - x_star))) * (f x - f x_star) := by
  let r := localNorm f x (x - x_star)
  let η := starConvexRateRoot q s μ_s C r
  have hr : 0 ≤ r := localNorm_nonneg f x (x - x_star)
  have hη_pos : 0 < η := starConvexRateRoot_pos q s μ_s C r
  have hη_le : η ≤ 1 := starConvexRateRoot_le_one q s μ_s C r
  let y := (1 - η) • x + η • x_star
  have hy_sub : y - x = (-η) • (x - x_star) := by
    dsimp [y]; rw [sub_smul, one_smul, neg_smul, smul_sub]; abel
  have hnorm_y : localNorm f x (y - x) = η * r := by
    rw [hy_sub, localNorm_smul, abs_neg, abs_of_pos hη_pos]
  have hM_le : f x_next ≤ f y + C * (η * r) ^ q :=
    hmaj.trans ((hminM (mem_univ y)).trans ((hupper y).trans_eq (by rw [hnorm_y])))
  have hsc : f y ≤ (1 - η) * f x + η * f x_star - ((1 - η) * η * μ_s / s) * r ^ s := by
    have h := hconv.ineq x ⟨sub_nonneg.mpr hη_le, by linarith⟩
    have hpt : (1 - η) • x + (1 - (1 - η)) • x_star = y := by dsimp [y]; rw [sub_sub_cancel]
    rwa [hpt, sub_sub_cancel] at h
  rcases eq_or_lt_of_le hr with hr0 | hr_pos
  · rw [← hr0, mul_zero, Real.zero_rpow (by linarith [hconv.s_ge_two, hsq] : q ≠ 0),
      mul_zero, add_zero] at hM_le
    rw [← hr0, Real.zero_rpow (by linarith [hconv.s_ge_two] : s ≠ 0), mul_zero, sub_zero] at hsc
    linarith
  · have hη_pow : η ^ q = η * η ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add hη_pos, Real.rpow_one]
    have hr_pow : r ^ q = r ^ s * r ^ (q - s) := by
      conv_lhs => rw [show q = s + (q - s) by ring, Real.rpow_add hr_pos]
    have hroot := starConvexRatePoly_starConvexRateRoot hμ hconv.s_ge_two hsq hC hr
    rw [starConvexRatePoly_def] at hroot
    have hzero : -((1 - η) * η * μ_s / s) * r ^ s + C * (η * r) ^ q = 0 := by
      rw [Real.mul_rpow hη_pos.le hr_pos.le, hη_pow, hr_pow]
      calc -((1 - η) * η * μ_s / s) * r ^ s + C * (η * η ^ (q - 1) * (r ^ s * r ^ (q - s)))
          = -(η * r ^ s) * ((1 - η) * (μ_s / s) - η ^ (q - 1) * C * r ^ (q - s)) := by ring
        _ = 0 := by rw [hroot, mul_zero]
    have hcomb : f x_next ≤ (1 - η) * f x + η * f x_star := by
      calc f x_next ≤ f y + C * (η * r) ^ q := hM_le
        _ ≤ ((1 - η) * f x + η * f x_star - ((1 - η) * η * μ_s / s) * r ^ s) +
              C * (η * r) ^ q := add_le_add hsc le_rfl
        _ = (1 - η) * f x + η * f x_star := by linarith [hzero]
    linarith

/-- Product unrolling for any sequence satisfying the one-step star-convexity contraction. -/
theorem starConvex_suboptimality_prod
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)} {q s μ_s C : ℝ}
    (hstep : ∀ k : ℕ, f (x (k + 1)) - f x_star ≤
      (1 - starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star))) * (f (x k) - f x_star))
    (k : ℕ) :
    f (x k) - f x_star ≤ (f (x 0) - f x_star) *
      ∏ t ∈ Finset.range k,
        (1 - starConvexRateRoot q s μ_s C (localNorm f (x t) (x t - x_star))) := by
  induction k with
  | zero => simp
  | @succ m ih =>
    have hnn := sub_nonneg.mpr
      (starConvexRateRoot_le_one q s μ_s C (localNorm f (x m) (x m - x_star)))
    calc f (x (m + 1)) - f x_star
        ≤ (1 - starConvexRateRoot q s μ_s C (localNorm f (x m) (x m - x_star))) *
            (f (x m) - f x_star) := hstep m
      _ ≤ (1 - starConvexRateRoot q s μ_s C (localNorm f (x m) (x m - x_star))) *
            ((f (x 0) - f x_star) * ∏ t ∈ Finset.range m,
              (1 - starConvexRateRoot q s μ_s C (localNorm f (x t) (x t - x_star)))) :=
          mul_le_mul_of_nonneg_left ih hnn
      _ = (f (x 0) - f x_star) * ∏ t ∈ Finset.range (m + 1),
            (1 - starConvexRateRoot q s μ_s C (localNorm f (x t) (x t - x_star))) := by
          rw [Finset.prod_range_succ]; ring

/-- Global linear convergence when `q = s`. -/
theorem starConvex_suboptimality_linear
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)} {s μ_s C : ℝ}
    (hconv : IsUniformlyStarConvex f x_star s μ_s) (hmin : IsMinOn f Set.univ x_star)
    (hμ : 0 < μ_s) (hC : 0 ≤ C)
    (hstep : ∀ k : ℕ, f (x (k + 1)) - f x_star ≤
      (1 - starConvexRateRoot s s μ_s C (localNorm f (x k) (x k - x_star))) *
        (f (x k) - f x_star)) :
    let ρ := 1 - starConvexRateRoot s s μ_s C 0
    0 ≤ ρ ∧ ρ < 1 ∧ (∀ k : ℕ, f (x k) - f x_star ≤ ρ ^ k * (f (x 0) - f x_star)) ∧
      Tendsto (fun k ↦ f (x k) - f x_star) atTop (𝓝 0) := by
  intro ρ
  have hρ0 : 0 ≤ ρ := sub_nonneg.mpr (starConvexRateRoot_le_one _ _ _ _ _)
  have hρ1 : ρ < 1 := sub_lt_self 1 (starConvexRateRoot_pos _ _ _ _ _)
  have hrate : ∀ k : ℕ, f (x k) - f x_star ≤ ρ ^ k * (f (x 0) - f x_star) := fun k ↦ by
    have hprod := starConvex_suboptimality_prod hstep k
    have hconst : ∀ t ∈ Finset.range k,
        1 - starConvexRateRoot s s μ_s C (localNorm f (x t) (x t - x_star)) = ρ := fun t _ ↦ by
      dsimp [ρ]; rw [starConvexRateRoot_eq_of_q_eq_s hμ hconv.s_ge_two hC (localNorm_nonneg _ _ _)]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range, mul_comm] at hprod
    exact hprod
  have ht0 : Tendsto (fun k : ℕ ↦ ρ ^ k * (f (x 0) - f x_star)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (f (x 0) - f x_star)
  exact ⟨hρ0, hρ1, hrate, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
    (fun k ↦ sub_nonneg.mpr (hmin (mem_univ (x k)))) hrate⟩

/-- Global superlinear convergence when `s < q`. -/
theorem starConvex_superlinear
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)} {q s μ_s C : ℝ}
    (hconv : IsUniformlyStarConvex f x_star s μ_s) (hmin : IsMinOn f Set.univ x_star)
    (hμ : 0 < μ_s) (hsq : s < q) (hC : 0 ≤ C)
    (hstep : ∀ k : ℕ, f (x (k + 1)) - f x_star ≤
      (1 - starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star))) *
        (f (x k) - f x_star)) :
    (∀ k : ℕ, localNorm f (x (k + 1)) (x (k + 1) - x_star) ≤ localNorm f (x k) (x k - x_star) →
      starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)) ≤
        starConvexRateRoot q s μ_s C (localNorm f (x (k + 1)) (x (k + 1) - x_star))) ∧
      Tendsto (fun k ↦ f (x k) - f x_star) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ localNorm f (x k) (x k - x_star)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)))
        atTop (𝓝 1) ∧
      Tendsto (fun k ↦ 1 - starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)))
        atTop (𝓝 0) := by
  have hs := hconv.s_ge_two
  have hs_pos : 0 < s := by linarith
  have hanti : ∀ k : ℕ,
      localNorm f (x (k + 1)) (x (k + 1) - x_star) ≤ localNorm f (x k) (x k - x_star) →
        starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)) ≤
          starConvexRateRoot q s μ_s C (localNorm f (x (k + 1)) (x (k + 1) - x_star)) :=
    fun k hk ↦ starConvexRateRoot_antitone hμ hs hsq.le hC (localNorm_nonneg _ _ _) hk
  have hle0 : ∀ k : ℕ, f (x k) - f x_star ≤ f (x 0) - f x_star := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | @succ m ih =>
      have h1 : 1 - starConvexRateRoot q s μ_s C (localNorm f (x m) (x m - x_star)) ≤ 1 := by
        linarith [starConvexRateRoot_pos q s μ_s C (localNorm f (x m) (x m - x_star))]
      exact ((hstep m).trans (mul_le_of_le_one_left
        (sub_nonneg.mpr (hmin (mem_univ (x m)))) h1)).trans ih
  let R₀ := (2 * s * (f (x 0) - f x_star) / μ_s) ^ (1 / s)
  have hr_le_R₀ : ∀ k : ℕ, localNorm f (x k) (x k - x_star) ≤ R₀ := fun k ↦ by
    have hnorm := hconv.localNorm_rpow_le_sub_min hmin (x k)
    have hpow : localNorm f (x k) (x k - x_star) ^ s ≤ 2 * s * (f (x 0) - f x_star) / μ_s := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hnorm
      rw [le_div_iff₀ hμ, mul_comm (localNorm f (x k) (x k - x_star) ^ s) μ_s]
      exact hnorm.trans ((mul_le_mul_of_nonneg_right (hle0 k) (by positivity)).trans_eq (by ring))
    calc localNorm f (x k) (x k - x_star)
        = (localNorm f (x k) (x k - x_star) ^ s) ^ (1 / s) := by
          rw [← Real.rpow_mul (localNorm_nonneg _ _ _), mul_one_div_cancel hs_pos.ne',
            Real.rpow_one]
      _ ≤ R₀ := Real.rpow_le_rpow (Real.rpow_nonneg (localNorm_nonneg _ _ _) s) hpow
          (div_nonneg zero_le_one hs_pos.le)
  let ρ₀ := 1 - starConvexRateRoot q s μ_s C R₀
  have hρ₀_nn : 0 ≤ ρ₀ := sub_nonneg.mpr (starConvexRateRoot_le_one _ _ _ _ _)
  have hρ₀_lt : ρ₀ < 1 := sub_lt_self 1 (starConvexRateRoot_pos _ _ _ _ _)
  have hstep_ρ₀ : ∀ k : ℕ, f (x k) - f x_star ≤ ρ₀ ^ k * (f (x 0) - f x_star) := fun k ↦ by
    induction k with
    | zero => simp
    | @succ m ih =>
      have h1 : 1 - starConvexRateRoot q s μ_s C (localNorm f (x m) (x m - x_star)) ≤ ρ₀ := by
        have := starConvexRateRoot_antitone hμ hs hsq.le hC (localNorm_nonneg _ _ _) (hr_le_R₀ m)
        dsimp [ρ₀]; linarith
      calc f (x (m + 1)) - f x_star
          ≤ (1 - starConvexRateRoot q s μ_s C (localNorm f (x m) (x m - x_star))) *
              (f (x m) - f x_star) := hstep m
        _ ≤ ρ₀ * (f (x m) - f x_star) :=
            mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (hmin (mem_univ (x m))))
        _ ≤ ρ₀ * (ρ₀ ^ m * (f (x 0) - f x_star)) := mul_le_mul_of_nonneg_left ih hρ₀_nn
        _ = ρ₀ ^ (m + 1) * (f (x 0) - f x_star) := by rw [pow_succ']; ring
  have ht0 : Tendsto (fun k : ℕ ↦ ρ₀ ^ k * (f (x 0) - f x_star)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀_nn hρ₀_lt).mul_const
      (f (x 0) - f x_star)
  have ht_f := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
    (fun k ↦ sub_nonneg.mpr (hmin (mem_univ (x k)))) hstep_ρ₀
  have ht_r_pow : Tendsto (fun k ↦ localNorm f (x k) (x k - x_star) ^ s) atTop (𝓝 0) := by
    have hc_pos : 0 < (2 * s / μ_s) := div_pos (by linarith) hμ
    have ht_scaled : Tendsto (fun k ↦ (2 * s / μ_s) * (f (x k) - f x_star)) atTop (𝓝 0) := by
      simpa using ht_f.const_mul (2 * s / μ_s)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_scaled
      (fun k ↦ Real.rpow_nonneg (localNorm_nonneg _ _ _) s) fun k ↦ ?_
    calc localNorm f (x k) (x k - x_star) ^ s
        = (2 * s / μ_s) * ((μ_s / (2 * s)) * localNorm f (x k) (x k - x_star) ^ s) := by
          field_simp [hμ.ne', hs_pos.ne']
      _ ≤ (2 * s / μ_s) * (f (x k) - f x_star) :=
          mul_le_mul_of_nonneg_left (hconv.localNorm_rpow_le_sub_min hmin (x k)) hc_pos.le
  have ht_r : Tendsto (fun k ↦ localNorm f (x k) (x k - x_star)) atTop (𝓝 0) := by
    have ht_comp :=
      ((Real.continuous_rpow_const (div_nonneg zero_le_one hs_pos.le)).tendsto 0).comp ht_r_pow
    rw [Real.zero_rpow (one_div_ne_zero hs_pos.ne')] at ht_comp
    refine ht_comp.congr fun k ↦ ?_
    dsimp [Function.comp_def]
    rw [← Real.rpow_mul (localNorm_nonneg _ _ _), mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  have ht_within : Tendsto (fun k ↦ localNorm f (x k) (x k - x_star)) atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_r
      (Eventually.of_forall fun k ↦ localNorm_nonneg _ _ _)
  exact ⟨hanti, ht_f, ht_r, (tendsto_starConvexRateRoot_one hμ hs hsq hC).comp ht_within,
    (tendsto_one_sub_starConvexRateRoot_zero hμ hs hsq hC).comp ht_within⟩

/-- Combined Theorem 7 convergence guarantees (`prod`, `q = s` linear, `s < q` superlinear). -/
def StarConvexConvergence {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (x_star : EuclideanSpace ℝ (Fin d))
    (q s μ_s C : ℝ) : Prop :=
  (∀ k : ℕ, f (x k) - f x_star ≤ (f (x 0) - f x_star) * ∏ t ∈ Finset.range k,
    (1 - starConvexRateRoot q s μ_s C (localNorm f (x t) (x t - x_star)))) ∧
  (q = s → (∀ k : ℕ, f (x k) - f x_star ≤ (1 - starConvexRateRoot s s μ_s C 0) ^ k *
    (f (x 0) - f x_star)) ∧ Tendsto (fun k ↦ f (x k) - f x_star) atTop (𝓝 0)) ∧
  (s < q → (∀ k : ℕ, localNorm f (x (k + 1)) (x (k + 1) - x_star) ≤
      localNorm f (x k) (x k - x_star) →
    starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)) ≤
      starConvexRateRoot q s μ_s C (localNorm f (x (k + 1)) (x (k + 1) - x_star))) ∧
    Tendsto (fun k ↦ f (x k) - f x_star) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ localNorm f (x k) (x k - x_star)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star))) atTop (𝓝 1) ∧
    Tendsto (fun k ↦ 1 - starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)))
      atTop (𝓝 0))

lemma starConvexConvergence_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (x_star : EuclideanSpace ℝ (Fin d)) (q s μ_s C : ℝ) :
    StarConvexConvergence f x x_star q s μ_s C =
      ((∀ k : ℕ, f (x k) - f x_star ≤ (f (x 0) - f x_star) * ∏ t ∈ Finset.range k,
        (1 - starConvexRateRoot q s μ_s C (localNorm f (x t) (x t - x_star)))) ∧
      (q = s → (∀ k : ℕ, f (x k) - f x_star ≤ (1 - starConvexRateRoot s s μ_s C 0) ^ k *
        (f (x 0) - f x_star)) ∧ Tendsto (fun k ↦ f (x k) - f x_star) atTop (𝓝 0)) ∧
      (s < q → (∀ k : ℕ, localNorm f (x (k + 1)) (x (k + 1) - x_star) ≤
          localNorm f (x k) (x k - x_star) →
        starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)) ≤
          starConvexRateRoot q s μ_s C (localNorm f (x (k + 1)) (x (k + 1) - x_star))) ∧
        Tendsto (fun k ↦ f (x k) - f x_star) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ localNorm f (x k) (x k - x_star)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)))
          atTop (𝓝 1) ∧
        Tendsto (fun k ↦ 1 - starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)))
          atTop (𝓝 0))) := by
  unfold StarConvexConvergence; rfl

@[grind =]
lemma starConvexConvergence_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)} {q s μ_s C : ℝ} :
    StarConvexConvergence f x x_star q s μ_s C ↔
      (∀ k : ℕ, f (x k) - f x_star ≤ (f (x 0) - f x_star) * ∏ t ∈ Finset.range k,
        (1 - starConvexRateRoot q s μ_s C (localNorm f (x t) (x t - x_star)))) ∧
      (q = s → (∀ k : ℕ, f (x k) - f x_star ≤ (1 - starConvexRateRoot s s μ_s C 0) ^ k *
        (f (x 0) - f x_star)) ∧ Tendsto (fun k ↦ f (x k) - f x_star) atTop (𝓝 0)) ∧
      (s < q → (∀ k : ℕ, localNorm f (x (k + 1)) (x (k + 1) - x_star) ≤
          localNorm f (x k) (x k - x_star) →
        starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)) ≤
          starConvexRateRoot q s μ_s C (localNorm f (x (k + 1)) (x (k + 1) - x_star))) ∧
        Tendsto (fun k ↦ f (x k) - f x_star) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ localNorm f (x k) (x k - x_star)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)))
          atTop (𝓝 1) ∧
        Tendsto (fun k ↦ 1 - starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star)))
          atTop (𝓝 0)) := by
  rw [starConvexConvergence_def]

private lemma starConvex_convergence_of_one_step {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)} {q s μ_s C : ℝ}
    (hconv : IsUniformlyStarConvex f x_star s μ_s) (hmin : IsMinOn f Set.univ x_star)
    (hμ : 0 < μ_s) (hC : 0 ≤ C)
    (hstep : ∀ k : ℕ, f (x (k + 1)) - f x_star ≤
      (1 - starConvexRateRoot q s μ_s C (localNorm f (x k) (x k - x_star))) *
        (f (x k) - f x_star)) :
    StarConvexConvergence f x x_star q s μ_s C := by
  rw [starConvexConvergence_iff]
  refine ⟨starConvex_suboptimality_prod hstep, fun heq ↦ ?_,
    fun hlt ↦ starConvex_superlinear hconv hmin hμ hlt hC hstep⟩
  have hlin := starConvex_suboptimality_linear hconv hmin hμ hC (by simpa [heq] using hstep)
  exact ⟨hlin.2.2.1, hlin.2.2.2⟩

end StarConvexRateAnalysis

/-! ### Theorem 7 for `p = 2` and `p = 3` -/

section TheoremSixInstantiations

variable {d : ℕ}

/-- `regTaylorStep f σ ν x` always lies in `newtonSegment f x`. -/
theorem regTaylorStep_mem_newtonSegment (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (σ ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) : regTaylorStep f σ ν x ∈ newtonSegment f x := by
  have h := rootStepsize_mem_Ioc f σ ν x
  exact mem_newtonSegment_iff.mpr
    ⟨rootStepsize f σ ν x, ⟨h.1.le, h.2⟩, (regTaylorStep_def f σ ν x).symm⟩

/-- Iterate sequence generated by `regTaylorStep f σ ν` starting from `x₀`. -/
noncomputable def regTaylorSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ν : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => regTaylorStep f σ ν (regTaylorSeq f σ ν x₀ k)

@[simp]
lemma regTaylorSeq_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ν : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : regTaylorSeq f σ ν x₀ 0 = x₀ := by unfold regTaylorSeq; rfl

@[simp]
lemma regTaylorSeq_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ν : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    regTaylorSeq f σ ν x₀ (k + 1) = regTaylorStep f σ ν (regTaylorSeq f σ ν x₀ k) := by
  conv_lhs => unfold regTaylorSeq

/-- Majorization `f y ≤ regTaylorModel f σ ν x y` under `IsLocalHessianHolder f ν M_q` when
`M_q / (1 + ν) ≤ σ`. -/
theorem IsLocalHessianHolder.le_regTaylorModel
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q σ : ℝ} (hf : IsLocalHessianHolder f ν M_q)
    (hσ : M_q / (1 + ν) ≤ σ) (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ regTaylorModel f σ ν x y := by
  have h2ν : 0 < 2 + ν := by linarith [hf.nu_nonneg]
  have hrem := (abs_le.mp (hf.abs_sub_secondOrderTaylor_le x y)).2
  have hcoef : M_q / ((1 + ν) * (2 + ν)) ≤ σ / (2 + ν) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right hσ h2ν.le
  have hmul := mul_le_mul_of_nonneg_right hcoef
    (Real.rpow_nonneg (localNorm_nonneg f x (y - x)) (2 + ν))
  rw [regTaylorModel_def]; linarith

/-- Upper bound on `regTaylorModel` under `IsLocalHessianHolder f ν M_q`. -/
theorem IsLocalHessianHolder.regTaylorModel_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q : ℝ}
    (hf : IsLocalHessianHolder f ν M_q) (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    regTaylorModel f σ ν x y ≤
      f y + (M_q / ((1 + ν) * (2 + ν)) + σ / (2 + ν)) * localNorm f x (y - x) ^ (2 + ν) := by
  have hrem := (abs_le.mp (hf.abs_sub_secondOrderTaylor_le x y)).1
  rw [regTaylorModel_def]; linarith

/-- Theorem 7, one-step contraction for `p = 2` with
`regTaylorStep f σ ν` when `M_q / (1 + ν) ≤ σ`. -/
theorem IsLocalHessianHolder.regTaylorStep_starConvex_one_step
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q σ s μ_s : ℝ}
    (hf2 : IsLocalHessianHolder f ν M_q) (hσ : M_q / (1 + ν) ≤ σ)
    {x x_star : EuclideanSpace ℝ (Fin d)} (hconv : IsUniformlyStarConvex f x_star s μ_s)
    (hμ : 0 < μ_s) (hs : s ≤ 2 + ν) :
    let C := M_q / ((1 + ν) * (2 + ν)) + σ / (2 + ν)
    f (regTaylorStep f σ ν x) - f x_star ≤
      (1 - starConvexRateRoot (2 + ν) s μ_s C (localNorm f x (x - x_star))) *
        (f x - f x_star) := by
  have h1ν : 0 < 1 + ν := by linarith [hf2.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf2.nu_nonneg]
  have hM_nn := hf2.nonneg
  have hσ_nn : 0 ≤ σ := (div_nonneg hM_nn h1ν.le).trans hσ
  exact one_step_starConvex_contraction hconv hμ hs (by positivity)
    (hf2.le_regTaylorModel hσ x (regTaylorStep f σ ν x))
    (isMinOn_regTaylorModel_regTaylorStep hf2.hasPosDefHessian hσ_nn hf2.nu_nonneg x)
    (hf2.regTaylorModel_le σ x)

/-- Theorem 7, convergence guarantees for `p = 2` with
`regTaylorSeq f σ ν` (`M_q / (1 + ν) ≤ σ`). -/
theorem IsLocalHessianHolder.regTaylorSeq_starConvex_convergence
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q σ s μ_s : ℝ}
    (hf2 : IsLocalHessianHolder f ν M_q) (hσ : M_q / (1 + ν) ≤ σ)
    {x₀ x_star : EuclideanSpace ℝ (Fin d)} (hconv : IsUniformlyStarConvex f x_star s μ_s)
    (hmin : IsMinOn f Set.univ x_star) (hμ : 0 < μ_s) (hs : s ≤ 2 + ν) :
    StarConvexConvergence f (regTaylorSeq f σ ν x₀) x_star (2 + ν) s μ_s
      (M_q / ((1 + ν) * (2 + ν)) + σ / (2 + ν)) := by
  have h1ν : 0 < 1 + ν := by linarith [hf2.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf2.nu_nonneg]
  have hM_nn := hf2.nonneg
  have hσ_nn : 0 ≤ σ := (div_nonneg hM_nn h1ν.le).trans hσ
  exact starConvex_convergence_of_one_step hconv hmin hμ (by positivity) fun k ↦ by
    rw [regTaylorSeq_succ]; exact hf2.regTaylorStep_starConvex_one_step hσ hconv hμ hs

/-- Theorem 7, one-step contraction for Greedy Newton (`p = 2`)
for every `σ ≥ M_q / (1 + ν)`. -/
theorem IsGreedyNewtonStep.starConvex_one_step_of_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x x_next x_star : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next) {ν M_q σ s μ_s : ℝ}
    (hf2 : IsLocalHessianHolder f ν M_q) (hσ : M_q / (1 + ν) ≤ σ)
    (hconv : IsUniformlyStarConvex f x_star s μ_s) (hμ : 0 < μ_s) (hs : s ≤ 2 + ν) :
    let C := M_q / ((1 + ν) * (2 + ν)) + σ / (2 + ν)
    f x_next - f x_star ≤
      (1 - starConvexRateRoot (2 + ν) s μ_s C (localNorm f x (x - x_star))) *
        (f x - f x_star) := by
  have hopt : f x_next ≤ f (regTaylorStep f σ ν x) :=
    (isGreedyNewtonStep_iff.mp hstep).2 (regTaylorStep_mem_newtonSegment f σ ν x)
  linarith [hf2.regTaylorStep_starConvex_one_step hσ hconv hμ hs (x := x)]

/-- Theorem 7, sharp one-step contraction for Greedy Newton
(`p = 2`) at `σ = M_q / (1 + ν)` (`C = 2 * M_q / ((1 + ν) * (2 + ν))`). -/
theorem IsGreedyNewtonStep.starConvex_one_step
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x x_next x_star : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next) {ν M_q s μ_s : ℝ}
    (hf2 : IsLocalHessianHolder f ν M_q) (hconv : IsUniformlyStarConvex f x_star s μ_s)
    (hμ : 0 < μ_s) (hs : s ≤ 2 + ν) :
    let C := 2 * M_q / ((1 + ν) * (2 + ν))
    f x_next - f x_star ≤
      (1 - starConvexRateRoot (2 + ν) s μ_s C (localNorm f x (x - x_star))) *
        (f x - f x_star) := by
  have h := hstep.starConvex_one_step_of_ge hf2 le_rfl hconv hμ hs
  rwa [show M_q / ((1 + ν) * (2 + ν)) + M_q / (1 + ν) / (2 + ν) =
    2 * M_q / ((1 + ν) * (2 + ν)) by rw [div_div]; ring] at h

/-- Theorem 7, convergence guarantees for `IsGreedyNewtonSeq`
(`p = 2`) across every `σ ≥ M_q / (1 + ν)`. -/
theorem IsGreedyNewtonSeq.starConvex_convergence_of_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsGreedyNewtonSeq f x) {ν M_q σ s μ_s : ℝ} (hf2 : IsLocalHessianHolder f ν M_q)
    (hσ : M_q / (1 + ν) ≤ σ) {x_star : EuclideanSpace ℝ (Fin d)}
    (hconv : IsUniformlyStarConvex f x_star s μ_s) (hmin : IsMinOn f Set.univ x_star)
    (hμ : 0 < μ_s) (hs : s ≤ 2 + ν) :
    StarConvexConvergence f x x_star (2 + ν) s μ_s (M_q / ((1 + ν) * (2 + ν)) + σ / (2 + ν)) := by
  have h1ν : 0 < 1 + ν := by linarith [hf2.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf2.nu_nonneg]
  have hM_nn := hf2.nonneg
  have hσ_nn : 0 ≤ σ := (div_nonneg hM_nn h1ν.le).trans hσ
  exact starConvex_convergence_of_one_step hconv hmin hμ (by positivity) fun k ↦
    (isGreedyNewtonSeq_iff.mp hseq k).starConvex_one_step_of_ge hf2 hσ hconv hμ hs

/-- Theorem 7, sharp parameter-free convergence guarantees for
`IsGreedyNewtonSeq` (`p = 2`) with `C = 2 * M_q / ((1 + ν) * (2 + ν))`. -/
theorem IsGreedyNewtonSeq.starConvex_convergence
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsGreedyNewtonSeq f x) {ν M_q s μ_s : ℝ} (hf2 : IsLocalHessianHolder f ν M_q)
    {x_star : EuclideanSpace ℝ (Fin d)} (hconv : IsUniformlyStarConvex f x_star s μ_s)
    (hmin : IsMinOn f Set.univ x_star) (hμ : 0 < μ_s) (hs : s ≤ 2 + ν) :
    StarConvexConvergence f x x_star (2 + ν) s μ_s (2 * M_q / ((1 + ν) * (2 + ν))) := by
  have h := hseq.starConvex_convergence_of_ge hf2 le_rfl hconv hmin hμ hs
  rwa [show M_q / ((1 + ν) * (2 + ν)) + M_q / (1 + ν) / (2 + ν) =
    2 * M_q / ((1 + ν) * (2 + ν)) by rw [div_div]; ring] at h

/-- Theorem 7, one-step contraction for third-order OPTAMI
(`p = 3`, `IsThirdOrderOptamiStep f σ ν`) when `M_q / ((1 + ν) * (2 + ν)) ≤ σ`. -/
theorem IsThirdOrderOptamiStep.starConvex_one_step
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {σ ν : ℝ} {x x_next x_star : EuclideanSpace ℝ (Fin d)}
    (hstep : IsThirdOrderOptamiStep f σ ν x x_next) {M_q s μ_s : ℝ}
    (hf3 : IsLocalThirdDerivHolder f ν M_q) (hσ : M_q / ((1 + ν) * (2 + ν)) ≤ σ)
    (hconv : IsUniformlyStarConvex f x_star s μ_s) (hμ : 0 < μ_s) (hs : s ≤ 3 + ν) :
    let C := M_q / ((1 + ν) * (2 + ν) * (3 + ν)) + σ / (3 + ν)
    f x_next - f x_star ≤
      (1 - starConvexRateRoot (3 + ν) s μ_s C (localNorm f x (x - x_star))) *
        (f x - f x_star) := by
  have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
  have h3ν : 0 < 3 + ν := by linarith [hf3.nu_nonneg]
  have hM_nn := hf3.nonneg
  have hσ_nn : 0 ≤ σ := (div_nonneg hM_nn (mul_nonneg h1ν.le h2ν.le)).trans hσ
  exact one_step_starConvex_contraction hconv hμ hs (by positivity)
    (hf3.le_regThirdOrderModel hσ x x_next) (isThirdOrderOptamiStep_iff.mp hstep)
    (hf3.regThirdOrderModel_le σ x)

/-- Theorem 7, convergence guarantees for third-order OPTAMI
sequences (`p = 3`) when `M_q / ((1 + ν) * (2 + ν)) ≤ σ`. -/
theorem IsThirdOrderOptamiSeq.starConvex_convergence
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {σ ν : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsThirdOrderOptamiSeq f σ ν x) {M_q s μ_s : ℝ}
    (hf3 : IsLocalThirdDerivHolder f ν M_q) (hσ : M_q / ((1 + ν) * (2 + ν)) ≤ σ)
    {x_star : EuclideanSpace ℝ (Fin d)} (hconv : IsUniformlyStarConvex f x_star s μ_s)
    (hmin : IsMinOn f Set.univ x_star) (hμ : 0 < μ_s) (hs : s ≤ 3 + ν) :
    StarConvexConvergence f x x_star (3 + ν) s μ_s
      (M_q / ((1 + ν) * (2 + ν) * (3 + ν)) + σ / (3 + ν)) := by
  have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
  have h3ν : 0 < 3 + ν := by linarith [hf3.nu_nonneg]
  have hM_nn := hf3.nonneg
  have hσ_nn : 0 ≤ σ := (div_nonneg hM_nn (mul_nonneg h1ν.le h2ν.le)).trans hσ
  exact starConvex_convergence_of_one_step hconv hmin hμ (by positivity) fun k ↦
    (isThirdOrderOptamiSeq_iff.mp hseq k).starConvex_one_step hf3 hσ hconv hμ hs

end TheoremSixInstantiations

end Papers.arxiv_2405_18926
