module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06469.Defs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Papers.arxiv_2409_06469.DiscreteSimplex

/-!
# Generalised Binomial Product Convergence and Quantitative Speed Bounds

This module proves the fixed-point projection properties of strongly power-convergent
contractions, the introductory operator-norm binomial limit for bounded projections, the
simplex-summand workhorse convergence lemma, and the quantitative strong generalised binomial
formula of Robert Salzmann, *Quantitative Quantum Zeno and Strong Damping Limits in Strong
Topology* (`arXiv:2409.06469v1`).

## Main declarations
- Fixed-point & uniform speed API: `isContraction_of_isStronglyPowerConvergentTo`,
  `comp_eq_of_isStronglyPowerConvergentTo`, `pow_comp_eq_of_isStronglyPowerConvergentTo`,
  `range_eq_fixedSubspace_of_isStronglyPowerConvergentTo`, `tendsto_uniformPowerSpeed_zero`,
  `tendsto_cesaroMean_of_isStronglyPowerConvergentTo`, `abs_uniformPowerSpeed_sub_le`.
- Projection binomial & workhorse: `exists_norm_genBinomProd_proj_sub_le`,
  `tendsto_genBinomProd_proj_norm`, `zenoWorkhorse_bound_of_le`, `zenoWorkhorse_bound`,
  `tendstoUniformlyOn_simplexOpSum`.
- Strong generalised binomial formula: `norm_genBinomProd_sub_effectiveBinomOp_le_ennreal_of_le`,
  `norm_genBinomProd_sub_effectiveBinomOp_le_ennreal`, `tendstoUniformlyOn_genBinomProd`,
  `norm_genBinomProd_sub_effectiveBinomOp_le_of_le`, `norm_genBinomProd_sub_effectiveBinomOp_le`.

## Source correspondence
- `Preliminaries.tex` (, `\eqref{eq:AverageOp}`,
  `\eqref{eq:CesarToFixed}`, `\eqref{eq:PrelStrongPower}`): Section 1 fixed-point & Cesàro API.
- `General_Bino_Formel_and_Application.tex` (`\eqref{eq:Mrstrongpowerconvergenct}`,
  `\eqref{eq:Mpowerspeed}`, `\eqref{eq:BinoWithProj}`): uniform speeds & Section 2 projection API.
- `General_Bino_Formel_and_Application.tex` (, `\eqref{eq:limitpimit}`,
  `\eqref{eq:limitpimitBino}`, , `\eqref{eq:GenOpLimi}`,
  `\eqref{eq:SpeedBino}`): Sections 3–4 simplex workhorse & strong binomial formula.

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter Set
open scoped NNReal ENNReal Topology
namespace Papers.arxiv_2409_06469

/-! ### Section 1: Fixed-point projections and convergence speeds of contractions -/
section FixedPointsAndSpeeds
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
omit [NormedSpace ℂ X] in
private theorem norm_add_three_le (u v w : X) : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
  le_trans (norm_add_le _ _) (add_le_add (norm_add_le u v) le_rfl)
private theorem norm_comp_three_le (A B C : X →L[ℂ] X) :
    ‖A.comp (B.comp C)‖ ≤ ‖A‖ * (‖B‖ * ‖C‖) :=
  le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
private theorem norm_pow_le_pow_of_le {Q : X →L[ℂ] X} {C : ℝ} (hC0 : 0 ≤ C) (hQ : ‖Q‖ ≤ C) :
    ∀ k : ℕ, ‖Q ^ k‖ ≤ C ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | k + 1 => by
    rw [pow_succ', pow_succ']; exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
      (mul_le_mul hQ (norm_pow_le_pow_of_le hC0 hQ k) (norm_nonneg _) hC0)
private theorem norm_pow_le_one_of_isContraction {M : X →L[ℂ] X} (hM : IsContraction M) (n : ℕ) :
    ‖M ^ n‖ ≤ 1 := by
  simpa only [one_pow] using norm_pow_le_pow_of_le zero_le_one (isContraction_iff.mp hM) n
/-- The strong power limit `P` of a contraction `M` is itself a contraction (`‖P‖ ≤ 1`). -/
theorem isContraction_of_isStronglyPowerConvergentTo {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) : IsContraction P := by
  rw [isStronglyPowerConvergentTo_iff] at hP; rw [isContraction_iff]
  refine ContinuousLinearMap.opNorm_le_bound P zero_le_one fun x ↦ ?_
  rw [one_mul]; exact le_of_tendsto' (hP x).norm fun n ↦ le_trans ((M ^ n).le_opNorm x)
    (by simpa [one_mul] using
      mul_le_mul_of_nonneg_right (norm_pow_le_one_of_isContraction hM n) (norm_nonneg x))
/-- If `M` is strongly power-convergent to `P`, then `M ∘ P = P`, `P ∘ M = P`, and `P ∘ P = P`. -/
theorem comp_eq_of_isStronglyPowerConvergentTo {M P : X →L[ℂ] X}
    (hP : IsStronglyPowerConvergentTo M P) : M.comp P = P ∧ P.comp M = P ∧ P.comp P = P := by
  rw [isStronglyPowerConvergentTo_iff] at hP
  have hMP : M.comp P = P := by
    ext x; exact tendsto_nhds_unique (M.continuous.continuousAt.tendsto.comp (hP x)) (by
      simpa only [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        Function.comp_def] using (hP x).comp (tendsto_add_atTop_nat 1))
  have hPM : P.comp M = P := by
    ext x; exact tendsto_nhds_unique (hP (M x)) (by
      simpa only [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        Function.comp_def] using (hP x).comp (tendsto_add_atTop_nat 1))
  have hpowP : ∀ n : ℕ, (M ^ n).comp P = P := fun n ↦ by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, ih, hMP]
  refine ⟨hMP, hPM, ?_⟩; ext x
  exact tendsto_nhds_unique (hP (P x)) (by
    simpa only [show ∀ n, (M ^ n) (P x) = P x from fun n ↦ DFunLike.congr_fun (hpowP n) x] using
      (tendsto_const_nhds (x := P x) (f := atTop)))
/-- Powers of `M` absorb its strong power limit `P`: `(M ^ n) ∘ P = P` and `P ∘ (M ^ n) = P`. -/
theorem pow_comp_eq_of_isStronglyPowerConvergentTo {M P : X →L[ℂ] X}
    (hP : IsStronglyPowerConvergentTo M P) (n : ℕ) : (M ^ n).comp P = P ∧ P.comp (M ^ n) = P := by
  obtain ⟨hMP, hPM, _⟩ := comp_eq_of_isStronglyPowerConvergentTo hP
  induction n with
  | zero => exact ⟨by ext x; simp, by ext x; simp⟩
  | succ n ih => exact ⟨by rw [pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc, ih.1, hMP],
      by rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ih.2, hPM]⟩
/-- The range of the strong power limit `P` of `M` equals the fixed-point subspace of `M`. -/
theorem range_eq_fixedSubspace_of_isStronglyPowerConvergentTo {M P : X →L[ℂ] X}
    (hP : IsStronglyPowerConvergentTo M P) :
    LinearMap.range (P : X →ₗ[ℂ] X) = fixedSubspace M := by
  obtain ⟨hMP, _, _⟩ := comp_eq_of_isStronglyPowerConvergentTo hP
  rw [isStronglyPowerConvergentTo_iff] at hP; ext y; rw [LinearMap.mem_range, mem_fixedSubspace_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ DFunLike.congr_fun hMP x, fun hy ↦ ⟨y, ?_⟩⟩
  have hconst : (fun n : ℕ ↦ (M ^ n) y) = fun _ ↦ y := by
    ext n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, hy]
  exact tendsto_nhds_unique (hconst ▸ hP y) tendsto_const_nhds
private theorem norm_pow_sub_proj_le_two_mul_norm {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : ‖P‖ ≤ 1) (k : ℕ) (x : X) : ‖(M ^ k - P) x‖ ≤ 2 * ‖x‖ := by
  calc ‖(M ^ k - P) x‖ ≤ ‖M ^ k‖ * ‖x‖ + ‖P‖ * ‖x‖ :=
        le_trans (norm_sub_le _ _) (add_le_add ((M ^ k).le_opNorm x) (P.le_opNorm x))
    _ ≤ 1 * ‖x‖ + 1 * ‖x‖ := by gcongr; exact norm_pow_le_one_of_isContraction hM k
    _ = 2 * ‖x‖ := by ring
/-- Strongly power-convergent contractions have Cesàro means converging strongly to `P`. -/
theorem tendsto_cesaroMean_of_isStronglyPowerConvergentTo {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (x : X) :
    Tendsto (fun n : ℕ ↦ cesaroMean M n x) atTop (𝓝 (P x)) := by
  have hP_contr := isContraction_iff.mp (isContraction_of_isStronglyPowerConvergentTo hM hP)
  rw [isStronglyPowerConvergentTo_iff] at hP; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hP x) (ε / 2) (half_pos hε)
  let B : ℝ := (N₀ : ℝ) * (2 * ‖x‖); obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B / (ε / 2))
  refine ⟨max 1 (max N₀ N₁), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hN₁n : N₁ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1; rw [dist_eq_norm, cesaroMean_apply]
  have hrewrite : (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (M ^ k) x - P x =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, ((M ^ k) x - P x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (ne_of_gt hn_pos), one_smul]
  rw [hrewrite, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k ↦ k < N₀)
    (fun k ↦ (M ^ k) x - P x)).symm
  have hhead_le : ‖∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k < N₀), ((M ^ k) x - P x)‖ ≤ B := by
    have hcard_le : (((Finset.Icc 1 n).filter (fun k ↦ k < N₀)).card : ℝ) ≤ (N₀ : ℝ) := by
      exact_mod_cast (Finset.card_le_card (t := Finset.range N₀) fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hk).2).trans (by simp)
    refine le_trans (norm_sum_le_of_le _ fun k _ ↦
      norm_pow_sub_proj_le_two_mul_norm hM hP_contr k x) ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have htail_le : ‖∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬ k < N₀), ((M ^ k) x - P x)‖ ≤
      (n : ℝ) * (ε / 2) := by
    have hcard_le : (((Finset.Icc 1 n).filter (fun k ↦ ¬ k < N₀)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    refine le_trans (norm_sum_le_of_le _ (n := fun _ ↦ ε / 2) fun k hk ↦ ?_) ?_
    · simp only [Finset.mem_filter, not_lt] at hk; rw [← dist_eq_norm]; exact le_of_lt (hN₀ k hk.2)
    · simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
  have hB_lt : (n : ℝ)⁻¹ * B < ε / 2 := by
    have h1 : B / (ε / 2) < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hN₁n)
    rw [div_lt_iff₀ (half_pos hε)] at h1; rw [inv_mul_eq_div, div_lt_iff₀ hn_pos]; linarith
  calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc 1 n, ((M ^ k) x - P x)‖
      ≤ (n : ℝ)⁻¹ * (B + (n : ℝ) * (ε / 2)) := by
        rw [hsplit]; exact mul_le_mul_of_nonneg_left
          (le_trans (norm_add_le _ _) (add_le_add hhead_le htail_le)) (by positivity)
    _ = (n : ℝ)⁻¹ * B + ε / 2 := by rw [mul_add, inv_mul_cancel_left₀ (ne_of_gt hn_pos)]
    _ < ε := by linarith
/-- Pointwise strong power convergence holds on `R'` under uniform strong power convergence. -/
theorem isStronglyPowerConvergentTo_of_isUniformlyStronglyPowerConvergentOn
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) {r : ℝ} (hr : r ∈ R') :
    IsStronglyPowerConvergentTo (M r) P :=
  isStronglyPowerConvergentTo_iff.mpr fun x ↦
    (isUniformlyStronglyPowerConvergentOn_iff.mp hP x).tendsto_at hr
/-- Under uniform strong power convergence on `R'`, all `M r` share the same fixed subspace. -/
theorem fixedSubspace_eq_of_isUniformlyStronglyPowerConvergentOn {M : ℝ → X →L[ℂ] X} {R' : Set ℝ}
    {P : X →L[ℂ] X} (hP : IsUniformlyStronglyPowerConvergentOn M R' P) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ R')
    (hr₂ : r₂ ∈ R') : fixedSubspace (M r₁) = fixedSubspace (M r₂) := by
  rw [← range_eq_fixedSubspace_of_isStronglyPowerConvergentTo
    (isStronglyPowerConvergentTo_of_isUniformlyStronglyPowerConvergentOn hP hr₁),
    ← range_eq_fixedSubspace_of_isStronglyPowerConvergentTo
    (isStronglyPowerConvergentTo_of_isUniformlyStronglyPowerConvergentOn hP hr₂)]
private theorem isContraction_of_unif_nonempty {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (hR' : R'.Nonempty) : ‖P‖ ≤ 1 := by
  obtain ⟨r₀, hr₀⟩ := hR'
  exact isContraction_iff.mp (isContraction_of_isStronglyPowerConvergentTo (hM r₀ hr₀)
    (isStronglyPowerConvergentTo_of_isUniformlyStronglyPowerConvergentOn hP hr₀))
private theorem uniformPowerSpeed_empty (M : ℝ → X →L[ℂ] X) (P : X →L[ℂ] X) (n : ℕ) (x : X) :
    uniformPowerSpeed M ∅ P n x = 0 := by
  rw [uniformPowerSpeed_def, show (Set.range fun p : {m : ℕ // n ≤ m} × (∅ : Set ℝ) ↦
    ‖(M p.2.1 ^ p.1.1 - P) x‖) = ∅ by ext; simp, Real.sSup_empty]
private theorem uniformPowerSpeed_le_of_nonempty {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hR' : R'.Nonempty) (n : ℕ) (x : X) {c : ℝ}
    (hc : ∀ m, n ≤ m → ∀ r ∈ R', ‖(M r ^ m - P) x‖ ≤ c) : uniformPowerSpeed M R' P n x ≤ c := by
  obtain ⟨r₀, hr₀⟩ := hR'; have : Nonempty ({m : ℕ // n ≤ m} × R') := ⟨(⟨n, le_rfl⟩, ⟨r₀, hr₀⟩)⟩
  rw [uniformPowerSpeed_def]
  exact csSup_le (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ hp ▸ hc p.1.1 p.1.2 p.2.1 p.2.2
private theorem bddAbove_uniformPowerSpeed_range {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (n : ℕ) (x : X) :
    BddAbove (Set.range fun p : {m : ℕ // n ≤ m} × R' ↦ ‖(M p.2.1 ^ p.1.1 - P) x‖) := by
  by_cases hR' : R'.Nonempty
  · exact ⟨2 * ‖x‖, fun _ ⟨p, hp⟩ ↦ hp ▸ norm_pow_sub_proj_le_two_mul_norm (hM p.2.1 p.2.2)
      (isContraction_of_unif_nonempty hM hP hR') p.1.1 x⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hR'; subst hR'
    rw [show (Set.range fun p : {m : ℕ // n ≤ m} × (∅ : Set ℝ) ↦ ‖(M p.2.1 ^ p.1.1 - P) x‖) = ∅
      by ext; simp]; exact bddAbove_empty
/-- For `r ∈ R'` and `n ≤ n'`, `‖(M r ^ n' - P) x‖ ≤ uniformPowerSpeed M R' P n x`. -/
theorem norm_pow_sub_le_uniformPowerSpeed {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    {r : ℝ} (hr : r ∈ R') {n n' : ℕ} (hnn' : n ≤ n') (x : X) :
    ‖(M r ^ n' - P) x‖ ≤ uniformPowerSpeed M R' P n x := by
  rw [uniformPowerSpeed_def]
  exact le_csSup (bddAbove_uniformPowerSpeed_range hM hP n x) ⟨(⟨n', hnn'⟩, ⟨r, hr⟩), rfl⟩
/-- The uniform power convergence speed `uniformPowerSpeed M R' P n x` is always nonnegative. -/
theorem uniformPowerSpeed_nonneg {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (n : ℕ) (x : X) : 0 ≤ uniformPowerSpeed M R' P n x := by
  by_cases hR' : R'.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hR'
    exact le_trans (norm_nonneg _) (norm_pow_sub_le_uniformPowerSpeed hM hP hr₀ le_rfl x)
  · rw [Set.not_nonempty_iff_eq_empty] at hR'; subst hR'; rw [uniformPowerSpeed_empty]
/-- Uniform upper bound `uniformPowerSpeed M R' P n x ≤ 2 * ‖x‖`. -/
theorem uniformPowerSpeed_le_two_mul_norm {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (n : ℕ) (x : X) : uniformPowerSpeed M R' P n x ≤ 2 * ‖x‖ := by
  by_cases hR' : R'.Nonempty
  · exact uniformPowerSpeed_le_of_nonempty hR' n x fun m _ r hr ↦
      norm_pow_sub_proj_le_two_mul_norm (hM r hr) (isContraction_of_unif_nonempty hM hP hR') m x
  · rw [Set.not_nonempty_iff_eq_empty] at hR'; subst hR'; rw [uniformPowerSpeed_empty]; positivity
/-- The uniform power convergence speed `n ↦ uniformPowerSpeed M R' P n x` is antitone. -/
theorem uniformPowerSpeed_antitone {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (x : X) : Antitone (fun n : ℕ ↦ uniformPowerSpeed M R' P n x) := fun _ _ hn ↦ by
  by_cases hR' : R'.Nonempty
  · exact uniformPowerSpeed_le_of_nonempty hR' _ x fun _ hm _ hr ↦
      norm_pow_sub_le_uniformPowerSpeed hM hP hr (le_trans hn hm) x
  · rw [Set.not_nonempty_iff_eq_empty] at hR'; subst hR'; simp [uniformPowerSpeed_empty]
/-- As `n → ∞`, `uniformPowerSpeed M R' P n x → 0` for every `x : X`. -/
theorem tendsto_uniformPowerSpeed_zero {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (x : X) : Tendsto (fun n : ℕ ↦ uniformPowerSpeed M R' P n x) atTop (𝓝 0) := by
  by_cases hR' : R'.Nonempty
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (isUniformlyStronglyPowerConvergentOn_iff.mp hP x) (ε / 2) (half_pos hε))
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (uniformPowerSpeed_nonneg hM hP n x)]
    have hle : uniformPowerSpeed M R' P n x ≤ ε / 2 :=
      uniformPowerSpeed_le_of_nonempty hR' n x fun m hm r hr ↦ by
        have h1 := hN₀ m (le_trans hn hm) r hr
        rw [dist_comm, dist_eq_norm] at h1; exact le_of_lt h1
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hR'; subst hR'
    simpa only [uniformPowerSpeed_empty] using tendsto_const_nhds
/-- The map `x ↦ uniformPowerSpeed M R' P n x` is `2`-Lipschitz on `X`. -/
theorem abs_uniformPowerSpeed_sub_le {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (n : ℕ) (x y : X) :
    |uniformPowerSpeed M R' P n x - uniformPowerSpeed M R' P n y| ≤ 2 * ‖x - y‖ := by
  by_cases hR' : R'.Nonempty
  · have hP_contr := isContraction_of_unif_nonempty hM hP hR'
    have honeside : ∀ u v : X,
        uniformPowerSpeed M R' P n u - uniformPowerSpeed M R' P n v ≤ 2 * ‖u - v‖ := fun u v ↦ by
      rw [sub_le_iff_le_add']
      refine uniformPowerSpeed_le_of_nonempty hR' n u fun m hm r hr ↦ ?_
      have hdecomp : (M r ^ m - P) u = (M r ^ m - P) v + (M r ^ m - P) (u - v) := by
        rw [← map_add, add_sub_cancel]
      linarith [le_trans (hdecomp ▸ norm_add_le _ _)
        (add_le_add le_rfl (norm_pow_sub_proj_le_two_mul_norm (hM r hr) hP_contr m _)),
        norm_pow_sub_le_uniformPowerSpeed hM hP hr hm v]
    rw [abs_sub_le_iff]; exact ⟨honeside x y, by simpa [norm_sub_rev] using honeside y x⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hR'; subst hR'; simp [uniformPowerSpeed_empty]
/-- Continuity of `x ↦ uniformPowerSpeed M R' P n x`. -/
theorem continuous_uniformPowerSpeed {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X}
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (n : ℕ) : Continuous (uniformPowerSpeed M R' P n) := by
  rw [Metric.continuous_iff]; intro x ε hε; refine ⟨ε / 3, by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hy; linarith [abs_uniformPowerSpeed_sub_le hM hP n y x]
/-- The single-operator speed `powerSpeed M P n x` coincides with `uniformPowerSpeed` on `{0}`. -/
theorem powerSpeed_eq_uniformPowerSpeed_singleton (M P : X →L[ℂ] X) (n : ℕ) (x : X) :
    powerSpeed M P n x = uniformPowerSpeed (fun _ : ℝ ↦ M) {0} P n x := by
  rw [powerSpeed_def, uniformPowerSpeed_def]; congr 1; ext y
  simp only [Set.mem_range, Prod.exists, Subtype.exists, Set.mem_singleton_iff]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, 0, rfl, h⟩, fun ⟨a, ha, _, rfl, h⟩ ↦ ⟨a, ha, h⟩⟩
private theorem isUniformlyStronglyPowerConvergentOn_singleton {M P : X →L[ℂ] X}
    (hP : IsStronglyPowerConvergentTo M P) :
    IsUniformlyStronglyPowerConvergentOn (fun _ : ℝ ↦ M) {0} P :=
  isUniformlyStronglyPowerConvergentOn_iff.mpr fun z ↦ by
    simpa [tendstoUniformlyOn_singleton_iff_tendsto] using isStronglyPowerConvergentTo_iff.mp hP z
/-- For `n ≤ n'`, `‖(M ^ n' - P) x‖ ≤ powerSpeed M P n x`. -/
theorem norm_pow_sub_le_powerSpeed {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) {n n' : ℕ} (hnn' : n ≤ n') (x : X) :
    ‖(M ^ n' - P) x‖ ≤ powerSpeed M P n x :=
  (powerSpeed_eq_uniformPowerSpeed_singleton M P n x).symm ▸ norm_pow_sub_le_uniformPowerSpeed
    (fun _ _ ↦ hM) (isUniformlyStronglyPowerConvergentOn_singleton hP) (Set.mem_singleton 0) hnn' x
/-- The single-operator power speed `powerSpeed M P n x` is nonnegative. -/
theorem powerSpeed_nonneg {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (n : ℕ) (x : X) : 0 ≤ powerSpeed M P n x :=
  le_trans (norm_nonneg _) (norm_pow_sub_le_powerSpeed hM hP le_rfl x)
/-- The single-operator power speed `n ↦ powerSpeed M P n x` is monotonically decreasing. -/
theorem powerSpeed_antitone {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (x : X) : Antitone (fun n : ℕ ↦ powerSpeed M P n x) :=
  fun _ _ hn ↦ by
    simp only [powerSpeed_eq_uniformPowerSpeed_singleton]
    exact uniformPowerSpeed_antitone (fun _ _ ↦ hM)
      (isUniformlyStronglyPowerConvergentOn_singleton hP) x hn
/-- As `n → ∞`, `powerSpeed M P n x → 0` for every `x : X`. -/
theorem tendsto_powerSpeed_zero {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (x : X) :
    Tendsto (fun n : ℕ ↦ powerSpeed M P n x) atTop (𝓝 0) := by
  simpa [powerSpeed_eq_uniformPowerSpeed_singleton] using tendsto_uniformPowerSpeed_zero
    (fun _ _ ↦ hM) (isUniformlyStronglyPowerConvergentOn_singleton hP) x
end FixedPointsAndSpeeds

/-! ### Section 2: Introductory projection binomial limit -/

section ProjectionBinomial
private theorem card_sdiff_discreteSimplex_div_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : Fin (k + 1) → ℕ) :
    ((discreteSimplex k n \ discreteSimplexInterior n k N).card : ℝ) / (n : ℝ) ^ k ≤
      (1 / (((k - 1).factorial : ℝ) * (n : ℝ))) * ∑ l, (N l : ℝ) := by
  have hsub := discreteSimplexInterior_subset n k N
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub),
    ← abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hsub))]
  exact abs_card_discreteSimplex_sub_interior_div_le hk hkn N
private theorem sum_range_linear_mul_pow_div_factorial_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (n : ℕ) :
    ∑ m ∈ Finset.range n, (((m : ℝ) + c) * x ^ m / (m.factorial : ℝ)) ≤ (c + x) * Real.exp x := by
  have hterm : ∀ m ∈ Finset.range n, ((m : ℝ) + c) * x ^ m / (m.factorial : ℝ) ≤
      c * (x ^ m / (m.factorial : ℝ)) +
        (if m = 0 then 0 else x * (x ^ (m - 1) / ((m - 1).factorial : ℝ))) := fun m _ ↦ by
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hfac : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      rw [hfac, pow_succ']; apply le_of_eq
      push_cast; field_simp [ne_of_gt hm_pos, ne_of_gt hfac_pos]; ring
  calc ∑ m ∈ Finset.range n, (((m : ℝ) + c) * x ^ m / (m.factorial : ℝ))
      ≤ c * ∑ m ∈ Finset.range n, (x ^ m / (m.factorial : ℝ)) + ∑ m ∈ Finset.range n,
          (if m = 0 then 0 else x * (x ^ (m - 1) / ((m - 1).factorial : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm
    _ ≤ c * Real.exp x + x * Real.exp x := by
        refine add_le_add (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx n) hc) ?_
        cases n with
        | zero => rw [Finset.range_zero, Finset.sum_empty]; positivity
        | succ n =>
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
            add_zero, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx n) hx
    _ = (c + x) * Real.exp x := by ring
private theorem sum_succ_add_two_mul_pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k + 1 : ℝ) * x ^ (k - 1) / ((k - 1).factorial : ℝ)) ≤
      (2 + x) * Real.exp x := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ ↦ ?_))
    (sum_range_linear_mul_pow_div_factorial_le zero_le_two hx n)
  simp only [Nat.add_sub_cancel_left]; push_cast; ring
private theorem sum_Icc_mul_pow_div_factorial_pred_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) * x ^ k / ((k - 1).factorial : ℝ)) ≤
      x * (1 + x) * Real.exp x := by
  have hshift : ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) * x ^ k / ((k - 1).factorial : ℝ)) =
      x * ∑ m ∈ Finset.range n, (((m : ℝ) + 1) * x ^ m / (m.factorial : ℝ)) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Nat.add_sub_cancel_left]; rw [Nat.add_comm 1 m, pow_succ']; push_cast; ring
  rw [hshift, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_range_linear_mul_pow_div_factorial_le zero_le_one hx n) hx
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
private theorem proj_pow_eq_self {P : X →L[ℂ] X} (hP : P.comp P = P) {m : ℕ} (hm : 1 ≤ m) :
    P ^ m = P := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m => rw [pow_succ', ih (Nat.succ_pos m), ContinuousLinearMap.mul_def, hP]
private theorem proj_pow_mul_proj {P : X →L[ℂ] X} (hP : P.comp P = P) (m : ℕ) :
    (P ^ m) * P = P := by
  cases m with
  | zero => simp
  | succ m => rw [proj_pow_eq_self hP (Nat.succ_pos m), ContinuousLinearMap.mul_def, hP]
private theorem sum_comp_clm {ι : Type*} (s : Finset ι) (f : ι → X →L[ℂ] X) (P : X →L[ℂ] X) :
    (∑ k ∈ s, f k).comp P = ∑ k ∈ s, (f k).comp P := by
  ext x; simp [ContinuousLinearMap.comp_apply, sum_apply]
private theorem proj_mul_sandwiched_succ {P L : X →L[ℂ] X} (hP : P.comp P = P) (k : ℕ) :
    P * (P.comp (L.comp P)) ^ (k + 1) = (P.comp (L.comp P)) ^ (k + 1) := by
  have hPm : P * P = P := by rwa [ContinuousLinearMap.mul_def]
  rw [pow_succ', ← ContinuousLinearMap.mul_def P (L.comp P), ← mul_assoc, ← mul_assoc, hPm,
    ContinuousLinearMap.mul_def P (L.comp P)]
private theorem wordProd_proj_sandwiched_mul_proj {P L : X →L[ℂ] X} (hP : P.comp P = P) :
    ∀ (k : ℕ) (e : Fin (k + 1) → ℕ),
      (wordProd P (P.comp (L.comp P)) k e) * P = (P.comp (L.comp P)) ^ k * P
  | 0, _ => by rw [wordProd_zero, pow_zero, one_mul, proj_pow_mul_proj hP]
  | k + 1, e => by
    calc wordProd P (P.comp (L.comp P)) (k + 1) e * P
        = P ^ e (Fin.last (k + 1)) * ((P.comp (L.comp P)) ^ (k + 1) * P) := by
          rw [wordProd_succ, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
            mul_assoc, mul_assoc, wordProd_proj_sandwiched_mul_proj hP,
            ← mul_assoc (P.comp (L.comp P)), ← pow_succ']
      _ = (P ^ e (Fin.last (k + 1)) * P) * ((P.comp (L.comp P)) ^ (k + 1) * P) := by
          nth_rw 1 [← proj_mul_sandwiched_succ hP k]; simp only [mul_assoc]
      _ = (P.comp (L.comp P)) ^ (k + 1) * P := by
          rw [proj_pow_mul_proj hP, ← mul_assoc, proj_mul_sandwiched_succ hP k]
private theorem wordProd_proj_of_all_pos {P L : X →L[ℂ] X} (hP : P.comp P = P) :
    ∀ (k : ℕ) (e : Fin (k + 1) → ℕ), (∀ l, 1 ≤ e l) →
      wordProd P L k e = (P.comp (L.comp P)) ^ k * P
  | 0, e, he => by rw [wordProd_zero, pow_zero, one_mul, proj_pow_eq_self hP (he 0)]
  | k + 1, e, he => by
    have hPm : P * P = P := by rwa [ContinuousLinearMap.mul_def]
    have hPLP : P * (L * P) = P.comp (L.comp P) := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    rw [wordProd_succ, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      wordProd_proj_of_all_pos hP k (Fin.init e) (fun j ↦ he j.castSucc),
      proj_pow_eq_self hP (he (Fin.last (k + 1)))]
    cases k with
    | zero =>
      rw [pow_zero, one_mul, pow_one, ← hPLP]
      calc P * (L * P) = P * (L * (P * P)) := by rw [hPm]
        _ = (P * (L * P)) * P := by simp only [mul_assoc]
    | succ k =>
      calc P * (L * ((P.comp (L.comp P)) ^ (k + 1) * P))
          = P * (L * (P * (P.comp (L.comp P)) ^ (k + 1) * P)) := by
            rw [proj_mul_sandwiched_succ hP k]
        _ = (P * (L * P)) * ((P.comp (L.comp P)) ^ (k + 1) * P) := by simp only [mul_assoc]
        _ = (P.comp (L.comp P)) ^ (k + 2) * P := by rw [hPLP, ← mul_assoc, ← pow_succ']
private theorem norm_proj_pow_le {P : X →L[ℂ] X} (hP : P.comp P = P) (m : ℕ) :
    ‖P ^ m‖ ≤ max 1 ‖P‖ := by
  cases m with
  | zero => rw [pow_zero]; exact le_trans ContinuousLinearMap.norm_id_le (le_max_left _ _)
  | succ m => rw [proj_pow_eq_self hP (Nat.succ_pos m)]; exact le_max_right _ _
private theorem norm_wordProd_proj_le {P L : X →L[ℂ] X} (hP : P.comp P = P) (C : ℝ)
    (hC : max 1 (max ‖P‖ ‖L‖) ≤ C) :
    ∀ (k : ℕ) (e : Fin (k + 1) → ℕ), ‖wordProd P L k e‖ ≤ C ^ (2 * k + 1)
  | 0, e => by
    rw [wordProd_zero, pow_one]
    exact le_trans (norm_proj_pow_le hP (e 0)) (le_trans (max_le_max_left 1 (le_max_left _ _)) hC)
  | k + 1, e => by
    have hC0 : 0 ≤ C := le_trans zero_le_one (le_trans (le_max_left _ _) hC)
    have hP_le : ‖P ^ e (Fin.last (k + 1))‖ ≤ C :=
      le_trans (norm_proj_pow_le hP _) (le_trans (max_le_max_left 1 (le_max_left _ _)) hC)
    have hL_le : ‖L‖ ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC)
    rw [wordProd_succ]
    calc ‖(P ^ e (Fin.last (k + 1))).comp (L.comp (wordProd P L k (Fin.init e)))‖
        ≤ C * (C * C ^ (2 * k + 1)) := le_trans (norm_comp_three_le _ _ _)
          (by gcongr; exact norm_wordProd_proj_le hP C hC k (Fin.init e))
      _ = C ^ (2 * (k + 1) + 1) := by ring

/-- Quantitative `O(1/n)` operator-norm bound comparing `(P + n⁻¹ • L)^n` with
`(P + n⁻¹ • P L P)^n ∘ P` for a bounded projection `P`. -/
theorem exists_norm_genBinomProd_proj_sub_le {P L : X →L[ℂ] X} (hP : P.comp P = P) :
    ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n →
      ‖genBinomProd P L n - (genBinomProd P (P.comp (L.comp P)) n).comp P‖ ≤ C / (n : ℝ) := by
  set Q : X →L[ℂ] X := P.comp (L.comp P); let B : ℝ := max 1 (max ‖P‖ ‖L‖)
  have hB1 : 1 ≤ B := le_max_left _ _; have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  have hP_B : ‖P‖ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_B : ‖L‖ ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hPLP_le : ‖Q‖ ≤ B ^ 3 := le_trans (norm_comp_three_le P L P)
    (by calc ‖P‖ * (‖L‖ * ‖P‖) ≤ B * (B * B) := by gcongr
      _ = B ^ 3 := by ring)
  let D : ℝ := B ^ 3; have hB_le_D : B ≤ D := by dsimp [D]; nlinarith [sq_nonneg B]
  have hD1 : 1 ≤ D := le_trans hB1 hB_le_D
  have hD_proj : max 1 (max ‖P‖ ‖Q‖) ≤ D := max_le hD1 (max_le (le_trans hP_B hB_le_D) hPLP_le)
  refine ⟨2 * D ^ 4 * (2 + D ^ 2) * Real.exp (D ^ 2), by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [genBinomProd_eq_pow_add_sum_simplexOpSum, genBinomProd_eq_pow_add_sum_simplexOpSum,
    ContinuousLinearMap.add_comp, ← ContinuousLinearMap.mul_def (P ^ n) P,
    proj_pow_mul_proj hP n, proj_pow_eq_self hP hn, add_sub_add_left_eq_sub, sum_comp_clm,
    ← Finset.sum_sub_distrib]
  have hterm_bound : ∀ k ∈ Finset.Icc 1 n,
      ‖simplexOpSum P L n k - (simplexOpSum P Q n k).comp P‖ ≤
        (2 * D ^ 4 * ((k + 1 : ℝ) * (D ^ 2) ^ (k - 1) / ((k - 1).factorial : ℝ))) / (n : ℝ) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    rw [simplexOpSum_def, simplexOpSum_def, ContinuousLinearMap.smul_comp, ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hn_pos k))]
    set N₁ : Fin (k + 1) → ℕ := fun _ ↦ 1; set dS := discreteSimplex k n with hdS
    set dI := discreteSimplexInterior n k N₁ with hdI
    have hsub : dI ⊆ dS := discreteSimplexInterior_subset n k N₁
    have hint_eq : ∑ i ∈ dI, binomTerm P L n k i = ∑ i ∈ dI, (binomTerm P Q n k i).comp P :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [binomTerm_def, binomTerm_def, ← ContinuousLinearMap.mul_def,
          wordProd_proj_sandwiched_mul_proj hP, wordProd_proj_of_all_pos hP _ _
          fun l ↦ le_fullExponents_of_mem_discreteSimplexInterior hi l]
    rw [sum_comp_clm, ← Finset.sum_sdiff hsub (f := binomTerm P L n k),
      ← Finset.sum_sdiff hsub (f := fun i ↦ (binomTerm P Q n k i).comp P),
      hint_eq, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    have hcard_sdiff : ((dS \ dI).card : ℝ) / (n : ℝ) ^ k ≤
        ((k + 1 : ℝ) / ((k - 1).factorial : ℝ)) / (n : ℝ) := by
      have hbound := card_sdiff_discreteSimplex_div_le hk.1 hk.2 N₁
      rw [← hdS, ← hdI, show ∑ l : Fin (k + 1), (N₁ l : ℝ) = (k + 1 : ℝ) by simp [N₁]] at hbound
      refine le_trans hbound ?_; ring_nf; rfl
    have heach_le : ∀ i ∈ dS \ dI, ‖binomTerm P L n k i - (binomTerm P Q n k i).comp P‖ ≤
        2 * D ^ 4 * (D ^ 2) ^ (k - 1) := fun i _ ↦ by
      have hk_exp : 2 * k + 2 = 4 + 2 * (k - 1) := by omega
      have h1 : ‖binomTerm P L n k i‖ ≤ D ^ 4 * (D ^ 2) ^ (k - 1) := by
        rw [binomTerm_def]
        calc ‖wordProd P L k (fullExponents n k i)‖
            ≤ B ^ (2 * k + 1) := norm_wordProd_proj_le hP B le_rfl k _
          _ ≤ D ^ (2 * k + 1) := pow_le_pow_left₀ hB0 hB_le_D _
          _ ≤ D ^ (2 * k + 2) := pow_le_pow_right₀ hD1 (by omega)
          _ = D ^ 4 * (D ^ 2) ^ (k - 1) := by rw [hk_exp, pow_add, pow_mul]
      have h2 : ‖(binomTerm P Q n k i).comp P‖ ≤ D ^ 4 * (D ^ 2) ^ (k - 1) := by
        rw [binomTerm_def]; have hP_D : ‖P‖ ≤ D := le_trans hP_B hB_le_D
        calc ‖(wordProd P Q k (fullExponents n k i)).comp P‖
            ≤ D ^ (2 * k + 1) * D := le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
              (by gcongr; exact norm_wordProd_proj_le hP D hD_proj k _)
          _ = D ^ 4 * (D ^ 2) ^ (k - 1) := by rw [← pow_succ, hk_exp, pow_add, pow_mul]
      linarith [norm_sub_le (binomTerm P L n k i) ((binomTerm P Q n k i).comp P)]
    have hsum_sdiff : ‖∑ i ∈ dS \ dI, (binomTerm P L n k i - (binomTerm P Q n k i).comp P)‖ ≤
        ((dS \ dI).card : ℝ) * (2 * D ^ 4 * (D ^ 2) ^ (k - 1)) := by
      refine le_trans (norm_sum_le_of_le _ heach_le) ?_; simp [Finset.sum_const, nsmul_eq_mul]
    calc ((n : ℝ) ^ k)⁻¹ * ‖∑ i ∈ dS \ dI, (binomTerm P L n k i - (binomTerm P Q n k i).comp P)‖
        ≤ (((dS \ dI).card : ℝ) / (n : ℝ) ^ k) * (2 * D ^ 4 * (D ^ 2) ^ (k - 1)) := by
          rw [div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_sdiff (by positivity)
      _ ≤ (((k + 1 : ℝ) / ((k - 1).factorial : ℝ)) / (n : ℝ)) *
            (2 * D ^ 4 * (D ^ 2) ^ (k - 1)) := by gcongr
      _ = (2 * D ^ 4 * ((k + 1 : ℝ) * (D ^ 2) ^ (k - 1) / ((k - 1).factorial : ℝ))) / (n : ℝ) := by
          ring
  calc ‖∑ k ∈ Finset.Icc 1 n, (simplexOpSum P L n k - (simplexOpSum P Q n k).comp P)‖
      ≤ (2 * D ^ 4 * ∑ k ∈ Finset.Icc 1 n,
          ((k + 1 : ℝ) * (D ^ 2) ^ (k - 1) / ((k - 1).factorial : ℝ))) / (n : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]; exact norm_sum_le_of_le _ hterm_bound
    _ ≤ (2 * D ^ 4 * ((2 + D ^ 2) * Real.exp (D ^ 2))) / (n : ℝ) := by
        gcongr; exact sum_succ_add_two_mul_pow_div_factorial_le (sq_nonneg D) n
    _ = (2 * D ^ 4 * (2 + D ^ 2) * Real.exp (D ^ 2)) / (n : ℝ) := by ring

/-- Operator-norm convergence `lim_{n → ∞} (P + n⁻¹ • L)^n = exp(P L P) ∘ P` for any bounded
projection `P` (`P ∘ P = P`). -/
theorem tendsto_genBinomProd_proj_norm [CompleteSpace X] {P L : X →L[ℂ] X} (hP : P.comp P = P) :
    Tendsto (fun n : ℕ ↦ genBinomProd P L n) atTop (𝓝 (effectiveBinomOp P L)) := by
  let Q : X →L[ℂ] X := P.comp (L.comp P)
  have hQP : Q * P = Q := by
    dsimp [Q]; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, hP]
  have hQpowP : ∀ k : ℕ, 1 ≤ k → Q ^ k * P = Q ^ k := fun k hk ↦ by
    cases k with | zero => omega | succ k => rw [pow_succ, mul_assoc, hQP]
  have hsand_eq : ∀ n : ℕ, 1 ≤ n → (genBinomProd P Q n).comp P = P + ∑' k : ℕ,
      (if k ∈ Finset.Icc 1 n then ((n.choose k : ℝ) / (n : ℝ) ^ k) else 0) • Q ^ k := fun n _ ↦ by
    rw [genBinomProd_eq_pow_add_sum_simplexOpSum, ContinuousLinearMap.add_comp,
      ← ContinuousLinearMap.mul_def (P ^ n) P, proj_pow_mul_proj hP n, sum_comp_clm]; congr 1
    have hsum_term : ∀ k ∈ Finset.Icc 1 n,
        (simplexOpSum P Q n k).comp P = ((n.choose k : ℝ) / (n : ℝ) ^ k) • Q ^ k := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [simplexOpSum_def, ContinuousLinearMap.smul_comp, sum_comp_clm]
      have hbin : ∀ i ∈ discreteSimplex k n, (binomTerm P Q n k i).comp P = Q ^ k := fun _ _ ↦ by
        rw [binomTerm_def, ← ContinuousLinearMap.mul_def, wordProd_proj_sandwiched_mul_proj hP,
          hQpowP k hk.1]
      rw [Finset.sum_congr rfl hbin, Finset.sum_const, card_discreteSimplex_eq_choose,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv, mul_comm]
    rw [Finset.sum_congr rfl hsum_term, tsum_eq_sum (s := Finset.Icc 1 n) fun k hk ↦ by simp [hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  have hsumQ : Summable fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • Q ^ n := NormedSpace.expSeries_summable' Q
  have heff_eq : effectiveBinomOp P L =
      P + ∑' k : ℕ, (if 1 ≤ k then ((k.factorial : ℝ)⁻¹) else 0) • Q ^ k := by
    have hsumR : Summable fun k : ℕ ↦ (if 1 ≤ k then (k.factorial : ℝ)⁻¹ else 0) • Q ^ k :=
      hsumQ.congr_atTop (by filter_upwards [eventually_ge_atTop 1] with k hk; simp [hk])
    rw [effectiveBinomOp_def, ← ContinuousLinearMap.mul_def]; change NormedSpace.exp Q * P = _
    rw [congr_fun (NormedSpace.exp_eq_tsum ℝ) Q, ← hsumQ.tsum_mul_right,
      (hsumQ.mul_right P).tsum_eq_zero_add, hsumR.tsum_eq_zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, one_mul,
      nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, zero_smul, zero_add]
    congr 1; exact tsum_congr fun k ↦ by
      simp only [Nat.le_add_left, ↓reduceIte, smul_mul_assoc, hQpowP (k + 1) (Nat.succ_pos k)]
  have htendsto_sand : Tendsto (fun n : ℕ ↦ (genBinomProd P Q n).comp P) atTop
      (𝓝 (effectiveBinomOp P L)) := by
    have htail : Tendsto (fun n : ℕ ↦ ∑' k : ℕ,
        (if k ∈ Finset.Icc 1 n then ((n.choose k : ℝ) / (n : ℝ) ^ k) else 0) • Q ^ k)
        atTop (𝓝 (∑' k : ℕ, (if 1 ≤ k then ((k.factorial : ℝ)⁻¹) else 0) • Q ^ k)) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ ‖Q‖ ^ k / (k.factorial : ℝ))
        (by simpa [div_eq_inv_mul] using (Real.summable_pow_div_factorial ‖Q‖)) ?_ ?_
      · intro k; cases k with
        | zero => simp
        | succ k =>
          have hlim := tendsto_card_discreteSimplex_div (k + 1)
          simp only [card_discreteSimplex_eq_choose, one_div] at hlim
          have hev : ∀ᶠ n : ℕ in atTop,
              (if k + 1 ∈ Finset.Icc 1 n then ((n.choose (k + 1) : ℝ) / (n : ℝ) ^ (k + 1))
                else 0) • Q ^ (k + 1) =
              ((n.choose (k + 1) : ℝ) / (n : ℝ) ^ (k + 1)) • Q ^ (k + 1) := by
            filter_upwards [eventually_ge_atTop (k + 1)] with n hn; simp [Finset.mem_Icc, hn]
          exact Tendsto.congr' (EventuallyEq.symm hev)
            (by simpa using hlim.smul_const (Q ^ (k + 1)))
      · filter_upwards [eventually_ge_atTop 1] with n _ k
        by_cases hk : k ∈ Finset.Icc 1 n
        · simp only [hk, ↓reduceIte, norm_smul, Real.norm_eq_abs]
          rw [abs_of_nonneg (by positivity)]
          have hcard_le : (n.choose k : ℝ) / (n : ℝ) ^ k ≤ 1 / (k.factorial : ℝ) := by
            simpa [card_discreteSimplex_eq_choose] using
              card_discreteSimplex_div_le_inv_factorial k n
          calc ((n.choose k : ℝ) / (n : ℝ) ^ k) * ‖Q ^ k‖
              ≤ (1 / (k.factorial : ℝ)) * ‖Q‖ ^ k := mul_le_mul hcard_le
                (norm_pow_le_pow_of_le (norm_nonneg Q) le_rfl k) (norm_nonneg _) (by positivity)
            _ = ‖Q‖ ^ k / (k.factorial : ℝ) := by ring
        · simp only [hk, ↓reduceIte, zero_smul, norm_zero]; positivity
    refine Tendsto.congr' ?_ (by rw [heff_eq]; exact tendsto_const_nhds.add htail)
    filter_upwards [eventually_ge_atTop 1] with n hn; exact (hsand_eq n hn).symm
  obtain ⟨C, _, hCbound⟩ := exists_norm_genBinomProd_proj_sub_le (L := L) hP
  have hdiff_zero :
      Tendsto (fun n : ℕ ↦ genBinomProd P L n - (genBinomProd P Q n).comp P) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun n : ℕ ↦ C / (n : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn; exact hCbound n hn
  simpa [sub_add_cancel, zero_add] using hdiff_zero.add htendsto_sand
end ProjectionBinomial

/-! ### Section 3: Simplex-summand convergence lemma -/

section ZenoWorkhorse
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
private theorem banach_steinhaus_on_Icc [CompleteSpace X] {a b : ℝ} {L_lim : ℝ → X →L[ℂ] X}
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b)) :
    ∃ C₀ : ℝ, ∀ r : Set.Icc a b, ‖L_lim r.1‖ ≤ C₀ := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine banach_steinhaus (g := fun r : Set.Icc a b ↦ L_lim r.1) fun x ↦ ?_
  obtain ⟨C_x, hC_x⟩ :=
    (isCompact_range (continuousOn_iff_continuous_domRestrict.mp (hL_cont x)).norm).bddAbove
  exact ⟨C_x, fun r ↦ hC_x ⟨r, rfl⟩⟩
private theorem supOpNormOn_nonneg_of_le {a b C₀ : ℝ} (hab : a ≤ b) {L_lim : ℝ → X →L[ℂ] X}
    (hL_lim_le : ∀ r ∈ Set.Icc a b, ‖L_lim r‖ ≤ C₀) : 0 ≤ supOpNormOn L_lim (Set.Icc a b) := by
  rw [supOpNormOn_def]; exact le_csSup_of_le ⟨C₀, fun _ ⟨r, hr, h⟩ ↦ h ▸ hL_lim_le r hr⟩
    ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩ (norm_nonneg _)

/-- Uniform operator-norm boundedness on a compact interval `[a, b]` for a uniformly convergent
sequence of bounded operators with strongly continuous limit. -/
theorem exists_norm_le_on_compact [CompleteSpace X] {a b : ℝ} (_hab : a ≤ b)
    {L_seq : ℕ → ℝ → X →L[ℂ] X} {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ}
    (hs'_bound : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hs'_tendsto : Tendsto s' atTop (𝓝 0))
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b)) :
    ∃ C ≥ 1, (∀ r ∈ Set.Icc a b, ‖L_lim r‖ ≤ C) ∧
      (∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r‖ ≤ C) := by
  obtain ⟨C₀, hC₀⟩ := banach_steinhaus_on_Icc hL_cont
  obtain ⟨S₀, hS₀⟩ := hs'_tendsto.bddAbove_range
  refine ⟨max 1 (max C₀ (C₀ + S₀)), le_max_left _ _,
    fun r hr ↦ le_trans (hC₀ ⟨r, hr⟩) (le_trans (le_max_left _ _) (le_max_right _ _)),
    fun n r hr ↦ le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have h1 : ‖L_seq n r‖ ≤ ‖L_lim r‖ + ‖L_seq n r - L_lim r‖ := by
    simpa [sub_add_cancel] using norm_add_le (L_lim r) (L_seq n r - L_lim r)
  linarith [hC₀ ⟨r, hr⟩, hs'_bound n r hr, hS₀ ⟨n, rfl⟩]
private theorem norm_wordProd_le_pow {M L : X →L[ℂ] X} (hM : IsContraction M) {C : ℝ}
    (hC : ‖L‖ ≤ C) : ∀ (k : ℕ) (e : Fin (k + 1) → ℕ), ‖wordProd M L k e‖ ≤ C ^ k
  | 0, e => by rw [wordProd_zero, pow_zero]; exact norm_pow_le_one_of_isContraction hM (e 0)
  | k + 1, e => by
    rw [wordProd_succ]
    calc ‖(M ^ e (Fin.last (k + 1))).comp (L.comp (wordProd M L k (Fin.init e)))‖
        ≤ 1 * (C * C ^ k) := le_trans (norm_comp_three_le _ _ _)
          (mul_le_mul (norm_pow_le_one_of_isContraction hM _) (mul_le_mul hC
            (norm_wordProd_le_pow hM hC k (Fin.init e)) (norm_nonneg _)
            (le_trans (norm_nonneg L) hC)) (by positivity) zero_le_one)
      _ = C ^ (k + 1) := by ring
private theorem proj_comp_lim_pow_apply_proj {P L : X →L[ℂ] X} (hP : P.comp P = P) :
    ∀ (k : ℕ) (x : X), P (((P.comp (L.comp P)) ^ k) (P x)) = ((P.comp (L.comp P)) ^ k) (P x)
  | 0, x => DFunLike.congr_fun hP x
  | _ + 1, _ => by
    rw [pow_succ', ContinuousLinearMap.mul_def]; simp_rw [ContinuousLinearMap.comp_apply]
    exact DFunLike.congr_fun hP _
private theorem lim_apply_proj_comp_lim_pow {P L : X →L[ℂ] X} (hP : P.comp P = P)
    (k : ℕ) (x : X) : L (((P.comp (L.comp P)) ^ k) (P x)) = ((L * P) ^ (k + 1)) x := by
  induction k with
  | zero => simp [pow_one, ContinuousLinearMap.mul_def]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def]; simp_rw [ContinuousLinearMap.comp_apply]
    rw [proj_comp_lim_pow_apply_proj hP k x, ih, pow_succ' (L * P) (k + 1),
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    simp_rw [ContinuousLinearMap.comp_apply]
private theorem norm_wordProd_sub_proj_lim_le {M : ℝ → X →L[ℂ] X} {R R' : Set ℝ} {P : X →L[ℂ] X}
    {L_seq : ℕ → ℝ → X →L[ℂ] X} {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ} {C Λ : ℝ} (hC1 : 1 ≤ C)
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (hR' : R' ⊆ R) (hs'_bound : ∀ n : ℕ, ∀ r ∈ R, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hL_lim_le : ∀ r ∈ R, ‖L_lim r‖ ≤ C) (hL_seq_le : ∀ n : ℕ, ∀ r ∈ R, ‖L_seq n r‖ ≤ C)
    (hΛ0 : 0 ≤ Λ) (hΛ_sup : supOpNormOn L_lim R ≤ Λ) (hΛC : Λ ≤ C) {r : ℝ} (hr : r ∈ R')
    (n : ℕ) (x : X) : ∀ (k : ℕ) (e : Fin (k + 1) → ℕ),
      ‖wordProd (M r) (L_seq n r) k e x - ((P.comp ((L_lim r).comp P)) ^ k) (P x)‖ ≤
        C ^ k * ((k : ℝ) * s' n * ‖x‖ + ∑ l : Fin (k + 1),
          Λ ^ (-(l.1 : ℤ)) * uniformPowerSpeed M R' P (e l) (((L_lim r * P) ^ l.1) x)) := by
  have hP_proj : P.comp P = P := (comp_eq_of_isStronglyPowerConvergentTo
    (isStronglyPowerConvergentTo_of_isUniformlyStronglyPowerConvergentOn hP hr)).2.2
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hs'0 : 0 ≤ s' n := le_trans (norm_nonneg _) (hs'_bound n r (hR' hr))
  have hΛ_zero_imp : ∀ m : ℕ, Λ = 0 → m ≠ 0 → ((L_lim r * P) ^ m) x = 0 := fun m hΛ hm ↦ by
    have hL0 : L_lim r = 0 := norm_le_zero_iff.mp (by
      have : ‖L_lim r‖ ≤ supOpNormOn L_lim R := by
        rw [supOpNormOn_def]
        exact le_csSup ⟨C, fun _ ⟨s, hs, h⟩ ↦ h ▸ hL_lim_le s hs⟩ ⟨r, hR' hr, rfl⟩
      linarith)
    cases m with | zero => exact False.elim (hm rfl) | succ _ => simp [pow_succ', hL0]
  intro k; induction k with
  | zero =>
    intro e; rw [wordProd_zero, pow_zero, pow_zero, Nat.cast_zero, zero_mul, zero_mul, zero_add,
      Fin.sum_univ_one]
    change ‖(M r ^ e 0) x - P x‖ ≤ 1 * (1 * uniformPowerSpeed M R' P (e 0) x)
    rw [one_mul, one_mul]; exact norm_pow_sub_le_uniformPowerSpeed hM hP hr le_rfl x
  | succ k ih =>
    intro e; set W : X := wordProd (M r) (L_seq n r) k (Fin.init e) x
    set Z : X := ((P.comp ((L_lim r).comp P)) ^ k) (P x)
    have hW_norm : ‖W‖ ≤ C ^ k * ‖x‖ := le_trans ((wordProd (M r) (L_seq n r) k _).le_opNorm x)
      (mul_le_mul_of_nonneg_right (norm_wordProd_le_pow (hM r hr) (hL_seq_le n r (hR' hr)) k _)
        (norm_nonneg x))
    have hLHS_decomp : wordProd (M r) (L_seq n r) (k + 1) e x -
        ((P.comp ((L_lim r).comp P)) ^ (k + 1)) (P x) =
        (M r ^ e (Fin.last (k + 1))) (L_seq n r W - L_lim r W) +
          (M r ^ e (Fin.last (k + 1))) (L_lim r (W - Z)) +
          (M r ^ e (Fin.last (k + 1)) - P) (L_lim r Z) := by
      have h1 : wordProd (M r) (L_seq n r) (k + 1) e x =
          (M r ^ e (Fin.last (k + 1))) (L_seq n r W) := by
        rw [wordProd_succ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have h2 : ((P.comp ((L_lim r).comp P)) ^ (k + 1)) (P x) = P (L_lim r Z) := by
        rw [pow_succ', ContinuousLinearMap.mul_def]; simp_rw [ContinuousLinearMap.comp_apply]
        rw [proj_comp_lim_pow_apply_proj hP_proj k x]
      rw [h1, h2, sub_apply, map_sub, map_sub, map_sub]; abel
    have hM_le1 : ‖M r ^ e (Fin.last (k + 1))‖ ≤ 1 := norm_pow_le_one_of_isContraction (hM r hr) _
    have hpiece1 : ‖(M r ^ e (Fin.last (k + 1))) (L_seq n r W - L_lim r W)‖ ≤
        C ^ (k + 1) * (s' n * ‖x‖) := by
      calc ‖(M r ^ e (Fin.last (k + 1))) (L_seq n r W - L_lim r W)‖
          ≤ 1 * (s' n * (C ^ k * ‖x‖)) := le_trans (le_trans ((M r ^ e _).le_opNorm _)
            (mul_le_mul_of_nonneg_left ((L_seq n r - L_lim r).le_opNorm W) (norm_nonneg _)))
            (by gcongr; exact hs'_bound n r (hR' hr))
        _ ≤ (C ^ k * C) * (s' n * ‖x‖) := by
            rw [show (1 : ℝ) * (s' n * (C ^ k * ‖x‖)) = (C ^ k * 1) * (s' n * ‖x‖) by ring]; gcongr
        _ = C ^ (k + 1) * (s' n * ‖x‖) := by ring
    have hpiece2 : ‖(M r ^ e (Fin.last (k + 1))) (L_lim r (W - Z))‖ ≤
        C ^ (k + 1) * ((k : ℝ) * s' n * ‖x‖ + ∑ j : Fin (k + 1), Λ ^ (-(j.1 : ℤ)) *
          uniformPowerSpeed M R' P (e j.castSucc) (((L_lim r * P) ^ j.1) x)) := by
      calc ‖(M r ^ e (Fin.last (k + 1))) (L_lim r (W - Z))‖
          ≤ 1 * (C * ‖W - Z‖) := le_trans (le_trans ((M r ^ e _).le_opNorm _)
            (mul_le_mul_of_nonneg_left ((L_lim r).le_opNorm _) (norm_nonneg _)))
            (by gcongr; exact hL_lim_le r (hR' hr))
        _ ≤ C * (C ^ k * ((k : ℝ) * s' n * ‖x‖ + ∑ j : Fin (k + 1), Λ ^ (-(j.1 : ℤ)) *
              uniformPowerSpeed M R' P (Fin.init e j) (((L_lim r * P) ^ j.1) x))) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (ih (Fin.init e)) hC0
        _ = C ^ (k + 1) * ((k : ℝ) * s' n * ‖x‖ + ∑ j : Fin (k + 1), Λ ^ (-(j.1 : ℤ)) *
              uniformPowerSpeed M R' P (e j.castSucc) (((L_lim r * P) ^ j.1) x)) := by
            rw [pow_succ', ← mul_assoc]; rfl
    have hpiece3 : ‖(M r ^ e (Fin.last (k + 1)) - P) (L_lim r Z)‖ ≤
        C ^ (k + 1) * (Λ ^ (-((k + 1 : ℕ) : ℤ)) *
          uniformPowerSpeed M R' P (e (Fin.last (k + 1))) (((L_lim r * P) ^ (k + 1)) x)) := by
      rw [lim_apply_proj_comp_lim_pow hP_proj k x]; set y : X := ((L_lim r * P) ^ (k + 1)) x
      refine le_trans (norm_pow_sub_le_uniformPowerSpeed hM hP hr le_rfl y) ?_
      have h0 := uniformPowerSpeed_nonneg hM hP (e (Fin.last (k + 1))) y
      by_cases hΛ : Λ = 0
      · have hyz : y = 0 := hΛ_zero_imp (k + 1) hΛ (Nat.succ_ne_zero k)
        have hle2 := uniformPowerSpeed_le_two_mul_norm hM hP (e (Fin.last (k + 1))) y
        rw [hyz, norm_zero, mul_zero] at hle2; rw [hyz] at h0
        rw [show uniformPowerSpeed M R' P (e (Fin.last (k + 1))) y = 0 by
          rw [hyz]; exact le_antisymm hle2 h0, mul_zero, mul_zero]
      · have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ0 (Ne.symm hΛ)
        have hpow_le : Λ ^ (k + 1) ≤ C ^ (k + 1) := pow_le_pow_left₀ hΛ0 hΛC (k + 1)
        rw [zpow_neg, zpow_natCast]
        calc uniformPowerSpeed M R' P (e (Fin.last (k + 1))) y
            = (Λ ^ (k + 1) * (Λ ^ (k + 1))⁻¹) *
                uniformPowerSpeed M R' P (e (Fin.last (k + 1))) y := by
              rw [mul_inv_cancel₀ (ne_of_gt (pow_pos hΛ_pos (k + 1))), one_mul]
          _ ≤ C ^ (k + 1) * ((Λ ^ (k + 1))⁻¹ *
                uniformPowerSpeed M R' P (e (Fin.last (k + 1))) y) := by rw [← mul_assoc]; gcongr
    refine le_trans (hLHS_decomp ▸ norm_add_three_le _ _ _) (le_trans
      (add_le_add (add_le_add hpiece1 hpiece2) hpiece3) (le_of_eq ?_))
    rw [Fin.sum_univ_castSucc (n := k + 1)]; simp only [Fin.val_castSucc, Fin.val_last]
    push_cast; ring

/-- Flexible `Λ`-parameterized quantitative error bound for `simplexOpSum` on compact intervals
`[a, b]`, allowing any upper bound `supOpNormOn L_lim [a, b] ≤ Λ` (`0 ≤ Λ`). -/
theorem zenoWorkhorse_bound_of_le [CompleteSpace X] {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X} {L_seq : ℕ → ℝ → X →L[ℂ] X}
    {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ} {Λ : ℝ} (hM : ∀ r ∈ R', IsContraction (M r))
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) (hR' : R' ⊆ Set.Icc a b)
    (hs'_bound : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hs'_tendsto : Tendsto s' atTop (𝓝 0))
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b))
    (hΛ0 : 0 ≤ Λ) (hΛ_sup : supOpNormOn L_lim (Set.Icc a b) ≤ Λ) :
    ∃ C ≥ 1, (∀ r ∈ Set.Icc a b, ‖L_lim r‖ ≤ C) ∧
      (∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r‖ ≤ C) ∧ Λ ≤ C ∧
      ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, k ≤ n → ∀ r ∈ R', ∀ x : X,
        ∀ N : Fin (k + 1) → ℕ, (∀ l, 1 ≤ N l) →
          ‖simplexOpSum (M r) (L_seq n r) n k x -
            ((k.factorial : ℝ)⁻¹ • ((P.comp ((L_lim r).comp P)) ^ k)) x‖ ≤
            (k : ℝ) * C ^ k / ((k - 1).factorial : ℝ) * (s' n * ‖x‖ +
              Finset.univ.sup' Finset.univ_nonempty fun l : Fin (k + 1) ↦
                Λ ^ (-(l.1 : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l.1) x) +
                  (N l : ℝ) / (n : ℝ) * ‖x‖) := by
  obtain ⟨C₀, hC₀1, hL_lim_le, hL_seq_le⟩ :=
    exists_norm_le_on_compact hab hs'_bound hs'_tendsto hL_cont
  let B : ℝ := max C₀ Λ; have hB1 : 1 ≤ B := le_trans hC₀1 (le_max_left _ _)
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1; have hΛB : Λ ≤ B := le_max_right _ _
  have hL_lim_B : ∀ r ∈ Set.Icc a b, ‖L_lim r‖ ≤ B := fun r hr ↦
    le_trans (hL_lim_le r hr) (le_max_left _ _)
  have hL_seq_B : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r‖ ≤ B := fun n r hr ↦
    le_trans (hL_seq_le n r hr) (le_max_left _ _)
  refine ⟨16 * B, by linarith, fun r hr ↦ by linarith [hL_lim_B r hr],
    fun n r hr ↦ by linarith [hL_seq_B n r hr], by linarith, fun k hk n hkn r hr x N hN ↦ ?_⟩
  have hP_proj : P.comp P = P := (comp_eq_of_isStronglyPowerConvergentTo
    (isStronglyPowerConvergentTo_of_isUniformlyStronglyPowerConvergentOn hP hr)).2.2
  have hP_contr : ‖P‖ ≤ 1 := isContraction_of_unif_nonempty hM hP ⟨r, hr⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have hfac_eq : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (Nat.ne_of_gt hk)).symm
  have hfac_pred_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set Q : X →L[ℂ] X := P.comp ((L_lim r).comp P)
  have hQ_norm : ‖Q‖ ≤ B := le_trans (norm_comp_three_le P (L_lim r) P) (by
    calc ‖P‖ * (‖L_lim r‖ * ‖P‖) ≤ 1 * (B * 1) := by gcongr; exact hL_lim_B r (hR' hr)
      _ = B := by ring)
  have hQpow_x : (Q ^ k) x = (Q ^ k) (P x) := by
    cases k with
    | zero => omega
    | succ m =>
      have hQP : Q * P = Q := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
          ContinuousLinearMap.comp_assoc, hP_proj]
      exact (DFunLike.congr_fun (by rw [pow_succ, mul_assoc, hQP] : Q ^ (m + 1) * P = Q ^ (m + 1))
        x).symm
  rw [simplexOpSum_apply, smul_apply]; set dS := discreteSimplex k n with hdS
  set dI := discreteSimplexInterior n k N with hdI
  have hsub : dI ⊆ dS := discreteSimplexInterior_subset n k N
  have hcard_I : (dI.card : ℝ) / (n : ℝ) ^ k ≤ 1 / (k.factorial : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (b := (dS.card : ℝ))
      (by exact_mod_cast Finset.card_le_card hsub) (le_of_lt hnk_pos))
      (by rw [hdS]; exact card_discreteSimplex_div_le_inv_factorial k n)
  have hdecomp : ((n : ℝ) ^ k)⁻¹ • ∑ i ∈ dS, binomTerm (M r) (L_seq n r) n k i x -
      (k.factorial : ℝ)⁻¹ • (Q ^ k) x =
      ((n : ℝ) ^ k)⁻¹ • ∑ i ∈ dI, (binomTerm (M r) (L_seq n r) n k i x - (Q ^ k) x) +
        ((n : ℝ) ^ k)⁻¹ • ∑ i ∈ dS \ dI, binomTerm (M r) (L_seq n r) n k i x +
        ((dI.card : ℝ) / (n : ℝ) ^ k - (k.factorial : ℝ)⁻¹) • (Q ^ k) x := by
    rw [← Finset.sum_sdiff hsub (f := fun i ↦ binomTerm (M r) (L_seq n r) n k i x),
      Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_sub,
      smul_smul, div_eq_mul_inv, mul_comm ((n : ℝ) ^ k)⁻¹]; module
  let fTerm : Fin (k + 1) → ℝ := fun l ↦
    Λ ^ (-(l.1 : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l.1) x) +
      (N l : ℝ) / (n : ℝ) * ‖x‖
  set Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fTerm
  have hfTerm_ge : ∀ l : Fin (k + 1), (N l : ℝ) / (n : ℝ) * ‖x‖ ≤ Mmax := fun l ↦ by
    have h0 := mul_nonneg (zpow_nonneg hΛ0 (-(l.1 : ℤ)))
      (uniformPowerSpeed_nonneg hM hP (N l) (((L_lim r * P) ^ l.1) x))
    exact le_trans (by dsimp [fTerm]; linarith) (Finset.le_sup' (f := fTerm) (Finset.mem_univ l))
  have hMmax_nonneg : 0 ≤ Mmax := le_trans (by positivity) (hfTerm_ge 0)
  have hs'0 : 0 ≤ s' n := le_trans (norm_nonneg _) (hs'_bound n r (hR' hr))
  have hterm1 : ‖((n : ℝ) ^ k)⁻¹ • ∑ i ∈ dI, (binomTerm (M r) (L_seq n r) n k i x - (Q ^ k) x)‖ ≤
      (B ^ k / (k.factorial : ℝ)) * ((k : ℝ) * s' n * ‖x‖ + (k + 1 : ℝ) * Mmax) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnk_pos)]
    have heach : ∀ i ∈ dI, ‖binomTerm (M r) (L_seq n r) n k i x - (Q ^ k) x‖ ≤
        B ^ k * ((k : ℝ) * s' n * ‖x‖ + (k + 1 : ℝ) * Mmax) := fun i hi ↦ by
      rw [binomTerm_def, hQpow_x]
      have hwp := norm_wordProd_sub_proj_lim_le hB1 hM hP hR' hs'_bound hL_lim_B hL_seq_B
        hΛ0 hΛ_sup hΛB hr n x k (fullExponents n k i)
      have hsum_le : ∑ l : Fin (k + 1), Λ ^ (-(l.1 : ℤ)) *
          uniformPowerSpeed M R' P (fullExponents n k i l) (((L_lim r * P) ^ l.1) x) ≤
          (k + 1 : ℝ) * Mmax := by
        refine le_trans (Finset.sum_le_sum (g := fun _ ↦ Mmax) fun l _ ↦ ?_) ?_
        · have h1 := mul_le_mul_of_nonneg_left (uniformPowerSpeed_antitone hM hP
            (((L_lim r * P) ^ l.1) x) (le_fullExponents_of_mem_discreteSimplexInterior hi l))
            (zpow_nonneg hΛ0 (-(l.1 : ℤ)))
          refine le_trans ?_ (Finset.le_sup' (f := fTerm) (Finset.mem_univ l))
          dsimp [fTerm]; linarith [show 0 ≤ (N l : ℝ) / (n : ℝ) * ‖x‖ by positivity]
        · simp [Finset.sum_const, nsmul_eq_mul]
      exact le_trans hwp (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hB0 k))
    have hsum_int : ‖∑ i ∈ dI, (binomTerm (M r) (L_seq n r) n k i x - (Q ^ k) x)‖ ≤
        (dI.card : ℝ) * (B ^ k * ((k : ℝ) * s' n * ‖x‖ + (k + 1 : ℝ) * Mmax)) := by
      refine le_trans (norm_sum_le_of_le _ heach) ?_; simp [Finset.sum_const, nsmul_eq_mul]
    calc ((n : ℝ) ^ k)⁻¹ * ‖∑ i ∈ dI, (binomTerm (M r) (L_seq n r) n k i x - (Q ^ k) x)‖
        ≤ ((dI.card : ℝ) / (n : ℝ) ^ k) *
            (B ^ k * ((k : ℝ) * s' n * ‖x‖ + (k + 1 : ℝ) * Mmax)) := by
          rw [div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_int (by positivity)
      _ ≤ (1 / (k.factorial : ℝ)) * (B ^ k * ((k : ℝ) * s' n * ‖x‖ + (k + 1 : ℝ) * Mmax)) := by
          gcongr
      _ = (B ^ k / (k.factorial : ℝ)) * ((k : ℝ) * s' n * ‖x‖ + (k + 1 : ℝ) * Mmax) := by ring
  have hcard_sd := card_sdiff_discreteSimplex_div_le hk hkn N; rw [← hdS, ← hdI] at hcard_sd
  have hsumN_x : ((∑ l, (N l : ℝ)) / (n : ℝ)) * ‖x‖ ≤ (k + 1 : ℝ) * Mmax := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ Mmax) fun l _ ↦ hfTerm_ge l) ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hterm2 : ‖((n : ℝ) ^ k)⁻¹ • ∑ i ∈ dS \ dI, binomTerm (M r) (L_seq n r) n k i x‖ ≤
      ((k + 1 : ℝ) * B ^ k / ((k - 1).factorial : ℝ)) * Mmax := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnk_pos)]
    have hsum_sd : ‖∑ i ∈ dS \ dI, binomTerm (M r) (L_seq n r) n k i x‖ ≤
        ((dS \ dI).card : ℝ) * (B ^ k * ‖x‖) := by
      refine le_trans (norm_sum_le_of_le _ (n := fun _ ↦ B ^ k * ‖x‖) fun i _ ↦ ?_) ?_
      · rw [binomTerm_def]
        exact le_trans ((wordProd (M r) (L_seq n r) k _).le_opNorm x) (mul_le_mul_of_nonneg_right
          (norm_wordProd_le_pow (hM r hr) (hL_seq_B n r (hR' hr)) k _) (norm_nonneg x))
      · simp [Finset.sum_const, nsmul_eq_mul]
    calc ((n : ℝ) ^ k)⁻¹ * ‖∑ i ∈ dS \ dI, binomTerm (M r) (L_seq n r) n k i x‖
        ≤ B ^ k * ((((dS \ dI).card : ℝ) / (n : ℝ) ^ k) * ‖x‖) := by
          have := mul_le_mul_of_nonneg_left hsum_sd (le_of_lt (inv_pos.mpr hnk_pos))
          linarith [show ((n : ℝ) ^ k)⁻¹ * (((dS \ dI).card : ℝ) * (B ^ k * ‖x‖)) =
            B ^ k * ((((dS \ dI).card : ℝ) / (n : ℝ) ^ k) * ‖x‖) by ring]
      _ ≤ B ^ k * ((1 / (((k - 1).factorial : ℝ) * (n : ℝ))) * (∑ l, (N l : ℝ)) * ‖x‖) := by gcongr
      _ = (B ^ k / ((k - 1).factorial : ℝ)) * (((∑ l, (N l : ℝ)) / (n : ℝ)) * ‖x‖) := by ring
      _ ≤ ((k + 1 : ℝ) * B ^ k / ((k - 1).factorial : ℝ)) * Mmax := by
          rw [show (k + 1 : ℝ) * B ^ k / ((k - 1).factorial : ℝ) * Mmax =
            (B ^ k / ((k - 1).factorial : ℝ)) * ((k + 1 : ℝ) * Mmax) by ring]; gcongr
  have hB_le_2B : B ^ k ≤ (2 * B) ^ k := pow_le_pow_left₀ hB0 (by linarith) k
  have hterm3 : ‖((dI.card : ℝ) / (n : ℝ) ^ k - (k.factorial : ℝ)⁻¹) • (Q ^ k) x‖ ≤
      (2 * (k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos
      (by linarith [hcard_I, show 1 / (k.factorial : ℝ) = (k.factorial : ℝ)⁻¹ from one_div _]),
      neg_sub]
    have hsplit_diff : (k.factorial : ℝ)⁻¹ - (dI.card : ℝ) / (n : ℝ) ^ k =
        ((k.factorial : ℝ)⁻¹ - (dS.card : ℝ) / (n : ℝ) ^ k) +
          ((dS.card : ℝ) - (dI.card : ℝ)) / (n : ℝ) ^ k := by ring
    have hpartA : (k.factorial : ℝ)⁻¹ - (dS.card : ℝ) / (n : ℝ) ^ k ≤
        (2 : ℝ) ^ k / (((k - 1).factorial : ℝ) * (n : ℝ)) := by
      have h1 := abs_card_discreteSimplex_div_sub_inv_factorial_le hk hkn
      have hds_le := card_discreteSimplex_div_le_inv_factorial k n; rw [← hdS] at h1 hds_le
      rw [abs_sub_comm, abs_of_nonneg (by linarith [one_div (k.factorial : ℝ)])] at h1
      simpa [one_div] using h1
    have hpartB : ((dS.card : ℝ) - (dI.card : ℝ)) / (n : ℝ) ^ k ≤
        (1 / (((k - 1).factorial : ℝ) * (n : ℝ))) * ∑ l, (N l : ℝ) := by
      have h1 := abs_card_discreteSimplex_sub_interior_div_le hk hkn N; rw [← hdS, ← hdI] at h1
      have hle : (dI.card : ℝ) ≤ (dS.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      rwa [abs_of_nonneg (by linarith)] at h1
    have hQx : ‖(Q ^ k) x‖ ≤ B ^ k * ‖x‖ := le_trans ((Q ^ k).le_opNorm x)
      (mul_le_mul_of_nonneg_right (norm_pow_le_pow_of_le hB0 hQ_norm k) (norm_nonneg x))
    have h1_le_N0 : (1 : ℝ) ≤ (N 0 : ℝ) := by exact_mod_cast hN 0
    have hpartA_x : ((2 : ℝ) ^ k / (((k - 1).factorial : ℝ) * (n : ℝ))) * (B ^ k * ‖x‖) ≤
        ((2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax := by
      calc ((2 : ℝ) ^ k / (((k - 1).factorial : ℝ) * (n : ℝ))) * (B ^ k * ‖x‖)
          = ((2 * B) ^ k / ((k - 1).factorial : ℝ)) * (1 / (n : ℝ) * ‖x‖) := by rw [mul_pow]; ring
        _ ≤ ((2 * B) ^ k / ((k - 1).factorial : ℝ)) * ((N 0 : ℝ) / (n : ℝ) * ‖x‖) := by gcongr
        _ ≤ ((2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax := by gcongr; exact hfTerm_ge 0
    have hpartB_x : ((1 / (((k - 1).factorial : ℝ) * (n : ℝ))) * ∑ l, (N l : ℝ)) * (B ^ k * ‖x‖) ≤
        ((k + 1 : ℝ) * B ^ k / ((k - 1).factorial : ℝ)) * Mmax := by
      rw [show ((1 / (((k - 1).factorial : ℝ) * (n : ℝ))) * ∑ l, (N l : ℝ)) * (B ^ k * ‖x‖) =
          (B ^ k / ((k - 1).factorial : ℝ)) * (((∑ l, (N l : ℝ)) / (n : ℝ)) * ‖x‖) by ring,
        show ((k + 1 : ℝ) * B ^ k / ((k - 1).factorial : ℝ)) * Mmax =
          (B ^ k / ((k - 1).factorial : ℝ)) * ((k + 1 : ℝ) * Mmax) by ring]; gcongr
    have h2B_le : (2 * B) ^ k ≤ (k + 1 : ℝ) * (2 * B) ^ k :=
      by nlinarith [Nat.cast_nonneg (α := ℝ) k, pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) k]
    have hsplit_mul : ((k.factorial : ℝ)⁻¹ - (dI.card : ℝ) / (n : ℝ) ^ k) * ‖(Q ^ k) x‖ ≤
        ((2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax +
          ((k + 1 : ℝ) * B ^ k / ((k - 1).factorial : ℝ)) * Mmax := by
      rw [hsplit_diff]
      refine le_trans (mul_le_mul (add_le_add hpartA hpartB) hQx (norm_nonneg _) (by positivity)) ?_
      rw [add_mul]; exact add_le_add hpartA_x hpartB_x
    calc ((k.factorial : ℝ)⁻¹ - (dI.card : ℝ) / (n : ℝ) ^ k) * ‖(Q ^ k) x‖
        ≤ ((2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax +
            ((k + 1 : ℝ) * B ^ k / ((k - 1).factorial : ℝ)) * Mmax := hsplit_mul
      _ ≤ ((k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax +
            ((k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax := by gcongr
      _ = (2 * (k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax := by ring
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfac_le : ((k - 1).factorial : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le k 1)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h8_16 : 8 * (2 * B) ^ k ≤ (16 * B) ^ k := by
    rw [show (16 * B) ^ k = (8 : ℝ) ^ k * (2 * B) ^ k by rw [← mul_pow]; ring]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_self_pow₀ (by norm_num) (Nat.ne_of_gt hk)) (by positivity)
  have hB_16B : B ^ k ≤ (16 * B) ^ k := pow_le_pow_left₀ hB0 (by linarith) k
  have hterm1' : (B ^ k / (k.factorial : ℝ)) * ((k : ℝ) * s' n * ‖x‖ + (k + 1 : ℝ) * Mmax) ≤
      ((k : ℝ) * (16 * B) ^ k / ((k - 1).factorial : ℝ)) * (s' n * ‖x‖) +
        ((k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax := by
    rw [mul_add]; refine add_le_add ?_ ?_
    · rw [hfac_eq, show (B ^ k / ((k : ℝ) * ((k - 1).factorial : ℝ))) * ((k : ℝ) * s' n * ‖x‖) =
        (1 * B ^ k / ((k - 1).factorial : ℝ)) * (s' n * ‖x‖) by
        field_simp [ne_of_gt hk_pos, ne_of_gt hfac_pred_pos]]; gcongr
    · rw [show ((k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax =
        ((2 * B) ^ k / ((k - 1).factorial : ℝ)) * ((k + 1 : ℝ) * Mmax) by ring]; gcongr
  have hMmax_tot : ((k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax +
      ((k + 1 : ℝ) * B ^ k / ((k - 1).factorial : ℝ)) * Mmax +
      (2 * (k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax ≤
      ((k : ℝ) * (16 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax := by
    have hk4 : 4 * (k + 1 : ℝ) ≤ 8 * (k : ℝ) := by linarith
    have hmid : ((k + 1 : ℝ) * B ^ k / ((k - 1).factorial : ℝ)) * Mmax ≤
        ((k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax := by gcongr
    calc ((k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax +
            ((k + 1 : ℝ) * B ^ k / ((k - 1).factorial : ℝ)) * Mmax +
            (2 * (k + 1 : ℝ) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax
        ≤ ((4 * (k + 1 : ℝ)) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax :=
          le_trans (add_le_add (add_le_add le_rfl hmid) le_rfl) (le_of_eq (by ring))
      _ ≤ ((8 * (k : ℝ)) * (2 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax := by gcongr
      _ = ((k : ℝ) * (8 * (2 * B) ^ k) / ((k - 1).factorial : ℝ)) * Mmax := by ring
      _ ≤ ((k : ℝ) * (16 * B) ^ k / ((k - 1).factorial : ℝ)) * Mmax := by gcongr
  have h3 := le_trans (hdecomp ▸ norm_add_three_le _ _ _)
    (add_le_add (add_le_add hterm1 hterm2) hterm3)
  linarith [mul_add ((k : ℝ) * (16 * B) ^ k / ((k - 1).factorial : ℝ)) (s' n * ‖x‖) Mmax]
/-- Exact statement of the simplex-summand workhorse lemma with `sMaxBino`. -/
theorem zenoWorkhorse_bound [CompleteSpace X] {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X} {L_seq : ℕ → ℝ → X →L[ℂ] X}
    {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ} (hM : ∀ r ∈ R', IsContraction (M r))
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) (hR' : R' ⊆ Set.Icc a b)
    (hs'_bound : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hs'_tendsto : Tendsto s' atTop (𝓝 0))
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b)) :
    ∃ C ≥ 1, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, k ≤ n → ∀ r ∈ R', ∀ x : X,
      ∀ N : Fin (k + 1) → ℕ, (∀ l, 1 ≤ N l) →
        ‖simplexOpSum (M r) (L_seq n r) n k x -
          ((k.factorial : ℝ)⁻¹ • ((P.comp ((L_lim r).comp P)) ^ k)) x‖ ≤
          (k : ℝ) * C ^ k / ((k - 1).factorial : ℝ) *
            (s' n * ‖x‖ + sMaxBino M L_lim (Set.Icc a b) R' P n k x r N) := by
  obtain ⟨C₀, _, hL_lim_le, _⟩ := exists_norm_le_on_compact hab hs'_bound hs'_tendsto hL_cont
  obtain ⟨C, hC1, _, _, _, hbound⟩ := zenoWorkhorse_bound_of_le hab hM hP hR' hs'_bound
    hs'_tendsto hL_cont (supOpNormOn_nonneg_of_le hab hL_lim_le) le_rfl
  exact ⟨C, hC1, fun k hk n hkn r hr x N hN ↦ by
    simpa only [sMaxBino_def, binoRateTerm_def] using hbound k hk n hkn r hr x N hN⟩
private theorem continuousOn_lim_mul_proj_pow [CompleteSpace X] {a b : ℝ}
    {L_lim : ℝ → X →L[ℂ] X} (P : X →L[ℂ] X)
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b)) (x : X) :
    ∀ l : ℕ, ContinuousOn (fun r : ℝ ↦ ((L_lim r * P) ^ l) x) (Set.Icc a b)
  | 0 => by change ContinuousOn (fun _ : ℝ ↦ x) (Set.Icc a b); exact continuousOn_const
  | l + 1 => by
    obtain ⟨C₀, hC₀⟩ := banach_steinhaus_on_Icc hL_cont; let B : ℝ := max 1 C₀
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hP_pos : 0 < ‖P‖ + 1 := by linarith [norm_nonneg P]
    rw [Metric.continuousOn_iff]; intro r hr ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousOn_iff.mp
      (continuousOn_lim_mul_proj_pow P hL_cont x l) r hr (ε / (2 * B * (‖P‖ + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hδ₂_bound⟩ := Metric.continuousOn_iff.mp
      (hL_cont (P (((L_lim r * P) ^ l) x))) r hr (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hsr ↦ ?_⟩
    have h1 := hδ₁_bound s hs (lt_of_lt_of_le hsr (min_le_left _ _))
    have h2 := hδ₂_bound s hs (lt_of_lt_of_le hsr (min_le_right _ _))
    rw [dist_eq_norm] at h1 h2 ⊢
    have hdecomp : ((L_lim s * P) ^ (l + 1)) x - ((L_lim r * P) ^ (l + 1)) x =
        L_lim s (P (((L_lim s * P) ^ l) x - ((L_lim r * P) ^ l) x)) +
          (L_lim s (P (((L_lim r * P) ^ l) x)) - L_lim r (P (((L_lim r * P) ^ l) x))) := by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ',
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub, map_sub]; abel
    have hL_s_le : ‖L_lim s‖ ≤ B := le_trans (hC₀ ⟨s, hs⟩) (le_max_right _ _)
    have hterm1 : ‖L_lim s (P (((L_lim s * P) ^ l) x - ((L_lim r * P) ^ l) x))‖ < ε / 2 := by
      calc ‖L_lim s (P (((L_lim s * P) ^ l) x - ((L_lim r * P) ^ l) x))‖
          ≤ B * ((‖P‖ + 1) * ‖((L_lim s * P) ^ l) x - ((L_lim r * P) ^ l) x‖) :=
            le_trans (le_trans ((L_lim s).le_opNorm _)
              (mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _))) (by gcongr; linarith)
        _ < B * ((‖P‖ + 1) * (ε / (2 * B * (‖P‖ + 1)))) := by gcongr
        _ = ε / 2 := by field_simp [ne_of_gt hB_pos, ne_of_gt hP_pos]
    linarith [hdecomp ▸ norm_add_le (L_lim s (P (((L_lim s * P) ^ l) x - ((L_lim r * P) ^ l) x)))
      (L_lim s (P (((L_lim r * P) ^ l) x)) - L_lim r (P (((L_lim r * P) ^ l) x)))]
private theorem exists_forall_mem_Icc_uniformPowerSpeed_lt {a b : ℝ} {M : ℝ → X →L[ℂ] X}
    {R' : Set ℝ} {P : X →L[ℂ] X} (hM : ∀ r ∈ R', IsContraction (M r))
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) {y : ℝ → X}
    (hy : ContinuousOn y (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ r ∈ Set.Icc a b, uniformPowerSpeed M R' P M₀ (y r) < ε := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hy_res := continuousOn_iff_continuous_domRestrict.mp hy
  have hcover : ∀ r : Set.Icc a b, ∃ m : ℕ, uniformPowerSpeed M R' P m (y r.1) < ε := fun r ↦ by
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (tendsto_uniformPowerSpeed_zero hM hP (y r.1)) ε hε
    refine ⟨m, ?_⟩; have h1 := hm m le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (uniformPowerSpeed_nonneg hM hP m _)] at h1
  choose m hm using hcover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun r : Set.Icc a b ↦ {s : Set.Icc a b | uniformPowerSpeed M R' P (m r) (y s.1) < ε})
    (fun r ↦ isOpen_lt ((continuous_uniformPowerSpeed hM hP (m r)).comp hy_res) continuous_const)
    (fun r _ ↦ Set.mem_iUnion.mpr ⟨r, hm r⟩)
  refine ⟨t.sup m, fun r hr ↦ ?_⟩
  obtain ⟨r₀, hr₀t, hr₀⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ ⟨r, hr⟩))
  exact lt_of_le_of_lt (uniformPowerSpeed_antitone hM hP (y r) (Finset.le_sup hr₀t)) hr₀
private theorem exists_one_le_forall_mem_Icc_zpow_mul_speed_lt [CompleteSpace X] {a b : ℝ}
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X} {L_lim : ℝ → X →L[ℂ] X}
    (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b))
    {Λ δ : ℝ} (hΛ0 : 0 ≤ Λ) (hδ : 0 < δ) (l : ℕ) (x : X) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ r ∈ Set.Icc a b,
      Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P m (((L_lim r * P) ^ l) x) < δ := by
  have hcoeff_pos : 0 < Λ ^ (-(l : ℤ)) + 1 := by linarith [zpow_nonneg hΛ0 (-(l : ℤ))]
  obtain ⟨m₀, hm₀⟩ := exists_forall_mem_Icc_uniformPowerSpeed_lt hM hP
    (continuousOn_lim_mul_proj_pow P hL_cont x l) (ε := δ / (Λ ^ (-(l : ℤ)) + 1)) (by positivity)
  refine ⟨max 1 m₀, le_max_left _ _, fun r hr ↦ ?_⟩
  have hlt := lt_of_le_of_lt
    (uniformPowerSpeed_antitone hM hP (((L_lim r * P) ^ l) x) (le_max_right 1 m₀)) (hm₀ r hr)
  calc Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (max 1 m₀) (((L_lim r * P) ^ l) x)
      ≤ (Λ ^ (-(l : ℤ)) + 1) * uniformPowerSpeed M R' P (max 1 m₀) (((L_lim r * P) ^ l) x) :=
        mul_le_mul_of_nonneg_right (by linarith) (uniformPowerSpeed_nonneg hM hP _ _)
    _ < (Λ ^ (-(l : ℤ)) + 1) * (δ / (Λ ^ (-(l : ℤ)) + 1)) := by gcongr
    _ = δ := by field_simp [ne_of_gt hcoeff_pos]
private theorem uniformPowerSpeed_apply_pow_le {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P L : X →L[ℂ] X}
    {C₀ : ℝ} (hM : ∀ r ∈ R', IsContraction (M r)) (hP : IsUniformlyStronglyPowerConvergentOn M R' P)
    (hP_contr : ‖P‖ ≤ 1) (hC₀ : 0 ≤ C₀) (hL : ‖L‖ ≤ C₀) (m l : ℕ) (x : X) :
    uniformPowerSpeed M R' P m (((L * P) ^ l) x) ≤ 2 * (C₀ ^ l * ‖x‖) :=
  le_trans (uniformPowerSpeed_le_two_mul_norm hM hP m _) (mul_le_mul_of_nonneg_left
    (le_trans (((L * P) ^ l).le_opNorm x) (mul_le_mul_of_nonneg_right
      (norm_pow_le_pow_of_le hC₀ (le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
        (by simpa only [mul_one] using mul_le_mul hL hP_contr (norm_nonneg P) hC₀)) l)
      (norm_nonneg x))) zero_le_two)

/-- Uniform-in-`R'` strong convergence of the `k`-th simplex operator sum as `n → ∞`. -/
theorem tendstoUniformlyOn_simplexOpSum [CompleteSpace X] {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X} {L_seq : ℕ → ℝ → X →L[ℂ] X}
    {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ} (hM : ∀ r ∈ R', IsContraction (M r))
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) (hR' : R' ⊆ Set.Icc a b)
    (hs'_bound : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hs'_tendsto : Tendsto s' atTop (𝓝 0))
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b)) {k : ℕ} (hk : 1 ≤ k)
    (x : X) : TendstoUniformlyOn (fun (n : ℕ) (r : ℝ) ↦ simplexOpSum (M r) (L_seq n r) n k x)
      (fun r ↦ ((k.factorial : ℝ)⁻¹ • ((P.comp ((L_lim r).comp P)) ^ k)) x) atTop R' := by
  obtain ⟨C, hC1, hbound⟩ := zenoWorkhorse_bound hab hM hP hR' hs'_bound hs'_tendsto hL_cont
  obtain ⟨C₀, _, hL_lim_le, _⟩ := exists_norm_le_on_compact hab hs'_bound hs'_tendsto hL_cont
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let K : ℝ := (k : ℝ) * C ^ k / ((k - 1).factorial : ℝ)
  have hK_pos : 0 < K := div_pos (mul_pos (Nat.cast_pos.mpr hk)
    (pow_pos (lt_of_lt_of_le zero_lt_one hC1) k)) (Nat.cast_pos.mpr (Nat.factorial_pos (k - 1)))
  let Λ : ℝ := supOpNormOn L_lim (Set.Icc a b)
  have hΛ0 : 0 ≤ Λ := supOpNormOn_nonneg_of_le hab hL_lim_le
  choose N hN1 hN_bound using fun l : Fin (k + 1) ↦ exists_one_le_forall_mem_Icc_zpow_mul_speed_lt
    hM hP hL_cont hΛ0 (by positivity : 0 < ε / (3 * K)) l.1 x
  let Nmax : ℕ := Finset.univ.sup N
  obtain ⟨M₁, hM₁⟩ :=
    Metric.tendsto_atTop.mp hs'_tendsto ((ε / (3 * K)) / (‖x‖ + 1)) (by positivity)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((Nmax : ℝ) * ‖x‖ / (ε / (3 * K)))
  refine eventually_atTop.mpr ⟨max k (max M₁ M₂), fun n hn r hr ↦ ?_⟩
  have hkn : k ≤ n := le_trans (le_max_left _ _) hn
  have hM₁n : M₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hM₂n : M₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hs'0 : 0 ≤ s' n := le_trans (norm_nonneg _) (hs'_bound n r (hR' hr))
  rw [dist_comm, dist_eq_norm]
  have hs'_small : s' n * ‖x‖ < ε / (3 * K) := by
    have h1 := hM₁ n hM₁n; rw [Real.dist_eq, sub_zero, abs_of_nonneg hs'0] at h1
    calc s' n * ‖x‖ ≤ s' n * (‖x‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hs'0
      _ < ((ε / (3 * K)) / (‖x‖ + 1)) * (‖x‖ + 1) := by gcongr
      _ = ε / (3 * K) := div_mul_cancel₀ _ (by positivity)
  have hsMax_small : sMaxBino M L_lim (Set.Icc a b) R' P n k x r N < 2 * (ε / (3 * K)) := by
    rw [sMaxBino_def, Finset.sup'_lt_iff]; intro l _; rw [binoRateTerm_def]
    have hNl_le : (N l : ℝ) ≤ (Nmax : ℝ) := by exact_mod_cast Finset.le_sup (Finset.mem_univ l)
    have hgt : (Nmax : ℝ) * ‖x‖ < (n : ℝ) * (ε / (3 * K)) :=
      (div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hM₂ (by exact_mod_cast hM₂n))
    have h2 : (N l : ℝ) / (n : ℝ) * ‖x‖ < ε / (3 * K) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hn_pos]; nlinarith [norm_nonneg x]
    linarith [hN_bound l r (hR' hr)]
  calc ‖simplexOpSum (M r) (L_seq n r) n k x -
        ((k.factorial : ℝ)⁻¹ • ((P.comp ((L_lim r).comp P)) ^ k)) x‖
      ≤ K * (s' n * ‖x‖ + sMaxBino M L_lim (Set.Icc a b) R' P n k x r N) :=
        hbound k hk n hkn r hr x N hN1
    _ < K * (ε / (3 * K) + 2 * (ε / (3 * K))) := by gcongr
    _ = ε := by field_simp [ne_of_gt hK_pos]; ring

end ZenoWorkhorse

/-! ### Section 4: Generalised binomial formula and quantitative convergence speed -/

section StrongBinomialFormula
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
private theorem norm_exp_tail_le {Q : X →L[ℂ] X} {C : ℝ} (hC0 : 0 ≤ C) (hQ : ‖Q‖ ≤ C)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖NormedSpace.exp Q - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • Q ^ k‖ ≤
      C * Real.exp C / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsumQ : Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • Q ^ k := NormedSpace.expSeries_summable' Q
  have htail : NormedSpace.exp Q - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • Q ^ k =
      ∑' k : ℕ, ((n + 1 + k).factorial : ℝ)⁻¹ • Q ^ (n + 1 + k) := by
    rw [congr_fun (NormedSpace.exp_eq_tsum ℝ) Q, sub_eq_iff_eq_add',
      ← hsumQ.sum_add_tsum_nat_add (n + 1)]; simp_rw [Nat.add_comm (n + 1)]
  rw [htail]
  have hsum_dom : Summable (fun k : ℕ ↦ (C / (n : ℝ)) * (C ^ (n + k) / ((n + k).factorial : ℝ))) :=
    ((Real.summable_pow_div_factorial C).comp_injective (add_right_injective n)).mul_left _
  have hterm : ∀ k : ℕ, ‖((n + 1 + k).factorial : ℝ)⁻¹ • Q ^ (n + 1 + k)‖ ≤
      (C / (n : ℝ)) * (C ^ (n + k) / ((n + k).factorial : ℝ)) := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
    have hpow_eq : n + 1 + k = (n + k) + 1 := by omega
    have hfac : ((n + 1 + k).factorial : ℝ) = ((n + k + 1 : ℕ) : ℝ) * ((n + k).factorial : ℝ) := by
      rw [hpow_eq]; exact_mod_cast Nat.factorial_succ (n + k)
    have hn_le : (n : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + k + 1)
    calc ((n + 1 + k).factorial : ℝ)⁻¹ * ‖Q ^ (n + 1 + k)‖
        ≤ (C * C ^ (n + k)) / (((n + k + 1 : ℕ) : ℝ) * ((n + k).factorial : ℝ)) :=
          le_trans (mul_le_mul_of_nonneg_left (norm_pow_le_pow_of_le hC0 hQ _) (by positivity))
            (le_of_eq (by rw [hfac, hpow_eq, pow_succ']; ring))
      _ ≤ (C * C ^ (n + k)) / ((n : ℝ) * ((n + k).factorial : ℝ)) := by gcongr
      _ = (C / (n : ℝ)) * (C ^ (n + k) / ((n + k).factorial : ℝ)) := by ring
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_dom
  have htail_le_exp :
      ∑' k : ℕ, C ^ (n + k) / ((n + k).factorial : ℝ) ≤ ∑' m : ℕ, C ^ m / (m.factorial : ℝ) := by
    have hsplit := ((Real.summable_pow_div_factorial C).sum_add_tsum_nat_add n).symm
    simp_rw [Nat.add_comm _ n] at hsplit
    linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) ↦
      show 0 ≤ C ^ m / (m.factorial : ℝ) by positivity]
  calc ‖∑' k : ℕ, ((n + 1 + k).factorial : ℝ)⁻¹ • Q ^ (n + 1 + k)‖
      ≤ (C / (n : ℝ)) * ∑' m : ℕ, C ^ m / (m.factorial : ℝ) := le_trans
        (le_trans (norm_tsum_le_tsum_norm hnorm_sum)
          (Summable.tsum_le_tsum hterm hnorm_sum hsum_dom)) (by rw [tsum_mul_left]; gcongr)
    _ = C * Real.exp C / (n : ℝ) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]; simp_rw [smul_eq_mul, div_eq_inv_mul]
        ring
omit [CompleteSpace X] in
private theorem proj_add_sum_Icc_pow_apply {P L : X →L[ℂ] X} (hP : P.comp P = P) (n : ℕ) (x : X) :
    P x + ∑ k ∈ Finset.Icc 1 n, ((k.factorial : ℝ)⁻¹ • ((P.comp (L.comp P)) ^ k)) x =
      (∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • (P.comp (L.comp P)) ^ k) (P x) := by
  have hPPx : P (P x) = P x := DFunLike.congr_fun hP x
  rw [Finset.sum_range_succ', add_apply, sum_apply, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul, one_apply_eq_self, add_comm, ← Finset.Ico_succ_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.add_comm 1 k, smul_apply]; congr 1
  rw [pow_succ, ContinuousLinearMap.mul_def]; simp_rw [ContinuousLinearMap.comp_apply, hPPx]
private theorem norm_proj_add_sum_Icc_sub_effectiveBinomOp_le {P L : X →L[ℂ] X} {C : ℝ}
    (hP_proj : P.comp P = P) (hP_contr : ‖P‖ ≤ 1) (hC0 : 0 ≤ C) (hL : ‖L‖ ≤ C)
    {n : ℕ} (hn : 1 ≤ n) (x : X) :
    ‖P x + ∑ k ∈ Finset.Icc 1 n, ((k.factorial : ℝ)⁻¹ • ((P.comp (L.comp P)) ^ k)) x -
        effectiveBinomOp P L x‖ ≤ (C * Real.exp C / (n : ℝ)) * ‖x‖ := by
  let Q : X →L[ℂ] X := P.comp (L.comp P)
  have hQ : ‖Q‖ ≤ C := le_trans (norm_comp_three_le P L P)
    (by calc ‖P‖ * (‖L‖ * ‖P‖) ≤ 1 * (C * 1) := by gcongr
      _ = C := by ring)
  rw [proj_add_sum_Icc_pow_apply hP_proj n x, effectiveBinomOp_apply, ← sub_apply]
  calc ‖(∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • Q ^ k - NormedSpace.exp Q) (P x)‖
      ≤ ‖NormedSpace.exp Q - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • Q ^ k‖ * ‖P x‖ := by
        simpa only [norm_sub_rev] using
          (∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • Q ^ k - NormedSpace.exp Q).le_opNorm _
    _ ≤ (C * Real.exp C / (n : ℝ)) * (1 * ‖x‖) := mul_le_mul (norm_exp_tail_le hC0 hQ hn)
        (le_trans (P.le_opNorm x) (mul_le_mul_of_nonneg_right hP_contr (norm_nonneg x)))
        (norm_nonneg _) (by positivity)
    _ = (C * Real.exp C / (n : ℝ)) * ‖x‖ := by ring
private theorem norm_genBinomProd_sub_effectiveBinomOp_le_finSup_of_le {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X} {L_seq : ℕ → ℝ → X →L[ℂ] X}
    {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ} {Λ : ℝ} (hM : ∀ r ∈ R', IsContraction (M r))
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) (hR' : R' ⊆ Set.Icc a b)
    (hs'_bound : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hs'_tendsto : Tendsto s' atTop (𝓝 0))
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b))
    (hΛ0 : 0 ≤ Λ) (hΛ_sup : supOpNormOn L_lim (Set.Icc a b) ≤ Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r ∈ R', ∀ x : X, ∀ N : ℕ → ℕ, (∀ l, 1 ≤ N l) →
      ‖genBinomProd (M r) (L_seq n r) n x - effectiveBinomOp P (L_lim r) x‖ ≤
        C * (s' n * ‖x‖ + (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun l : ℕ ↦
          Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x) +
            (N l : ℝ) / (n : ℝ) * ‖x‖) := by
  obtain ⟨C₁, hC₁1, hL_lim_le, _, _, hworkhorse⟩ :=
    zenoWorkhorse_bound_of_le hab hM hP hR' hs'_bound hs'_tendsto hL_cont hΛ0 hΛ_sup
  let C : ℝ := 2 + C₁ * (1 + C₁) * Real.exp C₁ + C₁ * Real.exp C₁
  have hC₁0 : 0 ≤ C₁ := le_trans zero_le_one hC₁1
  have hC_pos_part : 0 ≤ C₁ * (1 + C₁) * Real.exp C₁ + C₁ * Real.exp C₁ := by positivity
  refine ⟨C, by dsimp [C]; linarith, fun n hn r hr x N hN ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hP_proj : P.comp P = P := (comp_eq_of_isStronglyPowerConvergentTo
    (isStronglyPowerConvergentTo_of_isUniformlyStronglyPowerConvergentOn hP hr)).2.2
  have hP_contr : ‖P‖ ≤ 1 := isContraction_of_unif_nonempty hM hP ⟨r, hr⟩
  let Q : X →L[ℂ] X := P.comp ((L_lim r).comp P)
  let fTerm : ℕ → ℝ := fun l ↦
    Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x) +
      (N l : ℝ) / (n : ℝ) * ‖x‖
  set Sfin : ℝ := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fTerm
  have hSfin0 : uniformPowerSpeed M R' P (N 0) x + (N 0 : ℝ) / (n : ℝ) * ‖x‖ ≤ Sfin := by
    simpa only [fTerm, Nat.cast_zero, neg_zero, zpow_zero, pow_zero, one_apply_eq_self, one_mul]
      using Finset.le_sup' (f := fTerm) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  have hSfin_nonneg : 0 ≤ Sfin :=
    le_trans (add_nonneg (uniformPowerSpeed_nonneg hM hP _ _) (by positivity)) hSfin0
  have h1_le_N0 : (1 : ℝ) ≤ (N 0 : ℝ) := by exact_mod_cast hN 0
  have hpiece1 : ‖(M r ^ n) x - P x‖ ≤ 2 * Sfin := by
    have hpow_le := norm_pow_sub_le_uniformPowerSpeed hM hP hr (le_refl n) x
    rw [sub_apply] at hpow_le
    by_cases hN0_le : N 0 ≤ n
    · linarith [uniformPowerSpeed_antitone hM hP x hN0_le,
        show 0 ≤ (N 0 : ℝ) / (n : ℝ) * ‖x‖ by positivity]
    · have h2 : ‖x‖ ≤ (N 0 : ℝ) / (n : ℝ) * ‖x‖ := by
        nth_rw 1 [← one_mul ‖x‖]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
        rw [le_div_iff₀ hn_pos, one_mul]; exact_mod_cast le_of_not_ge hN0_le
      linarith [uniformPowerSpeed_le_two_mul_norm hM hP n x, uniformPowerSpeed_nonneg hM hP (N 0) x]
  have hs'0 : 0 ≤ s' n * ‖x‖ :=
    mul_nonneg (le_trans (norm_nonneg _) (hs'_bound n r (hR' hr))) (norm_nonneg x)
  have hpiece2 : ‖∑ k ∈ Finset.Icc 1 n,
      (simplexOpSum (M r) (L_seq n r) n k x - ((k.factorial : ℝ)⁻¹ • (Q ^ k)) x)‖ ≤
      (C₁ * (1 + C₁) * Real.exp C₁) * (s' n * ‖x‖ + Sfin) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_Icc_mul_pow_div_factorial_pred_le hC₁0 n)
      (add_nonneg hs'0 hSfin_nonneg))
    rw [Finset.sum_mul]; refine norm_sum_le_of_le _ fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    refine le_trans (hworkhorse k hk.1 n hk.2 r hr x (fun l ↦ N l.1) (fun l ↦ hN l.1)) ?_
    gcongr; rw [Finset.sup'_le_iff]; intro l _
    exact Finset.le_sup' (f := fTerm) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ l.2) hk.2)))
  have hpiece3 : ‖P x + ∑ k ∈ Finset.Icc 1 n, ((k.factorial : ℝ)⁻¹ • (Q ^ k)) x -
      effectiveBinomOp P (L_lim r) x‖ ≤ (C₁ * Real.exp C₁) * Sfin := by
    have h1_le_S : 1 / (n : ℝ) * ‖x‖ ≤ Sfin := by
      have : 1 / (n : ℝ) * ‖x‖ ≤ (N 0 : ℝ) / (n : ℝ) * ‖x‖ := by gcongr
      linarith [uniformPowerSpeed_nonneg hM hP (N 0) x]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1_le_S (by positivity))
    simpa [div_eq_mul_inv, mul_assoc] using norm_proj_add_sum_Icc_sub_effectiveBinomOp_le
      hP_proj hP_contr hC₁0 (hL_lim_le r (hR' hr)) hn x
  have hdecomp : genBinomProd (M r) (L_seq n r) n x - effectiveBinomOp P (L_lim r) x =
      ((M r ^ n) x - P x) + ∑ k ∈ Finset.Icc 1 n,
        (simplexOpSum (M r) (L_seq n r) n k x - ((k.factorial : ℝ)⁻¹ • (Q ^ k)) x) +
      (P x + ∑ k ∈ Finset.Icc 1 n, ((k.factorial : ℝ)⁻¹ • (Q ^ k)) x -
        effectiveBinomOp P (L_lim r) x) := by
    rw [genBinomProd_apply_eq_pow_add_sum_simplexOpSum, Finset.sum_sub_distrib]; abel
  have htri := le_trans (hdecomp ▸ norm_add_three_le _ _ _)
    (add_le_add (add_le_add hpiece1 hpiece2) hpiece3)
  dsimp [C]; nlinarith [show 0 ≤ C₁ * Real.exp C₁ by positivity]
/-- Flexible `Λ`-parameterized `ℝ≥0∞` quantitative speed bound for `genBinomProd`. -/
theorem norm_genBinomProd_sub_effectiveBinomOp_le_ennreal_of_le {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X} {L_seq : ℕ → ℝ → X →L[ℂ] X}
    {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ} {Λ : ℝ} (hM : ∀ r ∈ R', IsContraction (M r))
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) (hR' : R' ⊆ Set.Icc a b)
    (hs'_bound : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hs'_tendsto : Tendsto s' atTop (𝓝 0))
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b))
    (hΛ0 : 0 ≤ Λ) (hΛ_sup : supOpNormOn L_lim (Set.Icc a b) ≤ Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r ∈ R', ∀ x : X, ∀ N : ℕ → ℕ, (∀ l, 1 ≤ N l) →
      ENNReal.ofReal ‖genBinomProd (M r) (L_seq n r) n x - effectiveBinomOp P (L_lim r) x‖ ≤
        ENNReal.ofReal C * (ENNReal.ofReal (s' n * ‖x‖) + ⨆ l : ℕ, ENNReal.ofReal
          (Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x) +
            (N l : ℝ) / (n : ℝ) * ‖x‖)) := by
  obtain ⟨C, hC1, hbound⟩ := norm_genBinomProd_sub_effectiveBinomOp_le_finSup_of_le hab hM hP hR'
    hs'_bound hs'_tendsto hL_cont hΛ0 hΛ_sup
  refine ⟨C, hC1, fun n hn r hr x N hN ↦ ?_⟩; have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hs'0 := mul_nonneg (le_trans (norm_nonneg _) (hs'_bound n r (hR' hr))) (norm_nonneg x)
  let fTerm : ℕ → ℝ := fun l ↦
    Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x) +
      (N l : ℝ) / (n : ℝ) * ‖x‖
  set Sfin : ℝ := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fTerm
  have hSfin_nonneg : 0 ≤ Sfin := by
    have hspd := uniformPowerSpeed_nonneg hM hP (N 0) (((L_lim r * P) ^ 0) x)
    exact le_trans (by dsimp [fTerm]; positivity)
      (Finset.le_sup' (f := fTerm) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  have hfin_le_iSup : ENNReal.ofReal Sfin ≤ ⨆ l : ℕ, ENNReal.ofReal (fTerm l) := by
    rcases Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one fTerm with ⟨l₀, _, hl₀⟩
    change ENNReal.ofReal ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fTerm) ≤ _
    rw [hl₀]; exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal (fTerm m)) l₀
  calc ENNReal.ofReal ‖genBinomProd (M r) (L_seq n r) n x - effectiveBinomOp P (L_lim r) x‖
      ≤ ENNReal.ofReal C * (ENNReal.ofReal (s' n * ‖x‖) + ENNReal.ofReal Sfin) := by
        rw [← ENNReal.ofReal_add hs'0 hSfin_nonneg, ← ENNReal.ofReal_mul hC0]
        exact ENNReal.ofReal_le_ofReal (hbound n hn r hr x N hN)
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (s' n * ‖x‖) + ⨆ l : ℕ, ENNReal.ofReal (fTerm l)) := by
        gcongr
/-- `ℝ≥0∞` quantitative speed bound for `genBinomProd` for all `N : ℕ → ℕ` with `∀ l, 1 ≤ N l`. -/
theorem norm_genBinomProd_sub_effectiveBinomOp_le_ennreal {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X} {L_seq : ℕ → ℝ → X →L[ℂ] X}
    {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ} (hM : ∀ r ∈ R', IsContraction (M r))
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) (hR' : R' ⊆ Set.Icc a b)
    (hs'_bound : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hs'_tendsto : Tendsto s' atTop (𝓝 0))
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r ∈ R', ∀ x : X, ∀ N : ℕ → ℕ, (∀ l, 1 ≤ N l) →
      ENNReal.ofReal ‖genBinomProd (M r) (L_seq n r) n x - effectiveBinomOp P (L_lim r) x‖ ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (s' n * ‖x‖) + sSupBinoENNReal M L_lim (Set.Icc a b) R' P n x r N) := by
  obtain ⟨C₀, _, hL_lim_le, _⟩ := exists_norm_le_on_compact hab hs'_bound hs'_tendsto hL_cont
  obtain ⟨C, hC1, hbound⟩ := norm_genBinomProd_sub_effectiveBinomOp_le_ennreal_of_le hab hM hP hR'
    hs'_bound hs'_tendsto hL_cont (supOpNormOn_nonneg_of_le hab hL_lim_le) le_rfl
  exact ⟨C, hC1, fun n hn r hr x N hN ↦ by
    simpa only [sSupBinoENNReal_def, binoRateTerm_def] using hbound n hn r hr x N hN⟩
/-- Flexible `Λ`-parameterized real quantitative speed bound for bounded `N : ℕ → ℕ`. -/
theorem norm_genBinomProd_sub_effectiveBinomOp_le_of_le {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X} {L_seq : ℕ → ℝ → X →L[ℂ] X}
    {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ} {Λ : ℝ} (hM : ∀ r ∈ R', IsContraction (M r))
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) (hR' : R' ⊆ Set.Icc a b)
    (hs'_bound : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hs'_tendsto : Tendsto s' atTop (𝓝 0))
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b))
    (hΛ0 : 0 ≤ Λ) (hΛ_sup : supOpNormOn L_lim (Set.Icc a b) ≤ Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r ∈ R', ∀ x : X,
      ∀ N : ℕ → ℕ, (∀ l, 1 ≤ N l) → BddAbove (Set.range N) →
        ‖genBinomProd (M r) (L_seq n r) n x - effectiveBinomOp P (L_lim r) x‖ ≤
          C * (s' n * ‖x‖ + sSup (Set.range fun l : ℕ ↦
            Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x) +
              (N l : ℝ) / (n : ℝ) * ‖x‖)) := by
  obtain ⟨C₀, _, hL_lim_le, _⟩ := exists_norm_le_on_compact hab hs'_bound hs'_tendsto hL_cont
  obtain ⟨C, hC1, hbound⟩ := norm_genBinomProd_sub_effectiveBinomOp_le_finSup_of_le hab hM hP hR'
    hs'_bound hs'_tendsto hL_cont hΛ0 hΛ_sup
  refine ⟨C, hC1, fun n hn r hr x N hN ⟨M_N, hM_N⟩ ↦ ?_⟩
  have hP_contr : ‖P‖ ≤ 1 := isContraction_of_unif_nonempty hM hP ⟨r, hr⟩
  have hL_r_le_Λ : ‖L_lim r‖ ≤ Λ := le_trans (by
    rw [supOpNormOn_def]
    exact le_csSup ⟨C₀, fun _ ⟨s, hs, h⟩ ↦ h ▸ hL_lim_le s hs⟩ ⟨r, hR' hr, rfl⟩) hΛ_sup
  have hbnd : BddAbove (Set.range fun l : ℕ ↦
      Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x) +
        (N l : ℝ) / (n : ℝ) * ‖x‖) := by
    refine ⟨2 * ‖x‖ + (M_N : ℝ) / (n : ℝ) * ‖x‖, ?_⟩; rintro _ ⟨l, rfl⟩
    have hNl_le : (N l : ℝ) ≤ (M_N : ℝ) := by exact_mod_cast hM_N ⟨l, rfl⟩
    have h2 : (N l : ℝ) / (n : ℝ) * ‖x‖ ≤ (M_N : ℝ) / (n : ℝ) * ‖x‖ := by gcongr
    have h1 : Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x) ≤
        2 * ‖x‖ := by
      calc Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x)
          ≤ 2 * ((Λ ^ (-(l : ℤ)) * Λ ^ l) * ‖x‖) := le_trans (mul_le_mul_of_nonneg_left
            (uniformPowerSpeed_apply_pow_le hM hP hP_contr hΛ0 hL_r_le_Λ (N l) l x)
            (zpow_nonneg hΛ0 _)) (le_of_eq (by ring))
        _ ≤ 2 * (1 * ‖x‖) := by
            gcongr; by_cases hΛ : Λ = 0
            · cases l <;> simp [hΛ]
            · rw [zpow_neg, zpow_natCast, inv_mul_cancel₀
                (ne_of_gt (pow_pos (lt_of_le_of_ne hΛ0 (Ne.symm hΛ)) l))]
        _ = 2 * ‖x‖ := by ring
    linarith
  refine le_trans (hbound n hn r hr x N hN) ?_
  gcongr; rw [Finset.sup'_le_iff]; exact fun l _ ↦ le_csSup hbnd ⟨l, rfl⟩
/-- Real quantitative speed bound for `genBinomProd` for bounded `N : ℕ → ℕ` with `∀ l, 1 ≤ N l`. -/
theorem norm_genBinomProd_sub_effectiveBinomOp_le {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X} {L_seq : ℕ → ℝ → X →L[ℂ] X}
    {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ} (hM : ∀ r ∈ R', IsContraction (M r))
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) (hR' : R' ⊆ Set.Icc a b)
    (hs'_bound : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hs'_tendsto : Tendsto s' atTop (𝓝 0))
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r ∈ R', ∀ x : X,
      ∀ N : ℕ → ℕ, (∀ l, 1 ≤ N l) → BddAbove (Set.range N) →
        ‖genBinomProd (M r) (L_seq n r) n x - effectiveBinomOp P (L_lim r) x‖ ≤
          C * (s' n * ‖x‖ + sSupBino M L_lim (Set.Icc a b) R' P n x r N) := by
  obtain ⟨C₀, _, hL_lim_le, _⟩ := exists_norm_le_on_compact hab hs'_bound hs'_tendsto hL_cont
  obtain ⟨C, hC1, hbound⟩ := norm_genBinomProd_sub_effectiveBinomOp_le_of_le hab hM hP hR'
    hs'_bound hs'_tendsto hL_cont (supOpNormOn_nonneg_of_le hab hL_lim_le) le_rfl
  exact ⟨C, hC1, fun n hn r hr x N hN hNbdd ↦ by
    simpa only [sSupBino_def, binoRateTerm_def] using hbound n hn r hr x N hN hNbdd⟩
/-- Uniform-in-`R'` strong convergence `(M r + n⁻¹ • L_seq n r)^n x → exp(P L_lim r P) P x`. -/
theorem tendstoUniformlyOn_genBinomProd {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → X →L[ℂ] X} {R' : Set ℝ} {P : X →L[ℂ] X} {L_seq : ℕ → ℝ → X →L[ℂ] X}
    {L_lim : ℝ → X →L[ℂ] X} {s' : ℕ → ℝ} (hM : ∀ r ∈ R', IsContraction (M r))
    (hP : IsUniformlyStronglyPowerConvergentOn M R' P) (hR' : R' ⊆ Set.Icc a b)
    (hs'_bound : ∀ n : ℕ, ∀ r ∈ Set.Icc a b, ‖L_seq n r - L_lim r‖ ≤ s' n)
    (hs'_tendsto : Tendsto s' atTop (𝓝 0))
    (hL_cont : ∀ x : X, ContinuousOn (fun r ↦ L_lim r x) (Set.Icc a b)) (x : X) :
    TendstoUniformlyOn (fun (n : ℕ) (r : ℝ) ↦ genBinomProd (M r) (L_seq n r) n x)
      (fun r ↦ effectiveBinomOp P (L_lim r) x) atTop R' := by
  by_cases hR'_emp : R' = ∅
  · subst hR'_emp; exact tendstoUniformlyOn_empty
  obtain ⟨C₀, hC₀1, hL_lim_le, _⟩ := exists_norm_le_on_compact hab hs'_bound hs'_tendsto hL_cont
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  have hP_contr := isContraction_of_unif_nonempty hM hP (Set.nonempty_iff_ne_empty.mpr hR'_emp)
  let Λ : ℝ := 2 * C₀; have hΛ0 : 0 ≤ Λ := by dsimp [Λ]; positivity
  have hΛ_sup : supOpNormOn L_lim (Set.Icc a b) ≤ Λ := by
    rw [supOpNormOn_def]; refine csSup_le ((Set.nonempty_Icc.mpr hab).image _) ?_
    rintro _ ⟨s, hs, rfl⟩; dsimp [Λ]; linarith [hL_lim_le s hs]
  obtain ⟨C, hC1, hbound⟩ := norm_genBinomProd_sub_effectiveBinomOp_le_finSup_of_le hab hM hP hR'
    hs'_bound hs'_tendsto hL_cont hΛ0 hΛ_sup
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hdecay : Tendsto (fun l : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ l * ‖x‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const ‖x‖).const_mul 2
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp hdecay (ε / (4 * C)) (by positivity)
  choose m hm1 hm_bound using fun j : Fin L₀ ↦ exists_one_le_forall_mem_Icc_zpow_mul_speed_lt
    hM hP hL_cont hΛ0 (by positivity : 0 < ε / (4 * C)) j.1 x
  let N : ℕ → ℕ := fun l ↦ if h : l < L₀ then m ⟨l, h⟩ else 1
  let Nmax : ℕ := 1 + Finset.univ.sup m
  have hN1 : ∀ l, 1 ≤ N l := fun l ↦ by dsimp [N]; split_ifs with h; exacts [hm1 ⟨l, h⟩, le_rfl]
  have hN_le : ∀ l : ℕ, N l ≤ Nmax := fun l ↦ by
    dsimp [N, Nmax]; split_ifs with h
    · exact le_add_of_le_right (Finset.le_sup (Finset.mem_univ (⟨l, h⟩ : Fin L₀)))
    · exact Nat.le_add_right 1 _
  obtain ⟨M₁, hM₁⟩ :=
    Metric.tendsto_atTop.mp hs'_tendsto ((ε / (2 * C)) / (‖x‖ + 1)) (by positivity)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((Nmax : ℝ) * ‖x‖ / (ε / (4 * C)))
  refine eventually_atTop.mpr ⟨max 1 (max M₁ M₂), fun n hn r hr ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn; rw [dist_comm, dist_eq_norm]
  have hM₁n : M₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hM₂n : M₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hs'0 : 0 ≤ s' n := le_trans (norm_nonneg _) (hs'_bound n r (hR' hr))
  have hs'_small : s' n * ‖x‖ < ε / (2 * C) := by
    have h1 := hM₁ n hM₁n; rw [Real.dist_eq, sub_zero, abs_of_nonneg hs'0] at h1
    calc s' n * ‖x‖ ≤ s' n * (‖x‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hs'0
      _ < ((ε / (2 * C)) / (‖x‖ + 1)) * (‖x‖ + 1) := by gcongr
      _ = ε / (2 * C) := div_mul_cancel₀ _ (by positivity)
  have hSfin_small : ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun l : ℕ ↦
      Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x) +
        (N l : ℝ) / (n : ℝ) * ‖x‖) < ε / (2 * C) := by
    rw [Finset.sup'_lt_iff]; intro l _
    have hNl_le : (N l : ℝ) ≤ (Nmax : ℝ) := by exact_mod_cast hN_le l
    have hgt : (Nmax : ℝ) * ‖x‖ < (n : ℝ) * (ε / (4 * C)) :=
      (div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hM₂ (by exact_mod_cast hM₂n))
    have h2 : (N l : ℝ) / (n : ℝ) * ‖x‖ < ε / (4 * C) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hn_pos]; nlinarith [norm_nonneg x]
    have h1 : Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x) <
        ε / (4 * C) := by
      by_cases hl : l < L₀
      · rw [show N l = m ⟨l, hl⟩ by simp [N, hl]]; exact hm_bound ⟨l, hl⟩ r (hR' hr)
      · rw [show N l = 1 by simp [N, hl]]; have hdec := hL₀ l (le_of_not_gt hl)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdec
        refine lt_of_le_of_lt ?_ hdec
        calc Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P 1 (((L_lim r * P) ^ l) x)
            ≤ (2 * C₀) ^ (-(l : ℤ)) * (2 * (C₀ ^ l * ‖x‖)) := mul_le_mul_of_nonneg_left
              (uniformPowerSpeed_apply_pow_le hM hP hP_contr (le_of_lt hC₀_pos)
                (hL_lim_le r (hR' hr)) 1 l x) (zpow_nonneg hΛ0 _)
          _ = 2 * ((1 / 2 : ℝ) ^ l * ‖x‖) := by
              rw [zpow_neg, zpow_natCast, mul_pow, mul_inv, one_div, inv_pow]
              field_simp [ne_of_gt (pow_pos hC₀_pos l)]
    linarith [show ε / (4 * C) + ε / (4 * C) = ε / (2 * C) by ring]
  calc ‖genBinomProd (M r) (L_seq n r) n x - effectiveBinomOp P (L_lim r) x‖
      ≤ C * (s' n * ‖x‖ + (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun l : ℕ ↦
          Λ ^ (-(l : ℤ)) * uniformPowerSpeed M R' P (N l) (((L_lim r * P) ^ l) x) +
            (N l : ℝ) / (n : ℝ) * ‖x‖) := hbound n hn1 r hr x N hN1
    _ < C * (ε / (2 * C) + ε / (2 * C)) := by gcongr
    _ = ε := by field_simp [ne_of_gt hC_pos]; ring
end StrongBinomialFormula
end Papers.arxiv_2409_06469
