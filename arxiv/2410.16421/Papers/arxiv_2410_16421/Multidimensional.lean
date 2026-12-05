/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.SubexponentialWeight
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Papers.arxiv_2410_16421.Decomposition
public import Papers.arxiv_2410_16421.ScalarBigO
public import Papers.arxiv_2410_16421.ScalarExact
public import Papers.arxiv_2410_16421.ScalarNullSet
public import Papers.arxiv_2410_16421.VectorReps

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Dimensional Weighted $L_\infty$ Characterisations

Weighted $L_\infty$ big-$O$, little-$o$, and exact $\limsup \in (0, \infty)$ characterisations for
Hurwitz-stable finite-dimensional linear ODEs $x'(t) = A x(t) + F(t)$ on $[0, \infty)$ under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16421».isBigO_euclidean_iff_coord`,
  `Papers.«arxiv-2410.16421».isLittleO_euclidean_iff_coord`,
  `Papers.«arxiv-2410.16421».hasExactLimsup_norm_div_iff`.
- `Papers.«arxiv-2410.16421».multid_bigO`, `Papers.«arxiv-2410.16421».multid_bigO_sol_iff`,
  `Papers.«arxiv-2410.16421».multid_subexponential_bigO`,
  `Papers.«arxiv-2410.16421».multid_subexponential_bigO_sol_iff`.
- `Papers.«arxiv-2410.16421».multid_littleO`, `Papers.«arxiv-2410.16421».multid_littleO_sol_iff`,
  `Papers.«arxiv-2410.16421».multid_subexponential_littleO`,
  `Papers.«arxiv-2410.16421».multid_subexponential_littleO_sol_iff`.
- `Papers.«arxiv-2410.16421».finite_dim_rate_exact`,
  `Papers.«arxiv-2410.16421».finite_dim_rate_exact_sol_iff`,
  `Papers.«arxiv-2410.16421».finite_dim_rate_exact_norm_iff`,
  `Papers.«arxiv-2410.16421».finite_dim_subexponential_exact`,
  `Papers.«arxiv-2410.16421».finite_dim_subexponential_exact_sol_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- `\label{thm.multidbigO}`: `multid_bigO`, `multid_bigO_iff`, `multid_bigO_forall_iff`,
  `multid_bigO_sol_iff` (generalized by omitting continuity of $\gamma$), plus subexponential
  companions `multid_subexponential_bigO` and `multid_subexponential_bigO_sol_iff`.
- `\label{thm.littleomultidimensional}`: `multid_littleO`, `multid_littleO_iff`,
  `multid_littleO_forall_iff`, `multid_littleO_sol_iff` (generalized by omitting continuity of
  $\gamma$), plus subexponential companions `multid_subexponential_littleO` and
  `multid_subexponential_littleO_sol_iff`.
- `\label{thm.finitedimerateexact}`: `finite_dim_rate_exact`, `finite_dim_rate_exact_iff`,
  `finite_dim_rate_exact_sol_iff`, `finite_dim_rate_exact_norm_iff` (generalized by omitting
  continuity of $\gamma$).
- `\label{lemma.fthetaxsubexponentialexact}`: `finite_dim_subexponential_exact`,
  `finite_dim_subexponential_exact_iff`, `finite_dim_subexponential_exact_sol_iff`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2410_16421

/-! ### 1. Euclidean Coordinate Bridges and Hurwitz Solution Reductions -/

/-- A function into $\mathbb{R}^d$ is $O(\gamma)$ if and only if each coordinate is $O(\gamma)$. -/
lemma isBigO_euclidean_iff_coord {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → ℝ} :
    (g =O[atTop] γ) ↔ ∀ i : Fin d, (fun t ↦ (g t).ofLp i) =O[atTop] γ := by
  refine ⟨fun hgO i ↦ ?_, fun hcoord ↦ ?_⟩
  · obtain ⟨c, hev⟩ := Asymptotics.isBigO_iff.mp hgO
    exact Asymptotics.isBigO_iff.mpr ⟨c, hev.mono fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact (coord_abs_le_norm_euclidean (g t) i).trans ht⟩
  · choose c hc using fun i ↦ Asymptotics.isBigO_iff.mp (hcoord i)
    refine Asymptotics.isBigO_iff.mpr ⟨∑ i : Fin d, c i, (eventually_all.mpr fun i ↦
      (hc i).mono fun t ht ↦ by simpa only [Real.norm_eq_abs] using ht).mono fun t ht ↦ ?_⟩
    exact (norm_euclidean_le_sum_abs (g t)).trans
      ((Finset.sum_le_sum fun i _ ↦ ht i).trans_eq (Finset.sum_mul _ _ _).symm)

/-- A function into $\mathbb{R}^d$ is $o(\gamma)$ if and only if each coordinate is $o(\gamma)$. -/
lemma isLittleO_euclidean_iff_coord {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → ℝ} :
    (g =o[atTop] γ) ↔ ∀ i : Fin d, (fun t ↦ (g t).ofLp i) =o[atTop] γ := by
  refine ⟨fun hgo i ↦ Asymptotics.isLittleO_iff.mpr fun c hc ↦
      (Asymptotics.isLittleO_iff.mp hgo hc).mono fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact (coord_abs_le_norm_euclidean (g t) i).trans ht,
    fun hcoord ↦ Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_⟩
  have hc' : 0 < c / ((d : ℝ) + 1) := by positivity
  refine (eventually_all.mpr fun i ↦ (Asymptotics.isLittleO_iff.mp (hcoord i) hc').mono
    fun t ht ↦ by simpa only [Real.norm_eq_abs] using ht).mono fun t ht ↦ ?_
  have hdiv : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc ‖g t‖ ≤ ∑ i : Fin d, |(g t).ofLp i| := norm_euclidean_le_sum_abs (g t)
    _ ≤ ∑ _i : Fin d, (c / ((d : ℝ) + 1)) * ‖γ t‖ := Finset.sum_le_sum fun i _ ↦ ht i
    _ = ((d : ℝ) / ((d : ℝ) + 1)) * (c * ‖γ t‖) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (c * ‖γ t‖) := mul_le_mul_of_nonneg_right hdiv (mul_nonneg hc.le (norm_nonneg _))
    _ = c * ‖γ t‖ := one_mul _

/-- Equivalence between `g =o[atTop] γ` and `‖g t‖ / γ t → 0` for positive weights `γ`. -/
lemma isLittleO_iff_tendsto_norm_div_zero {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t) :
    (g =o[atTop] γ) ↔ Tendsto (fun t ↦ ‖g t‖ / γ t) atTop (𝓝 0) := by
  rw [Asymptotics.isLittleO_iff, Metric.tendsto_atTop]
  refine ⟨fun ho ε hε ↦ ?_, fun hlim c hc ↦ ?_⟩
  · obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and (ho (half_pos hε)))
    refine ⟨T, fun t ht ↦ ?_⟩
    have hγt := hγ_pos t (hT t ht).1
    have hle := (hT t ht).2
    rw [Real.norm_of_nonneg hγt.le] at hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hγt.le)]
    exact ((div_le_iff₀ hγt).mpr hle).trans_lt (half_lt_self hε)
  · obtain ⟨T, hT⟩ := hlim c hc
    refine (eventually_ge_atTop (max T 0)).mono fun t ht ↦ ?_
    have hγt := hγ_pos t ((le_max_right _ _).trans ht)
    have h0 := hT t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hγt.le)] at h0
    rw [Real.norm_of_nonneg hγt.le]
    exact (div_le_iff₀ hγt).mp h0.le

/-- Exact-$\limsup$ equivalence without continuity hypotheses:
$\limsup_{t \to \infty} \|g(t)\| / \gamma(t) \in (0, \infty)$ holds if and only if
$g = O(\gamma)$ and $\neg(g = o(\gamma))$. -/
lemma hasExactLimsup_norm_div_iff {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t) :
    HasExactLimsup (fun t ↦ ‖g t‖ / γ t) ↔ (g =O[atTop] γ ∧ ¬ g =o[atTop] γ) := by
  have hne : ∀ᶠ t in atTop, γ t ≠ 0 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hγ_pos _ ht).ne'
  have hO_iff : (g =O[atTop] γ) ↔ Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖g t‖ / γ t) := by
    rw [Asymptotics.isBigO_iff_isBoundedUnder_le_div hne]
    refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, ((eventually_ge_atTop (0 : ℝ)).and hM).mono fun t ⟨ht, hm⟩ ↦ ?_⟩,
      fun ⟨M, hM⟩ ↦ ⟨M, ((eventually_ge_atTop (0 : ℝ)).and hM).mono fun t ⟨ht, hm⟩ ↦ ?_⟩⟩
    · simpa only [Real.norm_of_nonneg (hγ_pos t ht).le] using hm
    · simpa only [Real.norm_of_nonneg (hγ_pos t ht).le] using hm
  constructor
  · rintro ⟨hbdd, hpos⟩
    refine ⟨hO_iff.mpr hbdd, fun hgo ↦ ?_⟩
    exact not_tendsto_zero_of_pos_limsup hpos
      ((isLittleO_iff_tendsto_norm_div_zero hγ_pos).mp hgo)
  · rintro ⟨hgO, hnt⟩
    refine hasExactLimsup_of_bdd_not_tendsto_zero
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (norm_nonneg _) (hγ_pos t ht).le)
      (hO_iff.mp hgO) fun htend ↦ hnt ((isLittleO_iff_tendsto_norm_div_zero hγ_pos).mpr htend)

private lemma integral_exp_neg_mul_sub_le_inv {α : ℝ} (hα : 0 < α) (a t : ℝ) :
    ∫ s in a..t, Real.exp (-α * (t - s)) ≤ α⁻¹ := by
  have hcont : Continuous fun s ↦ Real.exp (-α * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hderiv : ∀ s ∈ uIcc a t,
      HasDerivAt (fun r ↦ α⁻¹ * Real.exp (-α * (t - r))) (Real.exp (-α * (t - s))) s :=
    fun s _ ↦ by
      have hd : HasDerivAt (fun r ↦ -α * (t - r)) α s :=
        (((hasDerivAt_const s t).fun_sub (hasDerivAt_id s)).const_mul (-α)).congr_deriv (by ring)
      exact (hd.exp.const_mul α⁻¹).congr_deriv (by field_simp [hα.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a t)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  linarith [show 0 ≤ α⁻¹ * Real.exp (-α * (t - a)) by positivity]

private lemma tendsto_integral_exp_mul_sub_div_of_nondec {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {γ : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0)) (hγ : IsNondecWeight γ)
    {α : ℝ} (hα : 0 < α) (hg : Tendsto (fun t ↦ ‖g t‖ / γ t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖) / γ t)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg (ε * α / 2) (by positivity)
  let T : ℝ := max T₀ 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have hTT₀ : T₀ ≤ T := le_max_left _ _
  let C₀ : ℝ := ∫ s in (0 : ℝ)..T, Real.exp (α * s) * ‖g s‖
  have hhead : Tendsto (fun t ↦ Real.exp (-α * t) * (|C₀| / γ 0)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, zero_mul] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).mul_const (|C₀| / γ 0)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hhead (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := hT0.trans htT
  have hγt : 0 < γ t := hγ.pos ht0
  have hcont_exp : Continuous fun s : ℝ ↦ Real.exp (-α * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_all : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * ‖g s‖) volume 0 t :=
    ((hcont_exp.continuousOn.mul hg_cont.norm).mono fun _ (h : _ ∈ uIcc 0 t) ↦
      (uIcc_of_le ht0 ▸ h).1).intervalIntegrable
  have h1 := hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hT0 htT))
  have h2 := hint_all.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hT0 htT) right_mem_uIcc)
  have hsplit : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ =
      Real.exp (-α * t) * C₀ + ∫ s in T..t, Real.exp (-α * (t - s)) * ‖g s‖ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    congr 1
    simp_rw [show ∀ s, Real.exp (-α * (t - s)) * ‖g s‖ =
        Real.exp (-α * t) * (Real.exp (α * s) * ‖g s‖) from fun s ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring, intervalIntegral.integral_const_mul]
    rfl
  have hhead_lt : |Real.exp (-α * t) * C₀| / γ t < ε / 2 := by
    have h0 := hT₁ t htT₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (abs_nonneg _) hγ.pos_zero.le))] at h0
    have hle : |Real.exp (-α * t) * C₀| / γ t ≤ Real.exp (-α * t) * (|C₀| / γ 0) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg _) hγ.pos_zero (hγ.zero_le ht0))
        (Real.exp_pos _).le
    exact hle.trans_lt h0
  have htail_le : |∫ s in T..t, Real.exp (-α * (t - s)) * ‖g s‖| / γ t ≤ ε / 2 := by
    have hbound : |∫ s in T..t, Real.exp (-α * (t - s)) * ‖g s‖| ≤
        ((ε * α / 2) * γ t) * ∫ s in T..t, Real.exp (-α * (t - s)) := by
      calc |∫ s in T..t, Real.exp (-α * (t - s)) * ‖g s‖|
        _ ≤ ∫ s in T..t, |Real.exp (-α * (t - s)) * ‖g s‖| :=
            intervalIntegral.abs_integral_le_integral_abs htT
        _ ≤ ∫ s in T..t, ((ε * α / 2) * γ t) * Real.exp (-α * (t - s)) :=
            intervalIntegral.integral_mono_on htT h2.abs
              ((hcont_exp.intervalIntegrable T t).const_mul _) fun s hs ↦ by
                have hs0 : 0 ≤ s := hT0.trans hs.1
                have hγs : 0 < γ s := hγ.pos hs0
                have hgs := hT₀ s (hTT₀.trans hs.1)
                rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hγs,
                  abs_of_nonneg (norm_nonneg _), div_lt_iff₀ hγs] at hgs
                rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (norm_nonneg _)]
                calc Real.exp (-α * (t - s)) * ‖g s‖
                  _ ≤ Real.exp (-α * (t - s)) * ((ε * α / 2) * γ s) :=
                      mul_le_mul_of_nonneg_left hgs.le (Real.exp_pos _).le
                  _ ≤ Real.exp (-α * (t - s)) * ((ε * α / 2) * γ t) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (hγ.mono hs0 ht0 hs.2) (by positivity))
                        (Real.exp_pos _).le
                  _ = ((ε * α / 2) * γ t) * Real.exp (-α * (t - s)) := by ring
        _ = ((ε * α / 2) * γ t) * ∫ s in T..t, Real.exp (-α * (t - s)) :=
            intervalIntegral.integral_const_mul _ _
    have hint_le : ((ε * α / 2) * γ t) * ∫ s in T..t, Real.exp (-α * (t - s)) ≤ (ε / 2) * γ t :=
      (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sub_le_inv hα T t) (by positivity)).trans_eq
        (by field_simp [hα.ne'])
    exact (div_le_iff₀ hγt).mpr (hbound.trans hint_le)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hγt, hsplit]
  exact ((div_le_div_of_nonneg_right (abs_add_le _ _) hγt.le).trans_eq (add_div _ _ _)).trans_lt
    (by linarith [hhead_lt, htail_le])

private lemma norm_integral_exp_clm_le {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hΦ : Continuous Φ)
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (hu : ContinuousOn u (Ici 0)) {K r t : ℝ} (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hbd : ∀ τ ≥ 0, ‖Φ τ‖ ≤ K * Real.exp (r * τ)) :
    ‖∫ s in (0 : ℝ)..t, Φ (t - s) (L (u s))‖ ≤
      (K * ‖L‖) * ∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * ‖u s‖ := by
  have hΦc : ContinuousOn (fun s ↦ Φ (t - s)) (Ici 0) :=
    (hΦ.comp (continuous_const.sub continuous_id)).continuousOn
  have hexp_c : ContinuousOn (fun s ↦ Real.exp (r * (t - s))) (Ici 0) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  calc ‖∫ s in (0 : ℝ)..t, Φ (t - s) (L (u s))‖
    _ ≤ ∫ s in (0 : ℝ)..t, ‖Φ (t - s) (L (u s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, (K * ‖L‖) * (Real.exp (r * (t - s)) * ‖u s‖) :=
        intervalIntegral.integral_mono_on ht
          (intervalIntegrable_of_continuousOn_Ici
            (hΦc.clm_apply (L.continuous.comp_continuousOn hu)) le_rfl ht).norm
          ((intervalIntegrable_of_continuousOn_Ici
            (hexp_c.mul hu.norm) le_rfl ht).const_mul (K * ‖L‖))
          fun s hs ↦ ((ContinuousLinearMap.le_opNorm (Φ (t - s)) (L (u s))).trans (mul_le_mul
            (hbd (t - s) (sub_nonneg.mpr hs.2)) (ContinuousLinearMap.le_opNorm L (u s))
            (norm_nonneg _) (by positivity))).trans_eq (by ring)
    _ = (K * ‖L‖) * ∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * ‖u s‖ :=
        intervalIntegral.integral_const_mul _ _

private lemma norm_y_le_of_rep_x {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {t : ℝ} (ht : 0 ≤ t) :
    let opI := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    ‖y t‖ ≤ ‖x t‖ + Real.exp (-t) * ‖x 0‖ +
      ‖opI + opB‖ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖ := by
  intro opI opB
  have hΦ : Continuous fun τ : ℝ ↦ Real.exp (-τ) • opI :=
    (Real.continuous_exp.comp continuous_neg).smul continuous_const
  have hterm3 := norm_integral_exp_clm_le (L := opI + opB) hΦ hx.continuousOn ht
    zero_le_one fun τ _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      dsimp only [opI]
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul, one_mul]
  dsimp only [opI] at hterm3
  simp only [smul_apply, ContinuousLinearMap.id_apply, neg_one_mul, one_mul] at hterm3
  rw [decomposition_y_rep_x hx hy ht]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact add_le_add le_rfl hterm3

private lemma norm_x_le_of_rep_y_hurwitz {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {K α t : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hexp : ∀ τ ≥ 0, ‖NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ ≤
      K * Real.exp (-α * τ)) :
    let opI := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    ‖x t‖ ≤ ‖y t‖ + K * Real.exp (-α * t) * ‖x 0‖ +
      (K * ‖opI + opB‖) * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖ := by
  intro opI opB
  have hterm3 := norm_integral_exp_clm_le (L := opI + opB)
    (differentiable_exp_smul_const ℝ opB).continuous hy.2.continuousOn ht hK hexp
  have hterm2 : ‖NormedSpace.exp (t • opB) (x 0)‖ ≤ K * Real.exp (-α * t) * ‖x 0‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hexp t ht) (norm_nonneg _))
  rw [decomposition_x_rep_y hx hy ht]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add le_rfl hterm2) hterm3)

private lemma isBigO_hurwitz_iff_unitSol_nondec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    (hy : IsVectorUnitSol F y) {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (x =O[atTop] γ) ↔ (y =O[atTop] γ) := by
  let opI := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hγ0_pos : 0 < γ 0 := hγ.pos_zero
  constructor
  · intro hxO
    obtain ⟨K, hK, hx_bd⟩ := (norm_isBigO_iff_forall_nonneg_of_nondec hx.continuousOn hγ).mp hxO
    refine (norm_isBigO_iff_forall_nonneg_of_nondec hy.2.continuousOn hγ).mpr
      ⟨K + ‖x 0‖ / γ 0 + ‖opI + opB‖ * K, by positivity, fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (-t) ≤ γ t / γ 0 :=
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)).trans
        ((one_le_div hγ0_pos).mpr (hγ.zero_le ht))
    have hcont_exp : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) :=
      Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg)
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖ ≤ K * γ t := by
      calc ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖
        _ ≤ ∫ s in (0 : ℝ)..t, (K * γ t) * Real.exp (-(t - s)) :=
            intervalIntegral.integral_mono_on ht
              (intervalIntegrable_of_continuousOn_Ici
                (hcont_exp.continuousOn.mul hx.continuousOn.norm) le_rfl ht)
              ((hcont_exp.intervalIntegrable 0 t).const_mul _) fun s hs ↦ by
                have hxs := (hx_bd s hs.1).trans
                  (mul_le_mul_of_nonneg_left (hγ.mono hs.1 ht hs.2) hK.le)
                exact (mul_le_mul_of_nonneg_left hxs (Real.exp_pos _).le).trans_eq (by ring)
        _ = (K * γ t) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (K * γ t) * 1 := mul_le_mul_of_nonneg_left
            (by simpa only [neg_one_mul, inv_one] using integral_exp_neg_mul_sub_le_inv one_pos 0 t)
            (mul_nonneg hK.le (hγ.pos ht).le)
        _ = K * γ t := mul_one _
    have hbase := norm_y_le_of_rep_x hx hy ht; dsimp only at hbase
    calc ‖y t‖
      _ ≤ ‖x t‖ + Real.exp (-t) * ‖x 0‖ +
            ‖opI + opB‖ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖ := hbase
      _ ≤ K * γ t + (γ t / γ 0) * ‖x 0‖ + ‖opI + opB‖ * (K * γ t) :=
          add_le_add (add_le_add (hx_bd t ht) (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left hint_le (norm_nonneg _))
      _ = (K + ‖x 0‖ / γ 0 + ‖opI + opB‖ * K) * γ t := by ring
  · intro hyO
    obtain ⟨L, hL, hy_bd⟩ := (norm_isBigO_iff_forall_nonneg_of_nondec hy.2.continuousOn hγ).mp hyO
    obtain ⟨K, α, hK, hα, hexp_bd⟩ := IsHurwitzStable.exists_exp_decay_toEuclideanCLM hA
    refine (norm_isBigO_iff_forall_nonneg_of_nondec hx.continuousOn hγ).mpr
      ⟨L + K * ‖x 0‖ / γ 0 + K * ‖opI + opB‖ * L * α⁻¹, by positivity, fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (-α * t) ≤ γ t / γ 0 :=
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht)).trans
        ((one_le_div hγ0_pos).mpr (hγ.zero_le ht))
    have hcont_exp : Continuous fun s : ℝ ↦ Real.exp (-α * (t - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖ ≤ L * α⁻¹ * γ t := by
      calc ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖
        _ ≤ ∫ s in (0 : ℝ)..t, (L * γ t) * Real.exp (-α * (t - s)) :=
            intervalIntegral.integral_mono_on ht
              (intervalIntegrable_of_continuousOn_Ici
                (hcont_exp.continuousOn.mul hy.2.continuousOn.norm) le_rfl ht)
              ((hcont_exp.intervalIntegrable 0 t).const_mul _) fun s hs ↦ by
                have hys := (hy_bd s hs.1).trans
                  (mul_le_mul_of_nonneg_left (hγ.mono hs.1 ht hs.2) hL.le)
                exact (mul_le_mul_of_nonneg_left hys (Real.exp_pos _).le).trans_eq (by ring)
        _ = (L * γ t) * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (L * γ t) * α⁻¹ := mul_le_mul_of_nonneg_left
            (integral_exp_neg_mul_sub_le_inv hα 0 t) (mul_nonneg hL.le (hγ.pos ht).le)
        _ = L * α⁻¹ * γ t := by ring
    have hbase := norm_x_le_of_rep_y_hurwitz hx hy ht hK.le hexp_bd; dsimp only at hbase
    calc ‖x t‖
      _ ≤ ‖y t‖ + K * Real.exp (-α * t) * ‖x 0‖ +
            (K * ‖opI + opB‖) * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖ := hbase
      _ ≤ L * γ t + K * (γ t / γ 0) * ‖x 0‖ + (K * ‖opI + opB‖) * (L * α⁻¹ * γ t) :=
          add_le_add (add_le_add (hy_bd t ht)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hK.le) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left hint_le (by positivity))
      _ = (L + K * ‖x 0‖ / γ 0 + K * ‖opI + opB‖ * L * α⁻¹) * γ t := by ring

private lemma isBigO_exp_neg_of_subexp {γ : ℝ → ℝ}
    (hγ : Asymptotics.IsFiniteLagSubexponential γ) {α : ℝ} (hα : 0 < α) :
    (fun t ↦ Real.exp (-α * t)) =O[atTop] γ := by
  have hlim : Tendsto (fun t ↦ Real.exp (-α * t) / γ t) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (hγ.tendsto_exp_mul_atTop hα)).congr fun t ↦ by
      dsimp only [Function.comp_apply]
      rw [mul_inv_rev, mul_comm, ← Real.exp_neg, neg_mul, div_eq_mul_inv]
  exact ((isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mpr
    (hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ by
      simp only [Real.norm_of_nonneg (Real.exp_pos _).le]))).isBigO

private lemma isLittleO_exp_neg_of_subexp {γ : ℝ → ℝ}
    (hγ : Asymptotics.IsFiniteLagSubexponential γ) {α : ℝ} (hα : 0 < α) :
    (fun t ↦ Real.exp (-α * t)) =o[atTop] γ := by
  have hlim : Tendsto (fun t ↦ Real.exp (-α * t) / γ t) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (hγ.tendsto_exp_mul_atTop hα)).congr fun t ↦ by
      dsimp only [Function.comp_apply]
      rw [mul_inv_rev, mul_comm, ← Real.exp_neg, neg_mul, div_eq_mul_inv]
  exact (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mpr
    (hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ by
      simp only [Real.norm_of_nonneg (Real.exp_pos _).le]))

private lemma isBigO_hurwitz_iff_unitSol_subexp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    (hy : IsVectorUnitSol F y) {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (x =O[atTop] γ) ↔ (y =O[atTop] γ) := by
  let opI := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  constructor
  · intro hxO
    obtain ⟨K, hK, hx_bd⟩ := (norm_isBigO_iff_forall_nonneg_of_subexp hx.continuousOn hγ).mp hxO
    obtain ⟨C, hC, hconv⟩ := hγ.isBigO_integral_exp_sub one_pos hK.le
      (fun t ht ↦ intervalIntegrable_of_continuousOn_Ici hx.continuousOn.norm le_rfl ht)
      (fun t ht ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hx_bd t ht)
    obtain ⟨c₀, hc₀⟩ := Asymptotics.isBigO_iff.mp (isBigO_exp_neg_of_subexp hγ one_pos)
    refine Asymptotics.isBigO_iff.mpr ⟨K + c₀ * ‖x 0‖ + ‖opI + opB‖ * C,
      ((eventually_ge_atTop (0 : ℝ)).and hc₀).mono fun t ⟨ht, hce⟩ ↦ ?_⟩
    have hexp_le : Real.exp (-t) ≤ c₀ * γ t := by
      simpa only [neg_one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (hγ.pos ht).le] using hce
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖ ≤ C * γ t := by
      have h0 := hconv t ht
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖ :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      simpa only [neg_one_mul, smul_eq_mul, Real.norm_of_nonneg hnn] using h0
    have hbase := norm_y_le_of_rep_x hx hy ht; dsimp only at hbase
    rw [Real.norm_of_nonneg (hγ.pos ht).le]
    calc ‖y t‖
      _ ≤ ‖x t‖ + Real.exp (-t) * ‖x 0‖ +
            ‖opI + opB‖ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖ := hbase
      _ ≤ K * γ t + (c₀ * γ t) * ‖x 0‖ + ‖opI + opB‖ * (C * γ t) :=
          add_le_add (add_le_add (hx_bd t ht) (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left hint_le (norm_nonneg _))
      _ = (K + c₀ * ‖x 0‖ + ‖opI + opB‖ * C) * γ t := by ring
  · intro hyO
    obtain ⟨L, hL, hy_bd⟩ := (norm_isBigO_iff_forall_nonneg_of_subexp hy.2.continuousOn hγ).mp hyO
    obtain ⟨K, α, hK, hα, hexp_bd⟩ := IsHurwitzStable.exists_exp_decay_toEuclideanCLM hA
    obtain ⟨C, hC, hconv⟩ := hγ.isBigO_integral_exp_sub hα hL.le
      (fun t ht ↦ intervalIntegrable_of_continuousOn_Ici hy.2.continuousOn.norm le_rfl ht)
      (fun t ht ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hy_bd t ht)
    obtain ⟨c₀, hc₀⟩ := Asymptotics.isBigO_iff.mp (isBigO_exp_neg_of_subexp hγ hα)
    refine Asymptotics.isBigO_iff.mpr ⟨L + K * c₀ * ‖x 0‖ + K * ‖opI + opB‖ * C,
      ((eventually_ge_atTop (0 : ℝ)).and hc₀).mono fun t ⟨ht, hce⟩ ↦ ?_⟩
    have hexp_le : Real.exp (-α * t) ≤ c₀ * γ t := by
      simpa only [Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (hγ.pos ht).le] using hce
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖ ≤ C * γ t := by
      have h0 := hconv t ht
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖ :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      simpa only [smul_eq_mul, Real.norm_of_nonneg hnn] using h0
    have hbase := norm_x_le_of_rep_y_hurwitz hx hy ht hK.le hexp_bd; dsimp only at hbase
    rw [Real.norm_of_nonneg (hγ.pos ht).le]
    calc ‖x t‖
      _ ≤ ‖y t‖ + K * Real.exp (-α * t) * ‖x 0‖ +
            (K * ‖opI + opB‖) * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖ := hbase
      _ ≤ L * γ t + K * (c₀ * γ t) * ‖x 0‖ + (K * ‖opI + opB‖) * (C * γ t) :=
          add_le_add (add_le_add (hy_bd t ht)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hK.le) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left hint_le (by positivity))
      _ = (L + K * c₀ * ‖x 0‖ + K * ‖opI + opB‖ * C) * γ t := by ring

private lemma isLittleO_hurwitz_iff_unitSol_nondec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    (hy : IsVectorUnitSol F y) {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (x =o[atTop] γ) ↔ (y =o[atTop] γ) := by
  let opI := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hexp_div_zero : ∀ α > 0, Tendsto (fun t ↦ Real.exp (-α * t) / γ t) atTop (𝓝 0) :=
    fun α hα ↦ squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      div_nonneg (Real.exp_pos _).le (hγ.pos ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        div_le_div_of_nonneg_left (Real.exp_pos _).le hγ.pos_zero (hγ.zero_le ht))
      (by simpa only [Function.comp_def, id_eq, zero_div] using
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).div_const (γ 0))
  constructor
  · intro hxo
    have hx_lim := (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mp hxo
    have hconv := tendsto_integral_exp_mul_sub_div_of_nondec hx.continuousOn hγ one_pos hx_lim
    refine (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mpr (squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (norm_nonneg _) (hγ.pos ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) (by
        simpa only [mul_zero, add_zero, neg_one_mul] using
          (hx_lim.add ((hexp_div_zero 1 one_pos).const_mul ‖x 0‖)).add
            (hconv.const_mul ‖opI + opB‖)))
    have hbase := norm_y_le_of_rep_x hx hy ht; dsimp only at hbase
    calc ‖y t‖ / γ t
      _ ≤ (‖x t‖ + Real.exp (-t) * ‖x 0‖ +
            ‖opI + opB‖ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖) / γ t :=
          div_le_div_of_nonneg_right hbase (hγ.pos ht).le
      _ = ‖x t‖ / γ t + ‖x 0‖ * (Real.exp (-t) / γ t) +
            ‖opI + opB‖ * ((∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖) / γ t) := by ring
  · intro hyo
    have hy_lim := (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mp hyo
    obtain ⟨K, α, hK, hα, hexp_bd⟩ := IsHurwitzStable.exists_exp_decay_toEuclideanCLM hA
    have hconv := tendsto_integral_exp_mul_sub_div_of_nondec hy.2.continuousOn hγ hα hy_lim
    refine (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mpr (squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (norm_nonneg _) (hγ.pos ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) (by
        simpa only [mul_zero, add_zero] using
          (hy_lim.add ((hexp_div_zero α hα).const_mul (K * ‖x 0‖))).add
            (hconv.const_mul (K * ‖opI + opB‖))))
    have hbase := norm_x_le_of_rep_y_hurwitz hx hy ht hK.le hexp_bd; dsimp only at hbase
    calc ‖x t‖ / γ t
      _ ≤ (‖y t‖ + K * Real.exp (-α * t) * ‖x 0‖ +
            (K * ‖opI + opB‖) * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖) / γ t :=
          div_le_div_of_nonneg_right hbase (hγ.pos ht).le
      _ = ‖y t‖ / γ t + (K * ‖x 0‖) * (Real.exp (-α * t) / γ t) +
            (K * ‖opI + opB‖) *
              ((∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖) / γ t) := by ring

private lemma isLittleO_hurwitz_iff_unitSol_subexp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    (hy : IsVectorUnitSol F y) {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (x =o[atTop] γ) ↔ (y =o[atTop] γ) := by
  let opI := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hexp_div : ∀ α > 0, Tendsto (fun t ↦ Real.exp (-α * t) / γ t) atTop (𝓝 0) :=
    fun α hα ↦ ((isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mp
      (isLittleO_exp_neg_of_subexp hγ hα)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le])
  constructor
  · intro hxo
    have hx_lim := (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mp hxo
    have hconv0 := hγ.isLittleO_integral_exp_sub one_pos
      (fun t ht ↦ intervalIntegrable_of_continuousOn_Ici hx.continuousOn.norm le_rfl ht)
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hx_lim)
    have hconv : Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖) / γ t)
        atTop (𝓝 0) :=
      hconv0.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖ :=
          intervalIntegral.integral_nonneg ht fun _ _ ↦
            mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
        dsimp only
        rw [← Real.norm_of_nonneg hnn]
        simp only [neg_one_mul, smul_eq_mul])
    refine (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mpr (squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (norm_nonneg _) (hγ.pos ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) (by
        simpa only [mul_zero, add_zero, neg_one_mul] using
          (hx_lim.add ((hexp_div 1 one_pos).const_mul ‖x 0‖)).add
            (hconv.const_mul ‖opI + opB‖)))
    have hbase := norm_y_le_of_rep_x hx hy ht; dsimp only at hbase
    calc ‖y t‖ / γ t
      _ ≤ (‖x t‖ + Real.exp (-t) * ‖x 0‖ +
            ‖opI + opB‖ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖) / γ t :=
          div_le_div_of_nonneg_right hbase (hγ.pos ht).le
      _ = ‖x t‖ / γ t + ‖x 0‖ * (Real.exp (-t) / γ t) +
            ‖opI + opB‖ * ((∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖) / γ t) := by ring
  · intro hyo
    have hy_lim := (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mp hyo
    obtain ⟨K, α, hK, hα, hexp_bd⟩ := IsHurwitzStable.exists_exp_decay_toEuclideanCLM hA
    have hconv0 := hγ.isLittleO_integral_exp_sub hα
      (fun t ht ↦ intervalIntegrable_of_continuousOn_Ici hy.2.continuousOn.norm le_rfl ht)
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hy_lim)
    have hconv : Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖) / γ t)
        atTop (𝓝 0) :=
      hconv0.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖ :=
          intervalIntegral.integral_nonneg ht fun _ _ ↦
            mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
        dsimp only
        rw [← Real.norm_of_nonneg hnn]
        simp only [smul_eq_mul])
    refine (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mpr (squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (norm_nonneg _) (hγ.pos ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) (by
        simpa only [mul_zero, add_zero] using
          (hy_lim.add ((hexp_div α hα).const_mul (K * ‖x 0‖))).add
            (hconv.const_mul (K * ‖opI + opB‖))))
    have hbase := norm_x_le_of_rep_y_hurwitz hx hy ht hK.le hexp_bd; dsimp only at hbase
    calc ‖x t‖ / γ t
      _ ≤ (‖y t‖ + K * Real.exp (-α * t) * ‖x 0‖ +
            (K * ‖opI + opB‖) * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖) / γ t :=
          div_le_div_of_nonneg_right hbase (hγ.pos ht).le
      _ = ‖y t‖ / γ t + (K * ‖x 0‖) * (Real.exp (-α * t) / γ t) +
            (K * ‖opI + opB‖) *
              ((∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖y s‖) / γ t) := by ring

/-! ### 2. Weighted Big-$O$ Characterisations (`thm.multidbigO`) -/

private lemma vector_bigO_tfae_of_unitSol {d : ℕ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hbigO_ex : ∀ i : Fin d,
      (∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
        |movingAvg (fun s ↦ (F s).ofLp i) θ t| ≤ C * γ t) ↔ (fun t ↦ (y t).ofLp i) =O[atTop] γ)
    (hbigO_all : ∀ i : Fin d,
      (∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0,
        |movingAvg (fun s ↦ (F s).ofLp i) θ t| ≤ C * γ t) ↔ (fun t ↦ (y t).ofLp i) =O[atTop] γ)
    (hxy : (x =O[atTop] γ) ↔ (y =O[atTop] γ)) :
    List.TFAE
      [∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t,
       ∀ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t,
       y =O[atTop] γ,
       x =O[atTop] γ] := by
  have hAB : (∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) →
      y =O[atTop] γ := by
    rintro ⟨Δ, hΔ, K, hK, hbd⟩
    refine isBigO_euclidean_iff_coord.mpr fun i ↦ (hbigO_ex i).mp ⟨Δ, hΔ, K, hK, fun θ hθ t ht ↦ ?_⟩
    rw [← movingAvg_coord_euclidean hF ht i]
    exact (coord_abs_le_norm_euclidean (movingAvg F θ t) i).trans (hbd θ hθ t ht)
  have hBA' : (y =O[atTop] γ) →
      ∀ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t := by
    intro hyO Δ hΔ
    choose K hK_pos hK_bd using fun i ↦
      (hbigO_all i).mpr (isBigO_euclidean_iff_coord.mp hyO i) Δ hΔ
    refine ⟨(∑ i : Fin d, K i) + 1,
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hK_pos i).le) one_pos,
      fun θ hθ t ht ↦ ?_⟩
    calc ‖movingAvg F θ t‖ ≤ ∑ i : Fin d, |(movingAvg F θ t).ofLp i| :=
          norm_euclidean_le_sum_abs _
      _ = ∑ i : Fin d, |movingAvg (fun s ↦ (F s).ofLp i) θ t| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [movingAvg_coord_euclidean hF ht i]
      _ ≤ ∑ i : Fin d, K i * γ t := Finset.sum_le_sum fun i _ ↦ hK_bd i θ hθ t ht
      _ ≤ ((∑ i : Fin d, K i) + 1) * γ t := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hγ_pos t ht).le
  have hA'A : (∀ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) →
      ∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t :=
    fun h ↦ ⟨1, one_pos, h 1 one_pos⟩
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun h ↦ hBA' (hAB h),
      List.isChain_cons_cons.mpr ⟨fun h ↦ hAB (hA'A h),
      List.isChain_cons_cons.mpr ⟨hxy.mpr, .singleton _⟩⟩⟩)
    (fun hxO ↦ hA'A (hBA' (hxy.mp hxO)))

/-- Weighted $O(\gamma)$ equivalence for Hurwitz-stable systems $x'(t) = A x(t) + F(t)$ with
positive non-decreasing weights $\gamma$ (without requiring continuity of $\gamma$). -/
theorem multid_bigO {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    List.TFAE
      [∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t,
       ∀ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t,
       y =O[atTop] γ,
       x =O[atTop] γ] :=
  vector_bigO_tfae_of_unitSol hF (fun _ ht ↦ hγ.pos ht)
    (fun i ↦ fthetay_monotone_iff_isBigO (continuousOn_coord_euclidean hF i)
      ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ)
    (fun i ↦ fthetay_monotone_forall_iff_isBigO (continuousOn_coord_euclidean hF i)
      ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ)
    (isBigO_hurwitz_iff_unitSol_nondec hA hx hy hγ)

/-- Existential big-$O$ equivalence `(A) ↔ (C)` from `multid_bigO`. -/
lemma multid_bigO_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ↔
      x =O[atTop] γ :=
  (multid_bigO hF hA hx hy hγ).out 1 4

/-- Universal big-$O$ equivalence `(A') ↔ (C)` from `multid_bigO`. -/
lemma multid_bigO_forall_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∀ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ↔
      x =O[atTop] γ :=
  (multid_bigO hF hA hx hy hγ).out 2 4

/-- Solution-only big-$O$ equivalence `(A) ↔ (C)` eliminating the auxiliary solution `y`. -/
theorem multid_bigO_sol_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ↔
      x =O[atTop] γ := by
  obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  exact multid_bigO_iff hF hA hx hy hγ

/-- Weighted $O(\gamma)$ equivalence for Hurwitz-stable systems with finite-lag subexponential
weights $\gamma$. -/
theorem multid_subexponential_bigO {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    List.TFAE
      [∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t,
       ∀ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t,
       y =O[atTop] γ,
       x =O[atTop] γ] :=
  vector_bigO_tfae_of_unitSol hF (fun _ ht ↦ hγ.pos ht)
    (fun i ↦ fthetay_subexponential_iff_isBigO (continuousOn_coord_euclidean hF i)
      ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ)
    (fun i ↦ fthetay_subexponential_forall_iff_isBigO (continuousOn_coord_euclidean hF i)
      ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ)
    (isBigO_hurwitz_iff_unitSol_subexp hA hx hy hγ)

/-- Solution-only big-$O$ equivalence for finite-lag subexponential weights. -/
theorem multid_subexponential_bigO_sol_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ↔
      x =O[atTop] γ := by
  obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  exact (multid_subexponential_bigO hF hA hx hy hγ).out 1 4

/-! ### 3. Weighted Little-$o$ Characterisations (`thm.littleomultidimensional`) -/

private lemma integral_sub_isLittleO_iff_coord_tendsto {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {γ : ℝ → ℝ} (hF : ContinuousOn F (Ici 0))
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) ↔
      ∀ i : Fin d, Tendsto (fun t ↦ movingAvg (fun s ↦ (F s).ofLp i) θ t / γ t) atTop (𝓝 0) := by
  rw [isLittleO_euclidean_iff_coord]
  refine forall_congr' fun i ↦ ?_
  rw [← tendsto_integral_sub_div_iff_movingAvg]
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).trans ?_
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht h0 ↦ absurd h0 (hγ_pos t ht).ne'
  · refine Filter.tendsto_congr' ((eventually_ge_atTop θ).mono fun t ht ↦ ?_)
    have hint := intervalIntegrable_of_continuousOn_Ici hF (sub_nonneg.mpr ht) (hθ.trans ht)
    have heq := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hint
    change ∫ s in (t - θ)..t, (F s).ofLp i = (∫ s in (t - θ)..t, F s).ofLp i at heq
    dsimp only
    rw [heq]

private lemma vector_littleO_tfae_of_unitSol {d : ℕ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hlittleO_ex : ∀ i : Fin d,
      (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ,
        Tendsto (fun t ↦ movingAvg (fun s ↦ (F s).ofLp i) θ t / γ t) atTop (𝓝 0)) ↔
        (fun t ↦ (y t).ofLp i) =o[atTop] γ)
    (hlittleO_all : ∀ i : Fin d,
      (∀ Δ > 0, ∀ θ ∈ Icc 0 Δ,
        Tendsto (fun t ↦ movingAvg (fun s ↦ (F s).ofLp i) θ t / γ t) atTop (𝓝 0)) ↔
        (fun t ↦ (y t).ofLp i) =o[atTop] γ)
    (hxy : (x =o[atTop] γ) ↔ (y =o[atTop] γ)) :
    List.TFAE
      [∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ,
       ∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ,
       y =o[atTop] γ,
       x =o[atTop] γ] := by
  have hAB : (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) →
      y =o[atTop] γ := by
    rintro ⟨Δ, hΔ, havg⟩
    refine isLittleO_euclidean_iff_coord.mpr fun i ↦ (hlittleO_ex i).mp ⟨Δ, hΔ, fun θ hθ ↦ ?_⟩
    exact (integral_sub_isLittleO_iff_coord_tendsto hF hγ_pos hθ.1).mp (havg θ hθ) i
  have hBA' : (y =o[atTop] γ) →
      ∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ := by
    intro hyo Δ hΔ θ hθ
    refine (integral_sub_isLittleO_iff_coord_tendsto hF hγ_pos hθ.1).mpr fun i ↦ ?_
    exact (hlittleO_all i).mpr (isLittleO_euclidean_iff_coord.mp hyo i) Δ hΔ θ hθ
  have hA'A : (∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) →
      ∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ :=
    fun h ↦ ⟨1, one_pos, h 1 one_pos⟩
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun h ↦ hBA' (hAB h),
      List.isChain_cons_cons.mpr ⟨fun h ↦ hAB (hA'A h),
      List.isChain_cons_cons.mpr ⟨hxy.mpr, .singleton _⟩⟩⟩)
    (fun hxo ↦ hA'A (hBA' (hxy.mp hxo)))

/-- Weighted $o(\gamma)$ equivalence for Hurwitz-stable systems $x'(t) = A x(t) + F(t)$ with
positive non-decreasing weights $\gamma$ (without requiring continuity of $\gamma$). -/
theorem multid_littleO {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    List.TFAE
      [∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ,
       ∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ,
       y =o[atTop] γ,
       x =o[atTop] γ] :=
  vector_littleO_tfae_of_unitSol hF (fun _ ht ↦ hγ.pos ht)
    (fun i ↦ fthetay_monotone_littleO_iff (continuousOn_coord_euclidean hF i)
      ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ)
    (fun i ↦ fthetay_monotone_littleO_forall_iff (continuousOn_coord_euclidean hF i)
      ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ)
    (isLittleO_hurwitz_iff_unitSol_nondec hA hx hy hγ)

/-- Existential little-$o$ equivalence `(A) ↔ (C)` from `multid_littleO`. -/
lemma multid_littleO_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) ↔ x =o[atTop] γ :=
  (multid_littleO hF hA hx hy hγ).out 1 4

/-- Universal little-$o$ equivalence `(A') ↔ (C)` from `multid_littleO`. -/
lemma multid_littleO_forall_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) ↔ x =o[atTop] γ :=
  (multid_littleO hF hA hx hy hγ).out 2 4

/-- Positive-lag little-$o$ equivalence for non-decreasing weights. -/
lemma multid_littleO_forall_pos_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∀ θ > 0, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) ↔ x =o[atTop] γ := by
  obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  refine ⟨fun h ↦ (multid_littleO_iff hF hA hx hy hγ).mp ⟨1, one_pos, fun θ hθ ↦ ?_⟩,
    fun hxo θ hθ ↦ (multid_littleO_forall_iff hF hA hx hy hγ).mpr hxo θ hθ θ ⟨hθ.le, le_rfl⟩⟩
  rcases hθ.1.eq_or_lt with rfl | hpos
  · simpa only [sub_zero, intervalIntegral.integral_same] using
      (Asymptotics.isLittleO_zero γ atTop :
        (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) =o[atTop] γ)
  · exact h θ hpos

/-- Solution-only little-$o$ equivalence `(A) ↔ (C)` eliminating `y`. -/
theorem multid_littleO_sol_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) ↔ x =o[atTop] γ := by
  obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  exact multid_littleO_iff hF hA hx hy hγ

/-- Weighted $o(\gamma)$ equivalence for Hurwitz-stable systems with finite-lag subexponential
weights $\gamma$. -/
theorem multid_subexponential_littleO {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    List.TFAE
      [∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ,
       ∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ,
       y =o[atTop] γ,
       x =o[atTop] γ] :=
  vector_littleO_tfae_of_unitSol hF (fun _ ht ↦ hγ.pos ht)
    (fun i ↦ fthetay_subexponential_littleO_iff (continuousOn_coord_euclidean hF i)
      ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ)
    (fun i ↦ fthetay_subexponential_littleO_forall_iff (continuousOn_coord_euclidean hF i)
      ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ)
    (isLittleO_hurwitz_iff_unitSol_subexp hA hx hy hγ)

/-- Positive-lag little-$o$ equivalence for finite-lag subexponential weights. -/
lemma multid_subexponential_littleO_forall_pos_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∀ θ > 0, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) ↔ x =o[atTop] γ := by
  obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  have h14 : (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) ↔
      x =o[atTop] γ := (multid_subexponential_littleO hF hA hx hy hγ).out 1 4
  have h24 : (∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) ↔
      x =o[atTop] γ := (multid_subexponential_littleO hF hA hx hy hγ).out 2 4
  refine ⟨fun h ↦ h14.mp ⟨1, one_pos, fun θ hθ ↦ ?_⟩,
    fun hxo θ hθ ↦ h24.mpr hxo θ hθ θ ⟨hθ.le, le_rfl⟩⟩
  rcases hθ.1.eq_or_lt with rfl | hpos
  · simpa only [sub_zero, intervalIntegral.integral_same] using
      (Asymptotics.isLittleO_zero γ atTop :
        (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) =o[atTop] γ)
  · exact h θ hpos

/-- Solution-only little-$o$ equivalence for finite-lag subexponential weights. -/
theorem multid_subexponential_littleO_sol_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) ↔ x =o[atTop] γ := by
  obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  exact (multid_subexponential_littleO hF hA hx hy hγ).out 1 4

/-! ### 4. Exact $\limsup$ (`thm.finitedimerateexact`, `lemma.fthetaxsubexponentialexact`) -/

private lemma exact_multid_tfae_of_equivs {d : ℕ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hbigO_vec : (∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ↔
      y =O[atTop] γ)
    (hbigO_vec_all : (∀ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ↔
      y =O[atTop] γ)
    (hcoord_littleO_pos : ∀ i : Fin d, (fun t ↦ (y t).ofLp i) =o[atTop] γ →
      ∀ θ' > 0, Tendsto (fun t ↦ (∫ s in (t - θ')..t, (F s).ofLp i) / γ t) atTop (𝓝 0))
    (hcoord_null : ∀ i : Fin d, HasExactLimsup (fun t ↦ |(y t).ofLp i| / γ t) →
      ∀ Δ > 0,
        (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg (fun s ↦ (F s).ofLp i) θ t| ≤ K * γ t) ∧
        volume {θ ∈ Icc 0 Δ |
          Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, (F s).ofLp i| / γ t) atTop = 0} = 0)
    (hxy_O : (x =O[atTop] γ) ↔ (y =O[atTop] γ))
    (hxy_o : (x =o[atTop] γ) ↔ (y =o[atTop] γ)) :
    List.TFAE
      [∃ Δ > 0, ∃ K > 0,
         (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
         ∃ i : Fin d, ∃ θ' > 0,
           0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop,
       ∀ Δ > 0, ∃ K > 0,
         (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
         ∃ i : Fin d, ∃ θ' ∈ Ioc 0 Δ,
           0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop,
       ∀ Δ > 0, ∃ K > 0,
         (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
         ∃ i : Fin d, volume {θ ∈ Icc 0 Δ |
           Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, (F s).ofLp i| / γ t) atTop = 0} = 0,
       HasExactLimsup (fun t ↦ ‖y t‖ / γ t),
       HasExactLimsup (fun t ↦ ‖x t‖ / γ t)] := by
  have hAB : (∃ Δ > 0, ∃ K > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        ∃ i : Fin d, ∃ θ' > 0,
          0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop) →
      HasExactLimsup (fun t ↦ ‖y t‖ / γ t) := by
    rintro ⟨Δ, hΔ, K, hK, hbd, i, θ', hθ', hpos⟩
    have hyO : y =O[atTop] γ := hbigO_vec.mp ⟨Δ, hΔ, K, hK, hbd⟩
    refine (hasExactLimsup_norm_div_iff hγ_pos).mpr ⟨hyO, fun hyo ↦ ?_⟩
    have hlim0 := (hcoord_littleO_pos i (isLittleO_euclidean_iff_coord.mp hyo i) θ' hθ').abs
    rw [abs_zero] at hlim0
    have hlim : Tendsto (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop (𝓝 0) :=
      hlim0.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only [Function.comp_apply]
        rw [abs_div, abs_of_pos (hγ_pos t ht)])
    rw [hlim.limsup_eq] at hpos
    exact lt_irrefl 0 hpos
  have hBC : HasExactLimsup (fun t ↦ ‖y t‖ / γ t) → HasExactLimsup (fun t ↦ ‖x t‖ / γ t) := by
    intro hy_ex
    obtain ⟨hyO, hy_nt⟩ := (hasExactLimsup_norm_div_iff hγ_pos).mp hy_ex
    exact (hasExactLimsup_norm_div_iff hγ_pos).mpr ⟨hxy_O.mpr hyO, fun hxo ↦ hy_nt (hxy_o.mp hxo)⟩
  have hCA'' : HasExactLimsup (fun t ↦ ‖x t‖ / γ t) →
      ∀ Δ > 0, ∃ K > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        ∃ i : Fin d, volume {θ ∈ Icc 0 Δ |
          Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, (F s).ofLp i| / γ t) atTop = 0} = 0 := by
    intro hx_ex Δ hΔ
    obtain ⟨hxO, hx_nt⟩ := (hasExactLimsup_norm_div_iff hγ_pos).mp hx_ex
    have hyO : y =O[atTop] γ := hxy_O.mp hxO
    have hy_nt : ¬ y =o[atTop] γ := fun hyo ↦ hx_nt (hxy_o.mpr hyo)
    obtain ⟨K, hK, hbd⟩ := hbigO_vec_all.mpr hyO Δ hΔ
    have hex_i : ∃ i : Fin d, ¬ (fun t ↦ (y t).ofLp i) =o[atTop] γ := by
      by_contra! hall
      exact hy_nt (isLittleO_euclidean_iff_coord.mpr hall)
    obtain ⟨i, hi_nt⟩ := hex_i
    have hi_O : (fun t ↦ (y t).ofLp i) =O[atTop] γ := isBigO_euclidean_iff_coord.mp hyO i
    have hi_ex : HasExactLimsup (fun t ↦ |(y t).ofLp i| / γ t) := by
      simpa only [Real.norm_eq_abs] using (hasExactLimsup_norm_div_iff hγ_pos).mpr ⟨hi_O, hi_nt⟩
    exact ⟨K, hK, hbd, i, (hcoord_null i hi_ex Δ hΔ).2⟩
  have hA''A' : (∀ Δ > 0, ∃ K > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        ∃ i : Fin d, volume {θ ∈ Icc 0 Δ |
          Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, (F s).ofLp i| / γ t) atTop = 0} = 0) →
      ∀ Δ > 0, ∃ K > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        ∃ i : Fin d, ∃ θ' ∈ Ioc 0 Δ,
          0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop := by
    intro h Δ hΔ
    obtain ⟨K, hK, hbd, i, hvol⟩ := h Δ hΔ
    obtain ⟨θ', hθ'_mem, hθ'_not⟩ := not_subset.mp fun hsub ↦ by
      have hle : volume (Icc (0 : ℝ) Δ) ≤ 0 := hvol ▸ measure_mono hsub
      rw [Real.volume_Icc, sub_zero] at hle
      exact (ENNReal.ofReal_pos.mpr hΔ).not_ge hle
    have hne0 : Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop ≠ 0 := by
      simpa only [mem_sep_iff, hθ'_mem, true_and] using hθ'_not
    have hbdd_θ' : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun t ↦ |movingAvg (fun s ↦ (F s).ofLp i) θ' t| / γ t) := by
      refine ⟨K, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (div_le_iff₀ (hγ_pos t ht)).mpr ?_⟩
      rw [← movingAvg_coord_euclidean hF ht i]
      exact (coord_abs_le_norm_euclidean (movingAvg F θ' t) i).trans (hbd θ' hθ'_mem t ht)
    have hnn : 0 ≤ Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop := by
      rw [limsup_abs_integral_sub_div_eq_movingAvg]
      exact le_limsup_of_frequently_le ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        div_nonneg (abs_nonneg _) (hγ_pos t ht).le).frequently hbdd_θ'
    have hpos : 0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop :=
      lt_of_le_of_ne hnn hne0.symm
    have hθ'_pos : 0 < θ' := pos_of_pos_limsup_abs_movingAvg_div hθ'_mem.1
      (by rwa [← limsup_abs_integral_sub_div_eq_movingAvg])
    exact ⟨K, hK, hbd, i, θ', ⟨hθ'_pos, hθ'_mem.2⟩, hpos⟩
  have hA'A : (∀ Δ > 0, ∃ K > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        ∃ i : Fin d, ∃ θ' ∈ Ioc 0 Δ,
          0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop) →
      ∃ Δ > 0, ∃ K > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        ∃ i : Fin d, ∃ θ' > 0,
          0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop := by
    intro h
    obtain ⟨K, hK, hbd, i, θ', hθ', hpos⟩ := h 1 one_pos
    exact ⟨1, one_pos, K, hK, hbd, i, θ', hθ'.1, hpos⟩
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun h ↦ hA''A' (hCA'' (hBC (hAB h))),
      List.isChain_cons_cons.mpr ⟨fun h ↦ hCA'' (hBC (hAB (hA'A h))),
      List.isChain_cons_cons.mpr ⟨fun h ↦ hAB (hA'A (hA''A' h)),
      List.isChain_cons_cons.mpr ⟨hBC, .singleton _⟩⟩⟩⟩)
    fun h ↦ hA'A (hA''A' (hCA'' h))

/-- Exact $\limsup \in (0, \infty)$ characterisation for Hurwitz-stable multidimensional systems
with positive non-decreasing weights $\gamma$ (without requiring continuity of $\gamma$). -/
theorem finite_dim_rate_exact {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    List.TFAE
      [∃ Δ > 0, ∃ K > 0,
         (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
         ∃ i : Fin d, ∃ θ' > 0,
           0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop,
       ∀ Δ > 0, ∃ K > 0,
         (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
         ∃ i : Fin d, ∃ θ' ∈ Ioc 0 Δ,
           0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop,
       ∀ Δ > 0, ∃ K > 0,
         (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
         ∃ i : Fin d, volume {θ ∈ Icc 0 Δ |
           Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, (F s).ofLp i| / γ t) atTop = 0} = 0,
       HasExactLimsup (fun t ↦ ‖y t‖ / γ t),
       HasExactLimsup (fun t ↦ ‖x t‖ / γ t)] :=
  exact_multid_tfae_of_equivs hF (fun _ ht ↦ hγ.pos ht)
    ((multid_bigO hF hA hx hy hγ).out 1 3)
    ((multid_bigO hF hA hx hy hγ).out 2 3)
    (fun i hi θ' hθ' ↦
      (fthetay_monotone_littleO_forall_pos_iff (continuousOn_coord_euclidean hF i)
        ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ).mpr hi θ' hθ')
    (fun i hi Δ hΔ ↦
      (fthetay_monotone_exact_nullset_iff (continuousOn_coord_euclidean hF i)
        ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ).mpr hi Δ hΔ)
    (isBigO_hurwitz_iff_unitSol_nondec hA hx hy hγ)
    (isLittleO_hurwitz_iff_unitSol_nondec hA hx hy hγ)

/-- Existential exact $\limsup$ equivalence `(A) ↔ (C)` from `finite_dim_rate_exact`. -/
lemma finite_dim_rate_exact_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∃ K > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        ∃ i : Fin d, ∃ θ' > 0,
          0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop) ↔
      HasExactLimsup (fun t ↦ ‖x t‖ / γ t) :=
  (finite_dim_rate_exact hF hA hx hy hγ).out 1 5

/-- Solution-only exact $\limsup$ equivalence eliminating `y` for non-decreasing weights. -/
theorem finite_dim_rate_exact_sol_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∃ K > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        ∃ i : Fin d, ∃ θ' > 0,
          0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop) ↔
      HasExactLimsup (fun t ↦ ‖x t‖ / γ t) := by
  obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  exact finite_dim_rate_exact_iff hF hA hx hy hγ

/-- Vector-norm exact $\limsup$ equivalence: replacing the component condition in
`finite_dim_rate_exact` by $\limsup_{t \to \infty} \|\int_{t - \theta'}^t F(s)\,ds\| / \gamma(t)
> 0$ yields the same exact $\limsup$ characterisation of $x$. -/
theorem finite_dim_rate_exact_norm_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∃ K > 0, ∃ θ' > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        0 < Filter.limsup (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) atTop) ↔
      HasExactLimsup (fun t ↦ ‖x t‖ / γ t) := by
  obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  constructor
  · rintro ⟨Δ, hΔ, K, hK, θ', hθ', hbd, hpos⟩
    have hxO : x =O[atTop] γ := (multid_bigO_iff hF hA hx hy hγ).mp ⟨Δ, hΔ, K, hK, hbd⟩
    refine (hasExactLimsup_norm_div_iff fun _ ht ↦ hγ.pos ht).mpr ⟨hxO, fun hxo ↦ ?_⟩
    have hfo := (multid_littleO_forall_pos_iff hF hA hx hγ).mpr hxo θ' hθ'
    have hlim := (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mp hfo
    rw [hlim.limsup_eq] at hpos
    exact lt_irrefl 0 hpos
  · intro hx_ex
    have h25 :
        (∀ Δ > 0, ∃ K > 0,
          (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
          ∃ i : Fin d, ∃ θ' ∈ Ioc 0 Δ,
            0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop) ↔
          HasExactLimsup (fun t ↦ ‖x t‖ / γ t) :=
      (finite_dim_rate_exact hF hA hx hy hγ).out 2 5
    obtain ⟨K, hK, hbd, i, θ', hθ', hpos⟩ := h25.mpr hx_ex 1 one_pos
    have hle : ∀ᶠ t in atTop,
        |∫ s in (t - θ')..t, (F s).ofLp i| / γ t ≤ ‖∫ s in (t - θ')..t, F s‖ / γ t :=
      (eventually_ge_atTop θ').mono fun t ht ↦ by
        have ht0 : 0 ≤ t := hθ'.1.le.trans ht
        have hint := intervalIntegrable_of_continuousOn_Ici hF (sub_nonneg.mpr ht) ht0
        have heq := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hint
        change ∫ s in (t - θ')..t, (F s).ofLp i = (∫ s in (t - θ')..t, F s).ofLp i at heq
        rw [heq]
        exact div_le_div_of_nonneg_right (coord_abs_le_norm_euclidean _ i) (hγ.pos ht0).le
    have hbdd_norm : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) :=
      ⟨K, (eventually_ge_atTop θ').mono fun t ht ↦ by
        have ht0 : 0 ≤ t := hθ'.1.le.trans ht
        dsimp only
        rw [← movingAvg_eq_sub F ht]
        exact (div_le_iff₀ (hγ.pos ht0)).mpr (hbd θ' ⟨hθ'.1.le, hθ'.2⟩ t ht0)⟩
    have hnn_coord : ∀ᶠ t in atTop, 0 ≤ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (abs_nonneg _) (hγ.pos ht).le
    have hls_le : Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop ≤
        Filter.limsup (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) atTop :=
      Filter.limsup_le_limsup hle
        ⟨0, fun _ ha ↦ let ⟨_, h1, h2⟩ := (hnn_coord.and ha).exists; h1.trans h2⟩ hbdd_norm
    exact ⟨1, one_pos, K, hK, θ', hθ'.1, hbd, lt_of_lt_of_le hpos hls_le⟩

/-- Exact $\limsup \in (0, \infty)$ characterisation for Hurwitz-stable multidimensional systems
with finite-lag subexponential weights $\gamma$. -/
theorem finite_dim_subexponential_exact {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    List.TFAE
      [∃ Δ > 0, ∃ K > 0,
         (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
         ∃ i : Fin d, ∃ θ' > 0,
           0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop,
       ∀ Δ > 0, ∃ K > 0,
         (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
         ∃ i : Fin d, ∃ θ' ∈ Ioc 0 Δ,
           0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop,
       ∀ Δ > 0, ∃ K > 0,
         (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
         ∃ i : Fin d, volume {θ ∈ Icc 0 Δ |
           Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, (F s).ofLp i| / γ t) atTop = 0} = 0,
       HasExactLimsup (fun t ↦ ‖y t‖ / γ t),
       HasExactLimsup (fun t ↦ ‖x t‖ / γ t)] :=
  exact_multid_tfae_of_equivs hF (fun _ ht ↦ hγ.pos ht)
    ((multid_subexponential_bigO hF hA hx hy hγ).out 1 3)
    ((multid_subexponential_bigO hF hA hx hy hγ).out 2 3)
    (fun i hi θ' hθ' ↦
      (fthetay_subexponential_littleO_forall_pos_iff (continuousOn_coord_euclidean hF i)
        ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ).mpr hi θ' hθ')
    (fun i hi Δ hΔ ↦
      (fthetay_subexponential_exact_nullset_iff (continuousOn_coord_euclidean hF i)
        ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ).mpr hi Δ hΔ)
    (isBigO_hurwitz_iff_unitSol_subexp hA hx hy hγ)
    (isLittleO_hurwitz_iff_unitSol_subexp hA hx hy hγ)

/-- Existential exact $\limsup$ equivalence `(A) ↔ (C)` from
`finite_dim_subexponential_exact`. -/
lemma finite_dim_subexponential_exact_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∃ Δ > 0, ∃ K > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        ∃ i : Fin d, ∃ θ' > 0,
          0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop) ↔
      HasExactLimsup (fun t ↦ ‖x t‖ / γ t) :=
  (finite_dim_subexponential_exact hF hA hx hy hγ).out 1 5

/-- Solution-only exact $\limsup$ equivalence eliminating `y` for finite-lag subexponential
weights. -/
theorem finite_dim_subexponential_exact_sol_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∃ Δ > 0, ∃ K > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        ∃ i : Fin d, ∃ θ' > 0,
          0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop) ↔
      HasExactLimsup (fun t ↦ ‖x t‖ / γ t) := by
  obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  exact finite_dim_subexponential_exact_iff hF hA hx hy hγ

end Papers.arxiv_2410_16421
