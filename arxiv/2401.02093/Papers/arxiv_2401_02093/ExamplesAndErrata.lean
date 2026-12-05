module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Phuong Tran, Thanh-Nhan Nguyen,
   Thai-Hung Nguyen, Tan-Phuc Nguyen, Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, and
   Trung-Hieu Huynh, "A new approach to convergence analysis of iterative models with
   optimal error bounds", arXiv:2401.02093 (v1), https://arxiv.org/abs/2401.02093v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02093.IshikawaOEB
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2401_02093.ConvergenceRates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 5 Benchmarks, Joint Non-Vacuity Witnesses, and Formal Counterexamples

This module formalizes:
1. The sharp Picard OUEB $\mathcal{U}_n^{\mathrm{Picard}} = \alpha^{n+1}$ together with a
   counterexample showing that `\label{U-Picard}` ($\mathcal{U}_n = \alpha^n$) is not optimal on
   any nontrivial convex set.
2. Compiling Lean counterexamples (each satisfying every standing assumption of the paper)
   documenting the compiled-source discrepancies collected in `README.md#formalization-notes`
   (`arXiv:2401.02093v1`).
3. Section 5 (`\label{sec:tests}`) benchmark mappings `\label{T1T2}` on $[1/4, 3]$, algebraic
   parameter equivalence `\label{cond-antest}`, and concrete joint non-vacuity witnesses for the
   main theorems of Sections 3–4 using deterministic parameters `\label{alpha12}` and
   `\label{eq:n_a}`.

## Main declarations

- **Picard OUEB (`\label{U-Picard}`)**: `isPicardOptimalUpperErrorBoundOn_pow_succ`,
  `not_isPicardOptimalUpperErrorBoundOn_pow`.
- **Counterexamples (`README.md#formalization-notes`)**:
  `exists_ouebIshikawa_tendsto_zero_summable_of_lt_one`,
  `exists_ouebIshikawa_tendsto_zero_summable_of_alpha2_zero`,
  `exists_ouebIshikawa_tendsto_zero_summable_of_eq_one`,
  `not_mapsTo_neg_witness_unitInterval`, `exists_ouebModIshikawa_tendsto_zero_summable`,
  `ishikawa_converges_summable_at_fixedPt`, `ishikawa_convRatio_eq_zero_at_fixedPt`,
  `modifiedIshikawa_converges_summable_at_fixedPt`,
  `modifiedIshikawa_convRatio_eq_zero_at_fixedPt`,
  `exists_ishikawa_and_modifiedIshikawa_tendsto_summable`,
  `exists_ishikawa_tendsto_not_modifiedIshikawa_tendsto`,
  `exists_lemma_seri_proof_ineq_false`, `exists_comparison_proof_index_shift_false`.
- **Section 5 benchmarks (`\label{T1T2}`, `\label{cond-antest}`)**: `benchOmega`, `benchT₁`,
  `benchT₁_def`, `benchT₂`, `benchT₂_def`, `isNonexpansiveWithOn_benchT₁`,
  `isNonexpansiveWithOn_benchT₂`, `fixedPointsOn_benchT₁`, `commonFixedPointsOn_benchT₁_benchT₂`,
  `cond_antest_iff`, `le_of_cond_antest`, `section5_benchmark_convergence`,
  `section5_ishikawa_eq_na`.

## Source correspondence

- Example 2.5 (Picard OUEB):
  `isPicardOptimalUpperErrorBoundOn_pow_succ`, `not_isPicardOptimalUpperErrorBoundOn_pow`.
- Section 5 (benchmark operators and parameter families):
  `benchOmega`, `benchT₁`, `benchT₂`, `cond_antest_iff`, `le_of_cond_antest`,
  `section5_benchmark_convergence`, `section5_ishikawa_eq_na`.

See `README.md#formalization-notes` for full details on all seven discrepancies verified by
the counterexample theorems in this module.
-/

@[expose] public section

namespace Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds

open Filter Topology

section PicardOUEB

/-- Sharp OUEB for Picard iteration (`\label{Picard}`): $\mathcal{U}_n = \alpha^{n+1}$ is the
optimal upper error bound on $\mathbf{Co}_{\alpha}(\Omega)$ for any convex nonempty subset
$\Omega$ and $\alpha \in [0, 1)$. -/
theorem isPicardOptimalUpperErrorBoundOn_pow_succ {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} (hΩne : Ω.Nonempty) (hΩconv : Convex ℝ Ω) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsPicardOptimalUpperErrorBoundOn Ω α (fun n ↦ α ^ (n + 1)) := by
  refine ⟨⟨fun n ↦ pow_nonneg hα.1 _, fun T hT x₀ hx₀ xStar hxStar n ↦ ?_⟩, ?_⟩
  · have hiter : ∀ m : ℕ, T^[m] x₀ ∈ Ω ∧ ‖T^[m] x₀ - xStar‖ ≤ α ^ m * ‖x₀ - xStar‖ := by
      intro m
      induction m with
      | zero => simpa using hx₀
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hT.2.mapsTo ih.1, ?_⟩
        calc ‖T (T^[k] x₀) - xStar‖ = ‖T (T^[k] x₀) - T xStar‖ := by rw [hxStar.2.eq]
          _ ≤ α * ‖T^[k] x₀ - xStar‖ := hT.2.norm_sub_le ih.1 hxStar.1
          _ ≤ α * (α ^ k * ‖x₀ - xStar‖) := mul_le_mul_of_nonneg_left ih.2 hα.1
          _ = α ^ (k + 1) * ‖x₀ - xStar‖ := by rw [pow_succ']; ring
    exact (hiter (n + 1)).2
  · have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.le⟩
    obtain ⟨xStar, hxStar, x₀, hx₀, hne⟩ :
        ∃ xStar ∈ Ω, ∃ x₀ ∈ Ω, (Ω.Nontrivial → x₀ ≠ xStar) := by
      by_cases hnt : Ω.Nontrivial
      · rcases hnt with ⟨p, hp, q, hq, hpq⟩
        exact ⟨p, hp, q, hq, fun _ ↦ hpq.symm⟩
      · obtain ⟨p, hp⟩ := hΩne
        exact ⟨p, hp, p, hp, fun h ↦ absurd h hnt⟩
    let T : X → X := fun x ↦ α • x + (1 - α) • xStar
    have hT_ne : IsNonexpansiveWithOn Ω α T := by
      refine ⟨hα_mem, fun x hx ↦ hΩconv hx hxStar hα.1 (sub_nonneg.mpr hα.2.le)
          (by ring), fun x _ y _ ↦ ?_⟩
      dsimp [T]
      have hdiff : α • x + (1 - α) • xStar - (α • y + (1 - α) • xStar) = α • (x - y) := by
        module
      rw [hdiff, norm_smul_of_nonneg hα.1]
    have hT_fp : xStar ∈ fixedPointsOn Ω T := by
      refine ⟨hxStar, ?_⟩
      dsimp [Function.IsFixedPt, T]
      module
    have hiter_eq : ∀ m : ℕ, T^[m] x₀ - xStar = α ^ m • (x₀ - xStar) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hstep : T (T^[k] x₀) - xStar = α • (T^[k] x₀ - xStar) := by
          dsimp [T]; module
        rw [hstep, ih, smul_smul, pow_succ']
    refine ⟨T, ⟨hα.2, hT_ne⟩, xStar, hT_fp, x₀, hx₀, hne, fun n ↦ ?_⟩
    rw [hiter_eq (n + 1), norm_smul_of_nonneg (pow_nonneg hα.1 _)]

/-- Disproof of `\label{U-Picard}`: for any $\alpha \in (0, 1)$ and any nontrivial convex
$\Omega \subseteq X$, $\mathcal{U}_n = \alpha^n$ is not an optimal upper error bound for Picard
iteration because equality fails at $n = 0$ for every $x_0 \neq x^*$. -/
theorem not_isPicardOptimalUpperErrorBoundOn_pow {X : Type*} [NormedAddCommGroup X]
    {Ω : Set X} (hΩnt : Ω.Nontrivial) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsPicardOptimalUpperErrorBoundOn Ω α (fun n ↦ α ^ n) := by
  rintro ⟨_, T, hT, xStar, hxStar, x₀, hx₀, hne, heq⟩
  have hxne : x₀ ≠ xStar := hne hΩnt
  have hnorm_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  have h0 := heq 0
  simp only [Nat.zero_add, Function.iterate_one, pow_zero, one_mul] at h0
  have hle : ‖T x₀ - xStar‖ ≤ α * ‖x₀ - xStar‖ := by
    nth_rw 1 [← hxStar.2.eq]
    exact hT.2.norm_sub_le hx₀ hxStar.1
  have hlt : α * ‖x₀ - xStar‖ < ‖x₀ - xStar‖ := by nlinarith [hα.2]
  linarith

end PicardOUEB

section ErrataCounterexamples

/-- Erratum 2 (Case $\alpha_2 \in (0, 1)$): `\label{U-IA-0}` and `\label{U-IA-1st}` fail when a
step factor vanishes: for $\alpha_1 = 0$, $\alpha_2 = 1/2$, $a_0 = b_0 = 1$, and
$a_{k+1} = b_{k+1} = 0$, $\mathcal{U}_n^{\mathrm{I}} = 0 \to 0$ even though $\sum b_k = 1 < \infty$.
-/
theorem exists_ouebIshikawa_tendsto_zero_summable_of_lt_one :
    ∃ (α₁ α₂ : ℝ) (a b : ℕ → ℝ),
      α₁ ∈ Set.Icc (0 : ℝ) 1 ∧ α₂ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < α₁ + α₂ ∧ α₁ + α₂ < 2 ∧
      (∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (ouebIshikawa α₁ α₂ a b) atTop (𝓝 0) ∧ Summable b := by
  let d : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hd_mem : ∀ k : ℕ, d k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    by_cases hk : k = 0 <;> simp [d, hk]
  refine ⟨0, 1 / 2, d, d, by norm_num, by norm_num, by norm_num, by norm_num,
    hd_mem, hd_mem, ?_, ?_⟩
  · have hzero : ∀ n : ℕ, ouebIshikawa 0 (1 / 2) d d n = 0 := fun n ↦ by
      rw [ouebIshikawa_apply]
      refine Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (Nat.succ_pos n)) ?_
      simp [d, ouebIshikawaFactor_apply]
    exact tendsto_const_nhds.congr fun n ↦ (hzero n).symm
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [d, Finset.mem_singleton.not.mp hk]

/-- Erratum 2 (Case $\alpha_2 = 0$): `\label{U-IA-0}` and `\label{U-IA-1st}` fail at
$\alpha_1 = 1/2$, $\alpha_2 = 0$, $a_k = 0$, $b_0 = 1$, $b_{k+1} = 0$. -/
theorem exists_ouebIshikawa_tendsto_zero_summable_of_alpha2_zero :
    ∃ (α₁ α₂ : ℝ) (a b : ℕ → ℝ),
      α₁ ∈ Set.Icc (0 : ℝ) 1 ∧ α₂ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < α₁ + α₂ ∧ α₁ + α₂ < 2 ∧
      (∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (ouebIshikawa α₁ α₂ a b) atTop (𝓝 0) ∧ Summable b := by
  let b : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hb_mem : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    by_cases hk : k = 0 <;> simp [b, hk]
  refine ⟨1 / 2, 0, fun _ ↦ 0, b, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, hb_mem, ?_, ?_⟩
  · have hzero : ∀ n : ℕ, ouebIshikawa (1 / 2) 0 (fun _ ↦ 0) b n = 0 := fun n ↦ by
      rw [ouebIshikawa_apply]
      refine Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (Nat.succ_pos n)) ?_
      simp [b, ouebIshikawaFactor_apply]
    exact tendsto_const_nhds.congr fun n ↦ (hzero n).symm
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [b, Finset.mem_singleton.not.mp hk]

/-- Erratum 2 (Case $\alpha_2 = 1$): `\label{U-IA-0}` and `\label{U-IA-2sd}` fail at
$\alpha_1 = 0$, $\alpha_2 = 1$, $a_0 = b_0 = 1$, $a_{k+1} = b_{k+1} = 0$. -/
theorem exists_ouebIshikawa_tendsto_zero_summable_of_eq_one :
    ∃ (α₁ : ℝ) (a b : ℕ → ℝ),
      α₁ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < α₁ + 1 ∧ α₁ + 1 < 2 ∧
      (∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (ouebIshikawa α₁ 1 a b) atTop (𝓝 0) ∧ Summable (fun k ↦ a k * b k) := by
  let d : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hd_mem : ∀ k : ℕ, d k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    by_cases hk : k = 0 <;> simp [d, hk]
  refine ⟨0, d, d, by norm_num, by norm_num, by norm_num, hd_mem, hd_mem, ?_, ?_⟩
  · have hzero : ∀ n : ℕ, ouebIshikawa 0 1 d d n = 0 := fun n ↦ by
      rw [ouebIshikawa_apply]
      refine Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (Nat.succ_pos n)) ?_
      simp [d, ouebIshikawaFactor_apply]
    exact tendsto_const_nhds.congr fun n ↦ (hzero n).symm
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [d, Finset.mem_singleton.not.mp hk]

/-- Erratum 3 (proofs of `\label{theo-IB}` and `\label{theo-IM-B}`): the affine reflection
$T(x) = -\alpha x + (1 + \alpha) x^*$ need not preserve a convex subset $\Omega$; on
$\Omega = [0, 1]$ with $x^* = 0$ and $\alpha = 1/2$, $T(1) = -1/2 \notin [0, 1]$. -/
theorem not_mapsTo_neg_witness_unitInterval :
    let Ω : Set ℝ := Set.Icc 0 1
    let xStar : ℝ := 0
    let α : ℝ := 1 / 2
    let T : ℝ → ℝ := fun x ↦ -α * x + (1 + α) * xStar
    xStar ∈ Ω ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Set.MapsTo T Ω Ω := by
  refine ⟨by norm_num, by norm_num, fun hmaps ↦ ?_⟩
  have h1 := hmaps (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  norm_num at h1

/-- Erratum 4 (`\label{theo-IM-A}`, `\label{U-IM-A-1st}`): for $\alpha_1 = 0$, $\alpha_2 = 1/2$,
$a_0 = 1$, $a_{k+1} = 0$, $b_k = 0$, $\mathcal{U}_n^{\mathrm{IM}} = 0 \to 0$ while
$(1 - \alpha_1) \sum a_k + (1 - \alpha_2) \sum b_k = 1 < \infty$. -/
theorem exists_ouebModIshikawa_tendsto_zero_summable :
    ∃ (α₁ α₂ : ℝ) (a b : ℕ → ℝ),
      α₁ ∈ Set.Icc (0 : ℝ) 1 ∧ α₂ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < α₁ + α₂ ∧ α₁ + α₂ < 2 ∧
      (∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (ouebModIshikawa α₁ α₂ a b) atTop (𝓝 0) ∧
      Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k) := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have ha_mem : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    by_cases hk : k = 0 <;> simp [a, hk]
  refine ⟨0, 1 / 2, a, fun _ ↦ 0, by norm_num, by norm_num, by norm_num, by norm_num,
    ha_mem, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · have hzero : ∀ n : ℕ, ouebModIshikawa 0 (1 / 2) a (fun _ ↦ 0) n = 0 := fun n ↦ by
      rw [ouebModIshikawa_apply]
      refine Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (Nat.succ_pos n)) ?_
      simp [a, ouebModIshikawaFactor_apply]
    exact tendsto_const_nhds.congr fun n ↦ (hzero n).symm
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [a, Finset.mem_singleton.not.mp hk]

private lemma isNonexpansiveWithOn_mul_real {c : ℝ} (hc : |c| ∈ Set.Icc (0 : ℝ) 1) :
    IsNonexpansiveWithOn Set.univ |c| (fun x : ℝ ↦ c * x) := by
  refine ⟨hc, Set.mapsTo_univ _ _, fun x _ y _ ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]

private lemma isNonexpansiveWithOn_half_mul_real :
    IsNonexpansiveWithOn Set.univ (1 / 2 : ℝ) (fun x : ℝ ↦ (1 / 2 : ℝ) * x) := by
  have h := isNonexpansiveWithOn_mul_real (c := 1 / 2) (by norm_num)
  rwa [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at h

private lemma isNonexpansiveWithOn_neg_half_mul_real :
    IsNonexpansiveWithOn Set.univ (1 / 2 : ℝ) (fun x : ℝ ↦ (-1 / 2 : ℝ) * x) := by
  have h := isNonexpansiveWithOn_mul_real (c := -1 / 2) (by norm_num)
  rwa [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num] at h

private lemma zero_mem_commonFixedPointsOn_mul_real (c₁ c₂ : ℝ) :
    (0 : ℝ) ∈ commonFixedPointsOn Set.univ (fun x : ℝ ↦ c₁ * x) (fun x : ℝ ↦ c₂ * x) :=
  mem_commonFixedPointsOn_iff.mpr ⟨trivial, by simp [Function.IsFixedPt],
    by simp [Function.IsFixedPt]⟩

/-- Erratum 5 (`\label{R-coro-I}` and `\label{Ra-LU}`): at $x_0 = x^*$, Ishikawa converges to
$x^*$ even when $b_k \equiv 0$ (summable), and $\mathcal{R}(x_{n+1}, x_0, x^*) = 0 < 1 =
\mathcal{L}_n^{\mathrm{I}}$. -/
theorem ishikawa_converges_summable_at_fixedPt :
    let Ω : Set ℝ := Set.univ
    let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun _ ↦ 0
    IsNonexpansiveWithOn Ω (1 / 2) T ∧ (0 : ℝ) ∈ commonFixedPointsOn Ω T T ∧
      (∀ k : ℕ, 0 < olebIshikawaFactor (1 / 2) (1 / 2) a b k) ∧
      Tendsto (iterSeq (ishikawaStep a b) T T 0) atTop (𝓝 0) ∧ Summable b ∧
      convRatio (iterSeq (ishikawaStep a b) T T 0 1) 0 0 < olebIshikawa (1 / 2) (1 / 2) a b 0 := by
  dsimp only
  have hfp := zero_mem_commonFixedPointsOn_mul_real (1 / 2) (1 / 2)
  obtain ⟨_, hfp₁, hfp₂⟩ := mem_commonFixedPointsOn_iff.mp hfp
  have hfix : ∀ k : ℕ, iterSeq (ishikawaStep (fun _ ↦ 0) (fun _ ↦ 0))
      (fun x ↦ (1 / 2 : ℝ) * x) (fun x ↦ (1 / 2 : ℝ) * x) 0 k = 0 :=
    iterSeq_fixedPt fun k ↦ isFixedPt_ishikawaStep hfp₁ hfp₂ _ _ k
  refine ⟨isNonexpansiveWithOn_half_mul_real, hfp,
    fun _ ↦ by norm_num [olebIshikawaFactor_apply], ?_, summable_zero, ?_⟩
  · exact tendsto_const_nhds.congr fun k ↦ (hfix k).symm
  · rw [hfix 1, convRatio_self_left, olebIshikawa_apply]
    norm_num [olebIshikawaFactor_apply]

/-- Necessity of $x_0 \neq x^*$ for `\label{Rate-I}`: under all rate-estimate hypotheses at
$x_0 = x^* = 0$, $\mathcal{R}(x_{n+1}, x_0, x^*) = 0$ for every $n \in \mathbb{N}$, leaving
$\mathcal{R}^{-1}(x_{n+1}, x_0, x^*)$ undefined. -/
theorem ishikawa_convRatio_eq_zero_at_fixedPt :
    let Ω : Set ℝ := Set.univ
    let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun _ ↦ 1 / 5
    IsNonexpansiveWithOn Ω (1 / 2) T ∧ (0 : ℝ) ∈ commonFixedPointsOn Ω T T ∧
      ¬ Summable b ∧
      (∀ k : ℕ, b k ≤ (1 - (1 / 2)) / (1 + (1 / 2) * (1 - a k + (1 / 2) * a k))) ∧
      ∀ n : ℕ, convRatio (iterSeq (ishikawaStep a b) T T 0 (n + 1)) 0 0 = 0 := by
  dsimp only
  have hfp := zero_mem_commonFixedPointsOn_mul_real (1 / 2) (1 / 2)
  obtain ⟨_, hfp₁, hfp₂⟩ := mem_commonFixedPointsOn_iff.mp hfp
  have hfix : ∀ k : ℕ, iterSeq (ishikawaStep (fun _ ↦ 0) (fun _ ↦ 1 / 5))
      (fun x ↦ (1 / 2 : ℝ) * x) (fun x ↦ (1 / 2 : ℝ) * x) 0 k = 0 :=
    iterSeq_fixedPt fun k ↦ isFixedPt_ishikawaStep hfp₁ hfp₂ _ _ k
  refine ⟨isNonexpansiveWithOn_half_mul_real, hfp, fun hs ↦ ?_, fun _ ↦ by norm_num, fun n ↦ ?_⟩
  · have ht := hs.tendsto_atTop_zero
    have hlim : (1 / 5 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at hlim
  · rw [hfix (n + 1), convRatio_self_left]

/-- Erratum 6 (`\label{coro-IM-2}` and `\label{Ra-LU-IM}`): at $x_0 = x^*$, modified Ishikawa
converges to $x^*$ even when $a_k = b_k \equiv 0$, and
$\mathcal{R}(x_{n+1}, x_0, x^*) = 0 < 1 = \mathcal{L}_n^{\mathrm{IM}}$. -/
theorem modifiedIshikawa_converges_summable_at_fixedPt :
    let Ω : Set ℝ := Set.univ
    let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun _ ↦ 0
    IsNonexpansiveWithOn Ω (1 / 2) T ∧ (0 : ℝ) ∈ commonFixedPointsOn Ω T T ∧
      (∀ k : ℕ, 0 < 1 - a k - (1 / 2) * a k ∧ 0 < 1 - b k - (1 / 2) * b k) ∧
      Tendsto (iterSeq (modifiedIshikawaStep a b) T T 0) atTop (𝓝 0) ∧
      Summable (fun k ↦ a k + b k) ∧
      convRatio (iterSeq (modifiedIshikawaStep a b) T T 0 1) 0 0 <
        olebModIshikawa (1 / 2) (1 / 2) a b 0 := by
  dsimp only
  have hfp := zero_mem_commonFixedPointsOn_mul_real (1 / 2) (1 / 2)
  obtain ⟨_, hfp₁, hfp₂⟩ := mem_commonFixedPointsOn_iff.mp hfp
  have hfix : ∀ k : ℕ, iterSeq (modifiedIshikawaStep (fun _ ↦ 0) (fun _ ↦ 0))
      (fun x ↦ (1 / 2 : ℝ) * x) (fun x ↦ (1 / 2 : ℝ) * x) 0 k = 0 :=
    iterSeq_fixedPt fun k ↦ isFixedPt_modifiedIshikawaStep hfp₁ hfp₂ _ _ k
  refine ⟨isNonexpansiveWithOn_half_mul_real, hfp, fun _ ↦ by norm_num, ?_, by simp, ?_⟩
  · exact tendsto_const_nhds.congr fun k ↦ (hfix k).symm
  · rw [hfix 1, convRatio_self_left, olebModIshikawa_apply]
    norm_num [olebModIshikawaFactor_apply]

/-- Necessity of $x_0 \neq x^*$ for `\label{Rate-IM}`: under all rate-estimate hypotheses at
$x_0 = x^* = 0$, $\mathcal{R}(x_{n+1}, x_0, x^*) = 0$ for every $n \in \mathbb{N}$, leaving
$\mathcal{R}^{-1}(x_{n+1}, x_0, x^*)$ undefined. -/
theorem modifiedIshikawa_convRatio_eq_zero_at_fixedPt :
    let Ω : Set ℝ := Set.univ
    let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let a : ℕ → ℝ := fun _ ↦ 1 / 5
    let b : ℕ → ℝ := fun _ ↦ 1 / 5
    IsNonexpansiveWithOn Ω (1 / 2) T ∧ (0 : ℝ) ∈ commonFixedPointsOn Ω T T ∧
      (∀ k : ℕ, a k ≤ (1 - (1 / 2)) / (1 + (1 / 2))) ∧
      (∀ k : ℕ, b k ≤ (1 - (1 / 2)) / (1 + (1 / 2))) ∧
      ∀ n : ℕ, convRatio (iterSeq (modifiedIshikawaStep a b) T T 0 (n + 1)) 0 0 = 0 := by
  dsimp only
  have hfp := zero_mem_commonFixedPointsOn_mul_real (1 / 2) (1 / 2)
  obtain ⟨_, hfp₁, hfp₂⟩ := mem_commonFixedPointsOn_iff.mp hfp
  have hfix : ∀ k : ℕ, iterSeq (modifiedIshikawaStep (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5))
      (fun x ↦ (1 / 2 : ℝ) * x) (fun x ↦ (1 / 2 : ℝ) * x) 0 k = 0 :=
    iterSeq_fixedPt fun k ↦ isFixedPt_modifiedIshikawaStep hfp₁ hfp₂ _ _ k
  refine ⟨isNonexpansiveWithOn_half_mul_real, hfp, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun n ↦ ?_⟩
  rw [hfix (n + 1), convRatio_self_left]

/-- Erratum 7a (`\label{theo:I-IM}`, `\label{cond:I-IM-b}`): even with $x_0 \neq x^*$ and
$\alpha_1, \alpha_2 \in (0, 1)$, both Ishikawa and modified Ishikawa sequences can converge to
$x^*$ while $\sum b_k < \infty$ when `\label{A-theo-IB}` fails ($T_1(x) = x/2$, $T_2(x) = -x/2$,
$x_0 = 1$, $a_k = 0$, $b_0 = 2/3$, $b_{k+1} = 0$). -/
theorem exists_ishikawa_and_modifiedIshikawa_tendsto_summable :
    let Ω : Set ℝ := Set.univ
    let T₁ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let T₂ : ℝ → ℝ := fun x ↦ (-1 / 2 : ℝ) * x
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun k ↦ if k = 0 then 2 / 3 else 0
    IsNonexpansiveWithOn Ω (1 / 2) T₁ ∧ IsNonexpansiveWithOn Ω (1 / 2) T₂ ∧
      (0 : ℝ) ∈ commonFixedPointsOn Ω T₁ T₂ ∧ (1 : ℝ) ∈ Ω ∧ (1 : ℝ) ≠ 0 ∧
      (∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (iterSeq (ishikawaStep a b) T₁ T₂ 1) atTop (𝓝 0) ∧
      Tendsto (iterSeq (modifiedIshikawaStep a b) T₁ T₂ 1) atTop (𝓝 0) ∧
      Summable b := by
  dsimp only
  let b : ℕ → ℝ := fun k ↦ if k = 0 then 2 / 3 else 0
  have hb_mem : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    by_cases hk : k = 0 <;> simp [b, hk]
    norm_num
  have hzero_I : ∀ n : ℕ,
      iterSeq (ishikawaStep (fun _ ↦ 0) b) (fun x ↦ (1 / 2 : ℝ) * x)
        (fun x ↦ (-1 / 2 : ℝ) * x) 1 (n + 1) = 0 := fun n ↦ by
    induction n with
    | zero =>
      simp [b, ishikawaStep_apply, krasnoselskiiAvg_apply]
      norm_num
    | succ k ih =>
      rw [iterSeq_succ, ih, ishikawaStep_apply, krasnoselskiiAvg_apply]
      simp [b]
  have hzero_IM : ∀ n : ℕ,
      iterSeq (modifiedIshikawaStep (fun _ ↦ 0) b) (fun x ↦ (1 / 2 : ℝ) * x)
        (fun x ↦ (-1 / 2 : ℝ) * x) 1 (n + 1) = 0 := fun n ↦ by
    induction n with
    | zero =>
      simp [b, modifiedIshikawaStep_apply, krasnoselskiiAvg_apply]
      norm_num
    | succ k ih =>
      rw [iterSeq_succ, ih, modifiedIshikawaStep_apply, krasnoselskiiAvg_apply]
      simp [b]
  refine ⟨isNonexpansiveWithOn_half_mul_real, isNonexpansiveWithOn_neg_half_mul_real,
    zero_mem_commonFixedPointsOn_mul_real (1 / 2) (-1 / 2), trivial, one_ne_zero,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, hb_mem, ?_, ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_const_nhds.congr fun n ↦ (hzero_I n).symm
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_const_nhds.congr fun n ↦ (hzero_IM n).symm
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [Finset.mem_singleton.not.mp hk]

/-- Erratum 7b (proof claim `\label{IMfasterI}` of `\label{theo:I-IM}`): even with $x_0 \neq x^*$
and $\alpha_1, \alpha_2 \in (0, 1)$, Ishikawa can converge to $x^*$ while modified Ishikawa fails
to converge when `\label{A-theo-IB}` is omitted ($T_1(x) = x/2$, $T_2(x) = -x/2$, $x_0 = 1$,
$a_0 = 1, b_0 = 4/5$, $a_{k+1} = b_{k+1} = 0$). -/
theorem exists_ishikawa_tendsto_not_modifiedIshikawa_tendsto :
    let Ω : Set ℝ := Set.univ
    let T₁ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let T₂ : ℝ → ℝ := fun x ↦ (-1 / 2 : ℝ) * x
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let b : ℕ → ℝ := fun k ↦ if k = 0 then 4 / 5 else 0
    IsNonexpansiveWithOn Ω (1 / 2) T₁ ∧ IsNonexpansiveWithOn Ω (1 / 2) T₂ ∧
      (0 : ℝ) ∈ commonFixedPointsOn Ω T₁ T₂ ∧ (1 : ℝ) ∈ Ω ∧ (1 : ℝ) ≠ 0 ∧
      (∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (iterSeq (ishikawaStep a b) T₁ T₂ 1) atTop (𝓝 0) ∧
      ¬ Tendsto (iterSeq (modifiedIshikawaStep a b) T₁ T₂ 1) atTop (𝓝 0) := by
  dsimp only
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let b : ℕ → ℝ := fun k ↦ if k = 0 then 4 / 5 else 0
  have ha_mem : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    by_cases hk : k = 0 <;> simp [a, hk]
  have hb_mem : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    by_cases hk : k = 0 <;> simp [b, hk]
    norm_num
  have hzero_I : ∀ n : ℕ,
      iterSeq (ishikawaStep a b) (fun x ↦ (1 / 2 : ℝ) * x)
        (fun x ↦ (-1 / 2 : ℝ) * x) 1 (n + 1) = 0 := fun n ↦ by
    induction n with
    | zero =>
      simp [a, b, ishikawaStep_apply, krasnoselskiiAvg_apply]
      norm_num
    | succ k ih =>
      rw [iterSeq_succ, ih, ishikawaStep_apply, krasnoselskiiAvg_apply]
      simp [a, b]
  have hconst_IM : ∀ n : ℕ,
      iterSeq (modifiedIshikawaStep a b) (fun x ↦ (1 / 2 : ℝ) * x)
        (fun x ↦ (-1 / 2 : ℝ) * x) 1 (n + 1) = -1 / 10 := fun n ↦ by
    induction n with
    | zero =>
      simp [a, b, modifiedIshikawaStep_apply, krasnoselskiiAvg_apply]
      norm_num
    | succ k ih =>
      rw [iterSeq_succ, ih, modifiedIshikawaStep_apply, krasnoselskiiAvg_apply]
      simp [a, b]
  refine ⟨isNonexpansiveWithOn_half_mul_real, isNonexpansiveWithOn_neg_half_mul_real,
    zero_mem_commonFixedPointsOn_mul_real (1 / 2) (-1 / 2), trivial, one_ne_zero, ha_mem, hb_mem,
    ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_const_nhds.congr fun n ↦ (hzero_I n).symm
  · intro htend
    have hshift := htend.comp (tendsto_add_atTop_nat 1)
    have hlim : (-1 / 10 : ℝ) = 0 := by
      refine tendsto_nhds_unique (f := fun n ↦ iterSeq (modifiedIshikawaStep a b)
        (fun x ↦ (1 / 2 : ℝ) * x) (fun x ↦ (-1 / 2 : ℝ) * x) 1 (n + 1)) ?_ hshift
      exact tendsto_const_nhds.congr fun n ↦ (hconst_IM n).symm
    norm_num at hlim

/-- Note on `\label{lem:seri}` proof: the intermediate inequality
$\frac{a_k}{1 - a_k u_k} \ge a_k$ fails when $u_k < 0$ and $a_k > 0$. -/
theorem exists_lemma_seri_proof_ineq_false :
    ∃ a u : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < 1 - a * u ∧ a / (1 - a * u) < a :=
  ⟨1 / 2, -1, by norm_num, by norm_num, by norm_num⟩

/-- Note on `\label{theo:I-IM}` proof (`\label{est-24}`): the unshifted inequality
$\mathcal{R}(x_n^{\mathrm{IM}}, x_n^{\mathrm{I}}, x^*) \le \mathcal{U}_n^{\mathrm{IM}} /
\mathcal{L}_n^{\mathrm{I}}$ fails at $n = 0$ (the true bound applies to $x_{n+1}$). -/
theorem exists_comparison_proof_index_shift_false :
    let T₁ : ℝ → ℝ := fun _ ↦ 0
    let T₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let a : ℕ → ℝ := fun _ ↦ 1 / 2
    let b : ℕ → ℝ := fun _ ↦ 0
    IsNonexpansiveWithOn Set.univ 0 T₁ ∧ IsNonexpansiveWithOn Set.univ (1 / 2) T₂ ∧
      (0 : ℝ) ∈ commonFixedPointsOn Set.univ T₁ T₂ ∧
      (∀ k : ℕ, 0 < olebIshikawaFactor 0 (1 / 2) a b k) ∧
      ouebModIshikawa 0 (1 / 2) a b 0 / olebIshikawa 0 (1 / 2) a b 0 <
        convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ 1 0)
          (iterSeq (ishikawaStep a b) T₁ T₂ 1 0) 0 := by
  dsimp only
  have hT₁ : IsNonexpansiveWithOn Set.univ (0 : ℝ) (fun _ : ℝ ↦ (0 : ℝ)) :=
    ⟨⟨le_rfl, zero_le_one⟩, Set.mapsTo_univ _ _, fun _ _ _ _ ↦ by simp⟩
  refine ⟨hT₁, isNonexpansiveWithOn_half_mul_real,
    by simpa using zero_mem_commonFixedPointsOn_mul_real 0 (1 / 2),
    fun _ ↦ by norm_num [olebIshikawaFactor_apply], ?_⟩
  rw [iterSeq_zero, iterSeq_zero, convRatio_of_ne one_ne_zero, ouebModIshikawa_apply,
    olebIshikawa_apply]
  norm_num [ouebModIshikawaFactor_apply, olebIshikawaFactor_apply]

end ErrataCounterexamples

section Section5Benchmarks

/-- Benchmark domain $\Omega = [1/4, 3] \subset \mathbb{R}$ (`\label{sec:tests}`). -/
noncomputable def benchOmega : Set ℝ := Set.Icc (1 / 4 : ℝ) 3

/-- Definitional equality for `benchOmega`. -/
theorem benchOmega_def : benchOmega = Set.Icc (1 / 4 : ℝ) 3 := rfl

/-- Membership characterization for `benchOmega`. -/
@[simp, grind =]
theorem mem_benchOmega_iff {x : ℝ} : x ∈ benchOmega ↔ 1 / 4 ≤ x ∧ x ≤ 3 := Iff.rfl

/-- Convexity of `benchOmega`. -/
theorem convex_benchOmega : Convex ℝ benchOmega := convex_Icc (1 / 4) 3

/-- First benchmark operator (`\label{T1T2}`):
$T_1(x) = \sqrt{\alpha_1 x + 1 - \alpha_1}$. -/
noncomputable def benchT₁ (α₁ x : ℝ) : ℝ := Real.sqrt (α₁ * x + 1 - α₁)

/-- Definitional equality for `benchT₁`. -/
theorem benchT₁_def (α₁ : ℝ) : benchT₁ α₁ = fun x ↦ Real.sqrt (α₁ * x + 1 - α₁) := rfl

/-- Evaluation formula for `benchT₁`. -/
@[simp, grind =]
theorem benchT₁_apply (α₁ x : ℝ) : benchT₁ α₁ x = Real.sqrt (α₁ * x + 1 - α₁) := rfl

/-- Second benchmark operator (`\label{T1T2}`):
$T_2(x) = \alpha_2 \sin(x - 1) + 1$. -/
noncomputable def benchT₂ (α₂ x : ℝ) : ℝ := α₂ * Real.sin (x - 1) + 1

/-- Definitional equality for `benchT₂`. -/
theorem benchT₂_def (α₂ : ℝ) : benchT₂ α₂ = fun x ↦ α₂ * Real.sin (x - 1) + 1 := rfl

/-- Evaluation formula for `benchT₂`. -/
@[simp, grind =]
theorem benchT₂_apply (α₂ x : ℝ) : benchT₂ α₂ x = α₂ * Real.sin (x - 1) + 1 := rfl

/-- Nonexpansiveness of `benchT₁ α₁` on $\Omega = [1/4, 3]$ for all $\alpha_1 \in [0, 1]$
(`\label{T1T2}`). -/
theorem isNonexpansiveWithOn_benchT₁ {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) :
    IsNonexpansiveWithOn benchOmega α₁ (benchT₁ α₁) := by
  have harg : ∀ ⦃x : ℝ⦄, x ∈ benchOmega →
      1 / 4 ≤ α₁ * x + 1 - α₁ ∧ α₁ * x + 1 - α₁ ≤ 9 := fun x hx ↦ by
    rw [mem_benchOmega_iff] at hx
    exact ⟨by nlinarith [hα₁.1, hα₁.2, hx.1], by nlinarith [hα₁.1, hα₁.2, hx.2]⟩
  have hlo : ∀ ⦃x : ℝ⦄, x ∈ benchOmega → 1 / 2 ≤ benchT₁ α₁ x := fun x hx ↦ by
    rw [benchT₁_apply, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (harg hx).1
  refine ⟨hα₁, fun x hx ↦ mem_benchOmega_iff.mpr ⟨by linarith [hlo hx], ?_⟩, fun x hx y hy ↦ ?_⟩
  · rw [benchT₁_apply, show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (harg hx).2
  · have hgx : 0 ≤ α₁ * x + 1 - α₁ := by linarith [(harg hx).1]
    have hgy : 0 ≤ α₁ * y + 1 - α₁ := by linarith [(harg hy).1]
    have hsum_ge : 1 ≤ benchT₁ α₁ x + benchT₁ α₁ y := by linarith [hlo hx, hlo hy]
    have hdiff_sq : (benchT₁ α₁ x - benchT₁ α₁ y) * (benchT₁ α₁ x + benchT₁ α₁ y) =
        α₁ * (x - y) := by
      have hsq : (benchT₁ α₁ x) ^ 2 - (benchT₁ α₁ y) ^ 2 = α₁ * (x - y) := by
        rw [benchT₁_apply, benchT₁_apply, Real.sq_sqrt hgx, Real.sq_sqrt hgy]
        ring
      linarith
    have habs : |benchT₁ α₁ x - benchT₁ α₁ y| ≤
        |benchT₁ α₁ x - benchT₁ α₁ y| * (benchT₁ α₁ x + benchT₁ α₁ y) :=
      le_mul_of_one_le_right (abs_nonneg _) hsum_ge
    rw [← abs_of_nonneg (by linarith : 0 ≤ benchT₁ α₁ x + benchT₁ α₁ y), ← abs_mul, hdiff_sq,
      abs_mul, abs_of_nonneg hα₁.1] at habs
    simpa [Real.norm_eq_abs] using habs

/-- Nonexpansiveness of `benchT₂ α₂` on $\Omega = [1/4, 3]$ for all $\alpha_2 \in [0, 1]$
(`\label{T1T2}`). -/
theorem isNonexpansiveWithOn_benchT₂ {α₂ : ℝ} (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) :
    IsNonexpansiveWithOn benchOmega α₂ (benchT₂ α₂) := by
  refine ⟨hα₂, fun x hx ↦ mem_benchOmega_iff.mpr ?_, fun x _ y _ ↦ ?_⟩
  · rw [mem_benchOmega_iff] at hx
    have hsin_lo : -3 / 4 ≤ Real.sin (x - 1) := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have habs : |Real.sin (x - 1)| ≤ |x - 1| := Real.abs_sin_le_abs
        have h1 : |x - 1| = 1 - x := by rw [abs_of_nonpos (by linarith)]; ring
        linarith [(abs_le.mp habs).1, hx.1]
      · have hpos : 0 ≤ Real.sin (x - 1) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx.2, Real.two_le_pi])
        linarith
    have hsin_hi : Real.sin (x - 1) ≤ 1 := Real.sin_le_one _
    rw [benchT₂_apply]
    exact ⟨by nlinarith [hα₂.1, hα₂.2], by nlinarith [hα₂.1, hα₂.2]⟩
  · rw [benchT₂_apply, benchT₂_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    have heq : α₂ * Real.sin (x - 1) + 1 - (α₂ * Real.sin (y - 1) + 1) =
        α₂ * (Real.sin (x - 1) - Real.sin (y - 1)) := by ring
    rw [heq, abs_mul, abs_of_nonneg hα₂.1]
    calc α₂ * |Real.sin (x - 1) - Real.sin (y - 1)|
        ≤ α₂ * |(x - 1) - (y - 1)| :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) hα₂.1
      _ = α₂ * |x - y| := by ring_nf

/-- Fixed-point set of `benchT₁ α₁` on $\Omega = [1/4, 3]$ equals $\{1\}$ for all
$\alpha_1 \in [0, 1]$. -/
theorem fixedPointsOn_benchT₁ {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) :
    fixedPointsOn benchOmega (benchT₁ α₁) = {1} := by
  ext x
  simp only [mem_fixedPointsOn_iff, mem_benchOmega_iff, Function.IsFixedPt, benchT₁_apply,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx_lo, _⟩, hfx⟩
    have hgx : 0 ≤ α₁ * x + 1 - α₁ := by nlinarith [hα₁.1, hα₁.2]
    have hsq : α₁ * x + 1 - α₁ = x ^ 2 := by
      have := congrArg (fun t : ℝ ↦ t ^ 2) hfx
      simpa [Real.sq_sqrt hgx] using this
    have hfac : (x - 1) * (x + 1 - α₁) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hx1 | hx2
    · linarith
    · exfalso; linarith [hα₁.2]
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    ring_nf
    norm_num

/-- Common fixed-point locus $\mathcal{F}(T_1, T_2)$ of the benchmark pair `\label{T1T2}` equals
$\{1\}$ for all $\alpha_1 \in [0, 1]$ and $\alpha_2 \in \mathbb{R}$. -/
theorem commonFixedPointsOn_benchT₁_benchT₂ {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) :
    commonFixedPointsOn benchOmega (benchT₁ α₁) (benchT₂ α₂) = {1} := by
  ext x
  simp only [commonFixedPointsOn_def, Set.mem_inter_iff]
  rw [fixedPointsOn_benchT₁ hα₁]
  refine ⟨fun ⟨hx1, _⟩ ↦ hx1, fun hx1 ↦ ⟨hx1, ?_⟩⟩
  subst hx1
  simp [mem_fixedPointsOn_iff, Function.IsFixedPt, benchT₂_apply]
  norm_num

/-- Algebraic equivalence (`\label{cond-antest}`) rewriting the comparison condition
`\label{cond:I-IM-a}` in terms of $a_n$ for $\alpha_1 \in [0, 1)$, $\alpha_2 \ge 0$,
$a_n \in [0, 1]$, and $b_n \ge 0$. -/
theorem cond_antest_iff {α₁ α₂ a b : ℝ} (hα₁ : α₁ ∈ Set.Ico (0 : ℝ) 1) (hα₂ : 0 ≤ α₂)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) :
    b ≤ (1 - α₁) * a / (1 + α₂ * (1 - a + α₁ * a)) ↔
      (1 + α₂) * b / ((1 - α₁) * (1 + α₂ * b)) ≤ a := by
  have h1a : 0 < 1 - α₁ := sub_pos.mpr hα₁.2
  have h1ab : 0 < 1 + α₂ * b := by linarith [mul_nonneg hα₂ hb]
  have h0 : 0 ≤ 1 - a + α₁ * a := by linarith [ha.2, mul_nonneg hα₁.1 ha.1]
  have hden1 : 0 < 1 + α₂ * (1 - a + α₁ * a) := by linarith [mul_nonneg hα₂ h0]
  have hden2 : 0 < (1 - α₁) * (1 + α₂ * b) := mul_pos h1a h1ab
  rw [le_div_iff₀ hden1, div_le_iff₀ hden2]
  constructor <;> intro h <;> nlinarith

/-- Necessary upper bound on $b_n$ implied by `\label{cond-antest}` and $a_n \le 1$. -/
theorem le_of_cond_antest {α₁ α₂ a b : ℝ} (hα₁ : α₁ ∈ Set.Ico (0 : ℝ) 1) (hα₂ : 0 ≤ α₂)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b)
    (hle : b ≤ (1 - α₁) * a / (1 + α₂ * (1 - a + α₁ * a))) :
    b ≤ (1 - α₁) / (1 + α₁ * α₂) := by
  have h1 := (cond_antest_iff hα₁ hα₂ ha hb).mp hle
  have hden1 : 0 < (1 - α₁) * (1 + α₂ * b) :=
    mul_pos (sub_pos.mpr hα₁.2) (by linarith [mul_nonneg hα₂ hb])
  have hmul : (1 + α₂) * b ≤ (1 - α₁) * (1 + α₂ * b) := by
    calc (1 + α₂) * b = ((1 + α₂) * b / ((1 - α₁) * (1 + α₂ * b))) *
            ((1 - α₁) * (1 + α₂ * b)) := (div_mul_cancel₀ _ hden1.ne').symm
      _ ≤ a * ((1 - α₁) * (1 + α₂ * b)) := mul_le_mul_of_nonneg_right h1 hden1.le
      _ ≤ 1 * ((1 - α₁) * (1 + α₂ * b)) := mul_le_mul_of_nonneg_right ha.2 hden1.le
      _ = (1 - α₁) * (1 + α₂ * b) := one_mul _
  have hden2 : 0 < 1 + α₁ * α₂ := by linarith [mul_nonneg hα₁.1 hα₂]
  rw [le_div_iff₀ hden2]
  nlinarith

/-- Joint intended-domain benchmark verification (`\label{T1T2}`, `\label{alpha12}`): with
$\Omega = [1/4, 3]$, $\alpha_1 = 1/2$, $\alpha_2 = 1/5$, $x_0 = 2$, $x^* = 1$,
$a_n = \frac{n + 10}{2n + 19}$, and $b_n = \frac{1}{5}$, convergence of both schemes, two-sided
logarithmic rate bounds, and faster convergence of modified Ishikawa hold simultaneously on
`(benchT₁, benchT₂)`. -/
theorem section5_benchmark_convergence :
    let α₁ : ℝ := 1 / 2
    let α₂ : ℝ := 1 / 5
    let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 10) / (2 * (n : ℝ) + 19)
    let b : ℕ → ℝ := fun _ ↦ 1 / 5
    let T₁ := benchT₁ α₁
    let T₂ := benchT₂ α₂
    IsNonexpansiveWithOn benchOmega α₁ T₁ ∧
      IsNonexpansiveWithOn benchOmega α₂ T₂ ∧
      (1 : ℝ) ∈ commonFixedPointsOn benchOmega T₁ T₂ ∧
      Tendsto (iterSeq (ishikawaStep a b) T₁ T₂ 2) atTop (𝓝 1) ∧
      Tendsto (iterSeq (modifiedIshikawaStep a b) T₁ T₂ 2) atTop (𝓝 1) ∧
      SeqEquiv
        (fun n ↦ Real.log (convRatio (iterSeq (ishikawaStep a b) T₁ T₂ 2 (n + 1)) 2 1)⁻¹)
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), b k) ∧
      SeqEquiv
        (fun n ↦
          Real.log (convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ 2 (n + 1)) 2 1)⁻¹)
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), (a k + b k)) ∧
      ConvergesFaster (iterSeq (modifiedIshikawaStep a b) T₁ T₂ 2)
        (iterSeq (ishikawaStep a b) T₁ T₂ 2) 1 := by
  dsimp only
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 10) / (2 * (n : ℝ) + 19)
  let b : ℕ → ℝ := fun _ ↦ 1 / 5
  have hα₁ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hα₂ : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hT₁ : IsNonexpansiveWithOn benchOmega (1 / 2) (benchT₁ (1 / 2)) :=
    isNonexpansiveWithOn_benchT₁ hα₁
  have hT₂ : IsNonexpansiveWithOn benchOmega (1 / 5) (benchT₂ (1 / 5)) :=
    isNonexpansiveWithOn_benchT₂ hα₂
  have hfp : (1 : ℝ) ∈ commonFixedPointsOn benchOmega (benchT₁ (1 / 2)) (benchT₂ (1 / 5)) := by
    rw [commonFixedPointsOn_benchT₁_benchT₂ hα₁]
    rfl
  have hx₀ : (2 : ℝ) ∈ benchOmega := by norm_num [benchOmega]
  have ha_lo : ∀ k : ℕ, 1 / 2 ≤ a k := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hden : 0 < 2 * (k : ℝ) + 19 := by linarith
    exact (le_div_iff₀ hden).mpr (by linarith)
  have ha_hi : ∀ k : ℕ, a k ≤ 10 / 19 := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hden : 0 < 2 * (k : ℝ) + 19 := by linarith
    exact (div_le_iff₀ hden).mpr (by linarith)
  have ha_mem : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by linarith [ha_lo k], (ha_hi k).trans (by norm_num)⟩
  have hb_mem : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by norm_num [b]
  have hsum_b : ¬ Summable b := fun hs ↦ by
    have h0 : (1 / 5 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
    norm_num at h0
  have hsum_ab : ¬ Summable (fun k ↦ a k + b k) := fun hs ↦ by
    apply hsum_b
    exact Summable.of_nonneg_of_le (fun k ↦ (hb_mem k).1)
      (fun k ↦ le_add_of_nonneg_left (ha_mem k).1) hs
  have hcomp_le : ∀ k : ℕ, b k ≤ (1 - 1 / 2) * a k / (1 + 1 / 5 * (1 - a k + 1 / 2 * a k)) :=
    fun k ↦ by
      rw [cond_antest_iff (by norm_num) (by norm_num) (ha_mem k) (hb_mem k).1]
      have h1 : (1 + 1 / 5 : ℝ) * b k / ((1 - 1 / 2) * (1 + 1 / 5 * b k)) = 6 / 13 := by
        dsimp [b]; norm_num
      rw [h1]
      exact (by norm_num : (6 / 13 : ℝ) ≤ 1 / 2).trans (ha_lo k)
  refine ⟨hT₁, hT₂, hfp,
    tendsto_ishikawa_of_lt_one convex_benchOmega (by norm_num) ha_mem hb_mem hT₁ hT₂ hx₀ hfp
      hsum_b,
    tendsto_modifiedIshikawa_of_not_summable convex_benchOmega (by norm_num)
      (by norm_num) ha_mem hb_mem hT₁ hT₂ hx₀ hfp hsum_ab,
    seqEquiv_log_inv_convRatio_ishikawa convex_benchOmega (by norm_num)
      (ε := 1 / 2) (by norm_num) ha_mem hb_mem (fun k ↦ ?_) hT₁ hT₂ hx₀ hfp (by norm_num),
    seqEquiv_log_inv_convRatio_modifiedIshikawa convex_benchOmega (by norm_num)
      (by norm_num) (ε := 1 / 5) (by norm_num) ha_mem hb_mem (fun k ↦ ?_) (fun k ↦ ?_)
      hT₁ hT₂ hx₀ hfp (by norm_num),
    convergesFaster_modifiedIshikawa_ishikawa convex_benchOmega (by norm_num) ha_mem hb_mem
      hsum_b hcomp_le hT₁ hT₂ hx₀ hfp⟩
  · have hden : 0 < 1 + (1 / 5 : ℝ) * (1 - a k + 1 / 2 * a k) := by
      have : 0 ≤ 1 - a k + (1 / 2 : ℝ) * a k := by linarith [(ha_mem k).1, (ha_mem k).2]
      linarith
    refine (le_div_iff₀ hden).mpr ?_
    have h1 : 1 - a k + (1 / 2 : ℝ) * a k ≤ 1 := by linarith [(ha_mem k).1]
    dsimp [b]
    linarith
  · exact (ha_hi k).trans (by norm_num)
  · dsimp [b]; norm_num

/-- Benchmark parameter family `\label{eq:n_a}` ($a_n = \frac{n + 3}{2n + 3}$, $b_n = \frac{1}{5}$):
verifies convergence of both schemes, the Ishikawa logarithmic rate `\label{Rate-I}`, and faster
convergence `\label{cond:I-IM-a}` on `(benchT₁ (1 / 2), benchT₂ (1 / 5))`. -/
theorem section5_ishikawa_eq_na :
    let α₁ : ℝ := 1 / 2
    let α₂ : ℝ := 1 / 5
    let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 3) / (2 * (n : ℝ) + 3)
    let b : ℕ → ℝ := fun _ ↦ 1 / 5
    let T₁ := benchT₁ α₁
    let T₂ := benchT₂ α₂
    Tendsto (iterSeq (ishikawaStep a b) T₁ T₂ 2) atTop (𝓝 1) ∧
      Tendsto (iterSeq (modifiedIshikawaStep a b) T₁ T₂ 2) atTop (𝓝 1) ∧
      SeqEquiv
        (fun n ↦ Real.log (convRatio (iterSeq (ishikawaStep a b) T₁ T₂ 2 (n + 1)) 2 1)⁻¹)
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), b k) ∧
      ConvergesFaster (iterSeq (modifiedIshikawaStep a b) T₁ T₂ 2)
        (iterSeq (ishikawaStep a b) T₁ T₂ 2) 1 := by
  dsimp only
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 3) / (2 * (n : ℝ) + 3)
  let b : ℕ → ℝ := fun _ ↦ 1 / 5
  have hα₁ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hα₂ : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hT₁ := isNonexpansiveWithOn_benchT₁ hα₁
  have hT₂ := isNonexpansiveWithOn_benchT₂ hα₂
  have hfp : (1 : ℝ) ∈ commonFixedPointsOn benchOmega (benchT₁ (1 / 2)) (benchT₂ (1 / 5)) := by
    rw [commonFixedPointsOn_benchT₁_benchT₂ hα₁]
    rfl
  have hx₀ : (2 : ℝ) ∈ benchOmega := by norm_num [benchOmega]
  have ha_mem : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hden : 0 < 2 * (k : ℝ) + 3 := by linarith
    exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
  have hb_mem : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by norm_num [b]
  have hsum_b : ¬ Summable b := fun hs ↦ by
    have h0 : (1 / 5 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
    norm_num at h0
  have hsum_ab : ¬ Summable (fun k ↦ a k + b k) := fun hs ↦
    hsum_b (Summable.of_nonneg_of_le (fun k ↦ (hb_mem k).1)
      (fun k ↦ le_add_of_nonneg_left (ha_mem k).1) hs)
  have ha_ge_half : ∀ k : ℕ, 1 / 2 ≤ a k := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hden : 0 < 2 * (k : ℝ) + 3 := by linarith
    exact (le_div_iff₀ hden).mpr (by linarith)
  have hcomp_le : ∀ k : ℕ, b k ≤ (1 - 1 / 2) * a k / (1 + 1 / 5 * (1 - a k + 1 / 2 * a k)) :=
    fun k ↦ by
      rw [cond_antest_iff (by norm_num) (by norm_num) (ha_mem k) (hb_mem k).1]
      have h1 : (1 + 1 / 5 : ℝ) * b k / ((1 - 1 / 2) * (1 + 1 / 5 * b k)) = 6 / 13 := by
        dsimp [b]; norm_num
      rw [h1]
      exact (by norm_num : (6 / 13 : ℝ) ≤ 1 / 2).trans (ha_ge_half k)
  refine ⟨tendsto_ishikawa_of_lt_one convex_benchOmega (by norm_num) ha_mem hb_mem hT₁ hT₂ hx₀
      hfp hsum_b,
    tendsto_modifiedIshikawa_of_not_summable convex_benchOmega (by norm_num) (by norm_num) ha_mem
      hb_mem hT₁ hT₂ hx₀ hfp hsum_ab,
    seqEquiv_log_inv_convRatio_ishikawa convex_benchOmega (by norm_num) (ε := 1 / 2) (by norm_num)
      ha_mem hb_mem (fun k ↦ ?_) hT₁ hT₂ hx₀ hfp (by norm_num),
    convergesFaster_modifiedIshikawa_ishikawa convex_benchOmega (by norm_num) ha_mem hb_mem
      hsum_b hcomp_le hT₁ hT₂ hx₀ hfp⟩
  have hden : 0 < 1 + (1 / 5 : ℝ) * (1 - a k + 1 / 2 * a k) := by
    have : 0 ≤ 1 - a k + (1 / 2 : ℝ) * a k := by linarith [(ha_mem k).1, (ha_mem k).2]
    linarith
  refine (le_div_iff₀ hden).mpr ?_
  have h1 : 1 - a k + (1 / 2 : ℝ) * a k ≤ 1 := by linarith [(ha_mem k).1]
  dsimp [b]
  linarith

end Section5Benchmarks

end Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds
