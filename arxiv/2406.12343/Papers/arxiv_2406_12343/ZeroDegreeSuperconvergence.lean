module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v1,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12343.ZeroDegreeCellDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Zero-Degree Iterated Superconvergence on `[0, 1]`

This module completes the `r = 0` (piecewise-constant midpoint collocation) case of Proposition 3
(`\label{p3}`, lines 695--758) of Rakshit, Shukla, and Rane (`arXiv:2406.12343v1`): for any
$C^\alpha$ Green's function type kernel `(κ₁, κ₂)` with `3 ≤ α` and any $x \in C^2([0, 1])$,
$$\lVert K (I - P_{n, 0}) K (I - P_{n, 0}) x \rVert_\infty \le
  22 C_{1,3}^2 \lVert x \rVert_{2, \infty} h^4 = O(h^4).$$

The proof cancels the diagonal derivative jump in $w := K (I - P_{n, 0}) x$: at the cell midpoint
$m_k$, $(x - P_{n, 0} x)(m_k) = 0$ so $w''_{\mathrm{cell}}(m_k) = O(h^2)$ by
`midpoint_secondDeriv_bound`, while $w''_{\mathrm{cell}}(t) = A_k (t - m_k) + O(h^2)$ on
$[t_k, t_{k+1}]$. Subtracting the odd cubic $q_k(t) := w'(m_k)(t - m_k) + \frac{1}{6} A_k
(t - m_k)^3$ on off-diagonal cells yields $O(h^5)$ per cell ($O(h^4)$ summed over $n - 1$ cells),
while the single diagonal cell contributes $O(h^4)$.

## Main declarations

All declarations below belong to `namespace Papers.arxiv_2406_12343`:

* `norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero_le`,
  `isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero`,
  `isBigO_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero`:
  explicit $O(h^4)$ bound and asymptotic decay of $K (I - P_{n, 0}) K (I - P_{n, 0}) x$ at $r = 0$.
* `isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_cases`:
  unified Proposition 3 asymptotic decay ($O(h^{2r+3})$ for $1 \le r$ and $O(h^4)$
  for $r = 0$).

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v1`), Section 3:
  - `\label{p3}` (lines 695--758): iterated smoothing bound $K (I - P_n) K (I - P_n) x = O(h^4)$
    for $r = 0$ and $x \in C^2([0, 1])$, and unified statement across $r \ge 0$.

## Formalization Notes

* `\label{p3}` (`GR-AR-SS_F.tex`, line 696) states $x \in C^{2r+1}([0, 1])$ for all $r \ge 0$, which
  reads $x \in C^1([0, 1])$ when $r = 0$, whereas its proof (line 753) assumes $x \in C^2([0, 1])$.
  Here we prove the repaired $r = 0$ claim under $x \in C^2([0, 1])$ (and `3 ≤ α`); a concrete $C^1$
  counterexample to the literal $r = 0$ statement is proved in
  `Papers.arxiv_2406_12343.ZeroDegreeCounterexample`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal Polynomial

namespace Papers.arxiv_2406_12343

private lemma norm_integral_cell_diag_le {α n : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α) (hn : 0 < n)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1))
    (i : Fin n) (s : Set.Icc (0 : ℝ) 1) :
    let u := continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)
    let w := greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge u
    ‖∫ t in (uniformGridNode n i.val)..(uniformGridNode n (i.val + 1)),
        greenGlue κ₁ κ₂ (s.1, t) *
          (continuousToLpInftyIcc w - piecewiseInterpProj n 0 (continuousToLpInftyIcc w)) t‖ ≤
      (greenConstC13 κ₁ κ₂) ^ 2 * cNormIcc 2 (Set.IccExtend zero_le_one x) *
        (meshStep n) ^ 4 := by
  intro u w
  let a := uniformGridNode n i.val
  let b := uniformGridNode n (i.val + 1)
  let m := uniformMidpoint n i
  let C13 := greenConstC13 κ₁ κ₂
  let Cx := cNormIcc 2 (Set.IccExtend zero_le_one x)
  have hC13 : 0 ≤ C13 := greenConstC13_nonneg κ₁ κ₂
  have hCx : 0 ≤ Cx := cNormIcc_nonneg 2 _
  have hab : a ≤ b := (uniformGridNode_lt_succ hn i.val).le
  have hba : b - a = meshStep n := uniformGridNode_succ_sub hn i.val
  have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← uniformSubinterval_def]; exact uniformSubinterval_subset_Icc n i
  have hm_ab : m ∈ Set.Icc a b :=
    mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n i)
  have hw_c1 : ContDiffOn ℝ 1 (Set.IccExtend zero_le_one w) (Set.Icc (0 : ℝ) 1) :=
    contDiffOn_one_greenFredholmFromLpCLM hκ (by omega) u
  have hw_deriv := derivSupNormIcc_one_greenFredholmFromLpCLM_sub_piecewiseInterpProj_zero_le
    hκ (by omega) hn hx
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, ← uniformSubinterval_def]
  let w_lp := continuousToLpInftyIcc w
  have hae_w : (fun t ↦ greenGlue κ₁ κ₂ (s.1, t) * (w_lp - piecewiseInterpProj n 0 w_lp) t)
      =ᵐ[volume.restrict (uniformSubinterval n i)]
      fun t ↦ greenGlue κ₁ κ₂ (s.1, t) *
        (Set.IccExtend zero_le_one w t - Set.IccExtend zero_le_one w m) := by
    filter_upwards [ae_eq_sub_piecewiseInterpProj_zero i w] with t ht
    rw [ht]
  have hae_bd : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n i)),
      ‖greenGlue κ₁ κ₂ (s.1, t) * (w_lp - piecewiseInterpProj n 0 w_lp) t‖ ≤
        C13 ^ 2 * Cx * (meshStep n) ^ 3 := by
    have hmem : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n i)), t ∈ uniformSubinterval n i :=
      ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
    filter_upwards [hae_w, hmem] with t ht ht_mem
    have ht_ab : t ∈ Set.Icc a b := mem_uniformSubinterval_iff.mp ht_mem
    have hsub_tm : Set.Icc (min t m) (max t m) ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦
      hsub_ab ⟨(le_min ht_ab.1 hm_ab.1).trans hz.1, hz.2.trans (max_le ht_ab.2 hm_ab.2)⟩
    have hw_mvt : |Set.IccExtend zero_le_one w t - Set.IccExtend zero_le_one w m| ≤
        (2 * greenConstC1 κ₁ κ₂ * Cx * (meshStep n) ^ 2) * |t - m| :=
      abs_sub_of_hasDerivWithinAt_Icc_le
        (fun z hz ↦ ((hw_c1.differentiableOn one_ne_zero z (hsub_tm hz)).hasDerivWithinAt).mono
          hsub_tm)
        (fun z hz ↦ by
          have hb := abs_iteratedDerivWithin_le_derivSupNormIcc hw_c1 le_rfl (hsub_tm hz)
          rw [iteratedDerivWithin_one] at hb
          exact hb.trans hw_deriv)
    have htm_le : |t - m| ≤ meshStep n / 2 := by
      have hm_eq := uniformMidpoint_eq_add_half_meshStep n i
      exact abs_le.mpr ⟨by linarith [ht_ab.1], by linarith [ht_ab.2, hba]⟩
    have hdiff_le : |Set.IccExtend zero_le_one w t - Set.IccExtend zero_le_one w m| ≤
        C13 * Cx * (meshStep n) ^ 3 := by
      have hc1 : greenConstC1 κ₁ κ₂ ≤ C13 := greenConstC1_le_greenConstC13 κ₁ κ₂
      calc |Set.IccExtend zero_le_one w t - Set.IccExtend zero_le_one w m|
          ≤ (2 * C13 * Cx * (meshStep n) ^ 2) * (meshStep n / 2) :=
            hw_mvt.trans (mul_le_mul (by gcongr) htm_le (abs_nonneg _) (by positivity))
        _ = C13 * Cx * (meshStep n) ^ 3 := by ring
    have hκ_bd : |greenGlue κ₁ κ₂ (s.1, t)| ≤ C13 :=
      abs_greenGlue_le_greenConstC13 hκ (p := (s.1, t)) ⟨s.2, hsub_ab ht_ab⟩
    rw [Real.norm_eq_abs, ht, abs_mul]
    exact (mul_le_mul hκ_bd hdiff_le (abs_nonneg _) hC13).trans_eq (by ring)
  have hle := norm_setIntegral_le_of_norm_le_const_ae
    (by rw [uniformSubinterval_def, Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hae_bd
  have hvol : volume.real (uniformSubinterval n i) = meshStep n := by
    rw [uniformSubinterval_def, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hba]
  rw [hvol] at hle
  exact hle.trans_eq (by ring)

private lemma norm_integral_cell_offdiag_le {α n : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α) (hn : 0 < n)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1))
    {i k : Fin n} (hki : k ≠ i) (s : Set.Icc (0 : ℝ) 1)
    (hs_cell : s.1 ∈ uniformSubinterval n i) :
    let u := continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)
    let w := greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge u
    ‖∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)),
        greenGlue κ₁ κ₂ (s.1, t) *
          (continuousToLpInftyIcc w - piecewiseInterpProj n 0 (continuousToLpInftyIcc w)) t‖ ≤
      2 * (greenConstC13 κ₁ κ₂) ^ 2 * cNormIcc 2 (Set.IccExtend zero_le_one x) *
        (meshStep n) ^ 5 := by
  intro u w
  let a := uniformGridNode n k.val
  let b := uniformGridNode n (k.val + 1)
  let m := uniformMidpoint n k
  let C13 := greenConstC13 κ₁ κ₂
  let xExt := Set.IccExtend zero_le_one x
  let Cx := cNormIcc 2 xExt
  have hC13 : 0 ≤ C13 := greenConstC13_nonneg κ₁ κ₂
  have hCx : 0 ≤ Cx := cNormIcc_nonneg 2 xExt
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  have hab : a ≤ b := (uniformGridNode_lt_succ hn k.val).le
  have hba : b - a = meshStep n := uniformGridNode_succ_sub hn k.val
  have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← uniformSubinterval_def]; exact uniformSubinterval_subset_Icc n k
  have hm_ab : m ∈ Set.Icc a b :=
    mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n k)
  have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 := hsub_ab hm_ab
  let wExt := Set.IccExtend zero_le_one w
  let w' := derivWithin wExt (Set.Icc (0 : ℝ) 1)
  let A : ℝ := greenJumpCoeff κ₁ κ₂ m * derivWithin xExt (Set.Icc (0 : ℝ) 1) m
  let q : ℝ → ℝ := fun t ↦ w' m * (t - m) + (1 / 6 : ℝ) * A * (t - m) ^ 3
  let r_rem : ℝ → ℝ := fun t ↦ wExt t - wExt m - q t
  have hw_c1 : ContDiffOn ℝ 1 wExt (Set.Icc (0 : ℝ) 1) :=
    contDiffOn_one_greenFredholmFromLpCLM hκ (by omega) u
  have hw_deriv := derivSupNormIcc_one_greenFredholmFromLpCLM_sub_piecewiseInterpProj_zero_le
    hκ (by omega) hn hx
  have hu_norm := norm_sub_piecewiseInterpProj_zero_le_cNormIcc hn hx
  have hA_bd : |A| ≤ 2 * C13 * Cx := by
    have hc := abs_greenJumpCoeff_le hκ (by omega) hm_Icc
    have hdx := abs_iteratedDerivWithin_le_cNormIcc hx (by omega : 1 ≤ 2) hm_Icc
    rw [iteratedDerivWithin_one] at hdx
    rw [abs_mul]
    exact (mul_le_mul hc hdx (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hw'm_bd : |w' m| ≤ 2 * C13 * Cx * (meshStep n) ^ 2 := by
    have hb := abs_iteratedDerivWithin_le_derivSupNormIcc hw_c1 le_rfl hm_Icc
    rw [iteratedDerivWithin_one] at hb
    have hc1 : greenConstC1 κ₁ κ₂ ≤ C13 := greenConstC1_le_greenConstC13 κ₁ κ₂
    exact hb.trans (hw_deriv.trans (by gcongr))
  have hr_dd : ∀ t ∈ Set.Icc a b,
      |greenJumpCoeff κ₁ κ₂ t * (xExt t - xExt m) + greenSecondDerivTerm κ₁ κ₂ u t -
        A * (t - m)| ≤ 5 * C13 * Cx * (meshStep n) ^ 2 := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := hsub_ab ht
    have htm_le : |t - m| ≤ meshStep n / 2 := by
      have hm_eq := uniformMidpoint_eq_add_half_meshStep n k
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2, hba]⟩
    obtain ⟨hx_lip, hx_quad⟩ := abs_iccExtend_sub_linear_le hx ht_Icc hm_Icc
    have hc_lip := abs_greenJumpCoeff_sub_le hκ (by omega) ht_Icc hm_Icc
    have hc_bd := abs_greenJumpCoeff_le hκ (by omega) hm_Icc
    have ht1 : |(greenJumpCoeff κ₁ κ₂ t - greenJumpCoeff κ₁ κ₂ m) * (xExt t - xExt m)| ≤
        C13 * Cx * (meshStep n) ^ 2 := by
      rw [abs_mul]
      calc |greenJumpCoeff κ₁ κ₂ t - greenJumpCoeff κ₁ κ₂ m| * |xExt t - xExt m|
          ≤ (4 * C13 * (meshStep n / 2)) * (Cx * (meshStep n / 2)) :=
            mul_le_mul (hc_lip.trans (mul_le_mul_of_nonneg_left htm_le (by positivity)))
              (hx_lip.trans (mul_le_mul_of_nonneg_left htm_le hCx)) (abs_nonneg _) (by positivity)
        _ = C13 * Cx * (meshStep n) ^ 2 := by ring
    have ht2 : |greenJumpCoeff κ₁ κ₂ m *
        (xExt t - xExt m - derivWithin xExt (Set.Icc (0 : ℝ) 1) m * (t - m))| ≤
        (1 / 2 : ℝ) * C13 * Cx * (meshStep n) ^ 2 := by
      rw [abs_mul]
      have hsq : |t - m| ^ 2 ≤ (meshStep n / 2) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (t - m), htm_le]) htm_le
      calc |greenJumpCoeff κ₁ κ₂ m| *
            |xExt t - xExt m - derivWithin xExt (Set.Icc (0 : ℝ) 1) m * (t - m)|
          ≤ (2 * C13) * (Cx * (meshStep n / 2) ^ 2) :=
            mul_le_mul hc_bd (hx_quad.trans (mul_le_mul_of_nonneg_left hsq hCx))
              (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * C13 * Cx * (meshStep n) ^ 2 := by ring
    have hm_sec : |greenSecondDerivTerm κ₁ κ₂ u m| ≤ 2 * C13 * Cx * (meshStep n) ^ 2 := by
      rw [greenSecondDerivTerm_def]
      exact midpoint_secondDeriv_bound hκ hα hn hx k
    have hsec_sub : |greenSecondDerivTerm κ₁ κ₂ u t - greenSecondDerivTerm κ₁ κ₂ u m| ≤
        (3 / 2 : ℝ) * C13 * Cx * (meshStep n) ^ 2 := by
      have h1 := abs_greenSecondDerivTerm_sub_le hκ hα u ht_Icc hm_Icc
      calc |greenSecondDerivTerm κ₁ κ₂ u t - greenSecondDerivTerm κ₁ κ₂ u m|
          ≤ 3 * C13 * (Cx * meshStep n) * (meshStep n / 2) :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu_norm (by positivity))
              htm_le (abs_nonneg _) (by positivity))
        _ = (3 / 2 : ℝ) * C13 * Cx * (meshStep n) ^ 2 := by ring
    have ht3 : |greenSecondDerivTerm κ₁ κ₂ u t| ≤ (7 / 2 : ℝ) * C13 * Cx * (meshStep n) ^ 2 := by
      calc |greenSecondDerivTerm κ₁ κ₂ u t|
          = |(greenSecondDerivTerm κ₁ κ₂ u t - greenSecondDerivTerm κ₁ κ₂ u m) +
              greenSecondDerivTerm κ₁ κ₂ u m| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hsec_sub hm_sec)
        _ = (7 / 2 : ℝ) * C13 * Cx * (meshStep n) ^ 2 := by ring
    have hsplit : greenJumpCoeff κ₁ κ₂ t * (xExt t - xExt m) + greenSecondDerivTerm κ₁ κ₂ u t -
        A * (t - m) =
        (greenJumpCoeff κ₁ κ₂ t - greenJumpCoeff κ₁ κ₂ m) * (xExt t - xExt m) +
        greenJumpCoeff κ₁ κ₂ m *
          (xExt t - xExt m - derivWithin xExt (Set.Icc (0 : ℝ) 1) m * (t - m)) +
        greenSecondDerivTerm κ₁ κ₂ u t := by dsimp [A]; ring
    rw [hsplit]
    calc |(_ + _) + _| ≤ (|_| + |_|) + |_| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (C13 * Cx * (meshStep n) ^ 2 + (1 / 2 : ℝ) * C13 * Cx * (meshStep n) ^ 2) +
            (7 / 2 : ℝ) * C13 * Cx * (meshStep n) ^ 2 := add_le_add (add_le_add ht1 ht2) ht3
      _ = 5 * C13 * Cx * (meshStep n) ^ 2 := by ring
  let r' : ℝ → ℝ := fun t ↦ w' t - (w' m + (1 / 2 : ℝ) * A * (t - m) ^ 2)
  have hr'_bd : ∀ t ∈ Set.Icc a b, |r' t| ≤ (5 / 2 : ℝ) * C13 * Cx * (meshStep n) ^ 3 :=
    fun t ht ↦ by
      have hsub_tm : Set.Icc (min t m) (max t m) ⊆ Set.Icc a b := fun z hz ↦
        ⟨(le_min ht.1 hm_ab.1).trans hz.1, hz.2.trans (max_le ht.2 hm_ab.2)⟩
      have hrm : r' m = 0 := by simp [r']
      have hd := abs_sub_of_hasDerivWithinAt_Icc_le
        (g := r') (g' := fun z ↦ greenJumpCoeff κ₁ κ₂ z * (xExt z - xExt m) +
          greenSecondDerivTerm κ₁ κ₂ u z - A * (z - m))
        (u := t) (v := m) (M := 5 * C13 * Cx * (meshStep n) ^ 2)
        (fun z hz ↦ by
          have hz_ab := hsub_tm hz
          have hd1 := (hasDerivWithinAt_derivWithin_greenFredholmFromLpCLM_cell hκ (by omega)
            hn k x hz_ab).mono hsub_tm
          have hd2_at : HasDerivAt (fun y ↦ w' m + (1 / 2 : ℝ) * A * (y - m) ^ 2)
              (A * (z - m)) z := by
            have hlin : HasDerivAt (fun y ↦ y - m) 1 z :=
              ((hasDerivAt_id z).sub_const m).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun _ ↦ rfl)
            have hmul := (hlin.fun_mul hlin).const_mul ((1 / 2 : ℝ) * A)
            exact ((hmul.const_add (w' m)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)).congr_deriv (by ring)
          exact hd1.fun_sub hd2_at.hasDerivWithinAt)
        (fun z hz ↦ hr_dd z (hsub_tm hz))
      rw [hrm, sub_zero] at hd
      have htm_le : |t - m| ≤ meshStep n / 2 := by
        have hm_eq := uniformMidpoint_eq_add_half_meshStep n k
        exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2, hba]⟩
      exact (hd.trans (mul_le_mul_of_nonneg_left htm_le (by positivity))).trans_eq (by ring)
  have hr_bd : ∀ t ∈ Set.Icc a b, |r_rem t| ≤ (5 / 4 : ℝ) * C13 * Cx * (meshStep n) ^ 4 :=
    fun t ht ↦ by
      have hsub_tm : Set.Icc (min t m) (max t m) ⊆ Set.Icc a b := fun z hz ↦
        ⟨(le_min ht.1 hm_ab.1).trans hz.1, hz.2.trans (max_le ht.2 hm_ab.2)⟩
      have hrm : r_rem m = 0 := by simp [r_rem, q]
      have hd := abs_sub_of_hasDerivWithinAt_Icc_le
        (g := r_rem) (g' := r') (u := t) (v := m)
        (M := (5 / 2 : ℝ) * C13 * Cx * (meshStep n) ^ 3)
        (fun z hz ↦ by
          have hz_Icc : z ∈ Set.Icc (0 : ℝ) 1 := hsub_ab (hsub_tm hz)
          have hd1 : HasDerivWithinAt (fun y ↦ wExt y - wExt m) (w' z)
              (Set.Icc (min t m) (max t m)) z :=
            (((hw_c1.differentiableOn one_ne_zero z hz_Icc).hasDerivWithinAt).mono
              (hsub_tm.trans hsub_ab)).sub_const (wExt m)
          have hd2_at : HasDerivAt q (w' m + (1 / 2 : ℝ) * A * (z - m) ^ 2) z := by
            have hlin : HasDerivAt (fun y ↦ y - m) 1 z :=
              ((hasDerivAt_id z).sub_const m).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun _ ↦ rfl)
            have hcub := (hlin.fun_mul (hlin.fun_mul hlin)).const_mul ((1 / 6 : ℝ) * A)
            have hmul := (hlin.const_mul (w' m)).fun_add hcub
            exact (hmul.congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun y ↦ by dsimp [q]; ring)).congr_deriv (by ring)
          exact hd1.fun_sub hd2_at.hasDerivWithinAt)
        (fun z hz ↦ hr'_bd z (hsub_tm hz))
      rw [hrm, sub_zero] at hd
      have htm_le : |t - m| ≤ meshStep n / 2 := by
        have hm_eq := uniformMidpoint_eq_add_half_meshStep n k
        exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2, hba]⟩
      exact (hd.trans (mul_le_mul_of_nonneg_left htm_le (by positivity))).trans_eq (by ring)
  have hq_bd : ∀ t ∈ Set.Icc a b, |q t| ≤ (25 / 24 : ℝ) * C13 * Cx * (meshStep n) ^ 3 :=
    fun t ht ↦ by
      have htm_le : |t - m| ≤ meshStep n / 2 := by
        have hm_eq := uniformMidpoint_eq_add_half_meshStep n k
        exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2, hba]⟩
      have hq1 : |w' m * (t - m)| ≤ C13 * Cx * (meshStep n) ^ 3 := by
        rw [abs_mul]
        exact (mul_le_mul hw'm_bd htm_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hq2 : |(1 / 6 : ℝ) * A * (t - m) ^ 3| ≤ (1 / 24 : ℝ) * C13 * Cx * (meshStep n) ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6), abs_pow]
        have hcub : |t - m| ^ 3 ≤ (meshStep n / 2) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) htm_le 3
        calc (1 / 6 : ℝ) * |A| * |t - m| ^ 3
            ≤ (1 / 6 : ℝ) * (2 * C13 * Cx) * (meshStep n / 2) ^ 3 := by gcongr
          _ = (1 / 24 : ℝ) * C13 * Cx * (meshStep n) ^ 3 := by ring
      dsimp [q]
      calc |w' m * (t - m) + (1 / 6 : ℝ) * A * (t - m) ^ 3|
          ≤ _ := abs_add_le _ _
        _ ≤ C13 * Cx * (meshStep n) ^ 3 + (1 / 24 : ℝ) * C13 * Cx * (meshStep n) ^ 3 :=
            add_le_add hq1 hq2
        _ = (25 / 24 : ℝ) * C13 * Cx * (meshStep n) ^ 3 := by ring
  have hκ_lip : ∀ t ∈ Set.Icc a b, |greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s.1, m)| ≤
      (1 / 2 : ℝ) * C13 * meshStep n := fun t ht ↦ by
    have htm_le : |t - m| ≤ meshStep n / 2 := by
      have hm_eq := uniformMidpoint_eq_add_half_meshStep n k
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2, hba]⟩
    have hsub_tm : Set.Icc (min t m) (max t m) ⊆ Set.Icc a b := fun z hz ↦
      ⟨(le_min ht.1 hm_ab.1).trans hz.1, hz.2.trans (max_le ht.2 hm_ab.2)⟩
    have hdiff : |greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s.1, m)| ≤ C13 * |t - m| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hki) with hlt | hlt
      · have hbs : b ≤ s.1 :=
          (monotone_uniformGridNode n (Nat.succ_le_of_lt hlt)).trans
            (mem_uniformSubinterval_iff.mp hs_cell).1
        rw [greenGlue_of_snd_le_fst (ht.2.trans hbs),
          greenGlue_of_snd_le_fst (hm_ab.2.trans hbs)]
        exact abs_sub_of_hasDerivWithinAt_Icc_le
          (g := fun z ↦ κ₁ (s.1, z)) (g' := fun z ↦ partialDeriv2D 0 1 κ₁ lowerTriangle (s.1, z))
          (fun z hz ↦ by
            have hz_ab := hsub_tm hz
            have hz_Icc := hsub_ab hz_ab
            simpa [partialDeriv2D_zero_zero] using
              (hasDerivWithinAt_partialDeriv2D_lowerTriangle_snd hκ.1 (j := 0) (k := 0)
                (by omega) s.2 ⟨hz_Icc.1, hz_ab.2.trans hbs⟩).mono
                fun q hq ↦ ⟨(hsub_ab (hsub_tm hq)).1, (hsub_tm hq).2.trans hbs⟩)
          (fun z hz ↦ by
            have hz_ab := hsub_tm hz
            exact abs_partialDeriv2D_lowerTriangle_le_greenConstC13 κ₁ κ₂ hκ.1
              (j := 0) (k := 1) (by norm_num) (by norm_num) (by omega)
              ⟨(hsub_ab hz_ab).1, hz_ab.2.trans hbs, s.2.2⟩)
      · have hsa : s.1 ≤ a :=
          (mem_uniformSubinterval_iff.mp hs_cell).2.trans
            (monotone_uniformGridNode n (Nat.succ_le_of_lt hlt))
        rw [hκ.of_ge.greenGlue_of_mem_upperTriangle ⟨s.2.1, hsa.trans ht.1, (hsub_ab ht).2⟩,
          hκ.of_ge.greenGlue_of_mem_upperTriangle ⟨s.2.1, hsa.trans hm_ab.1, hm_Icc.2⟩]
        exact abs_sub_of_hasDerivWithinAt_Icc_le
          (g := fun z ↦ κ₂ (s.1, z)) (g' := fun z ↦ partialDeriv2D 0 1 κ₂ upperTriangle (s.1, z))
          (fun z hz ↦ by
            have hz_ab := hsub_tm hz
            have hz_Icc := hsub_ab hz_ab
            simpa [partialDeriv2D_zero_zero] using
              (hasDerivWithinAt_partialDeriv2D_upperTriangle_snd hκ.2.1 (j := 0) (k := 0)
                (by omega) s.2 ⟨hsa.trans hz_ab.1, hz_Icc.2⟩).mono
                fun q hq ↦ ⟨hsa.trans (hsub_tm hq).1, (hsub_ab (hsub_tm hq)).2⟩)
          (fun z hz ↦ by
            have hz_ab := hsub_tm hz
            exact abs_partialDeriv2D_upperTriangle_le_greenConstC13 κ₁ κ₂ hκ.2.1
              (j := 0) (k := 1) (by norm_num) (by norm_num) (by omega)
              ⟨s.2.1, hsa.trans hz_ab.1, (hsub_ab hz_ab).2⟩)
    exact (hdiff.trans (mul_le_mul_of_nonneg_left htm_le hC13)).trans_eq (by ring)
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, ← uniformSubinterval_def]
  let w_lp := continuousToLpInftyIcc w
  have hae_eq : (∫ t in uniformSubinterval n k, greenGlue κ₁ κ₂ (s.1, t) *
        (w_lp - piecewiseInterpProj n 0 w_lp) t) =
      ∫ t in Set.Icc a b, greenGlue κ₁ κ₂ (s.1, t) * (wExt t - wExt m) := by
    rw [← uniformSubinterval_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_sub_piecewiseInterpProj_zero k w] with t ht
    rw [ht]
  rw [hae_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hκ_cont : ContinuousOn (fun t ↦ greenGlue κ₁ κ₂ (s.1, t)) (Set.Icc a b) :=
    (hκ.of_ge.continuousOn_greenGlue.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨s.2, ht⟩).mono hsub_ab
  have hq_cont : ContinuousOn q (Set.Icc a b) := by fun_prop
  have hr_cont : ContinuousOn r_rem (Set.Icc a b) :=
    (w.continuous.Icc_extend'.continuousOn.sub continuousOn_const).sub hq_cont
  have hq_int : ∫ t in a..b, greenGlue κ₁ κ₂ (s.1, m) * q t = 0 := by
    have hq1 : ∫ t in a..b, (t - m) = 0 := by
      simpa using intervalIntegral_sub_uniformMidpoint_pow_odd_eq_zero n 0 k
    have hq3 : ∫ t in a..b, (t - m) ^ 3 = 0 :=
      intervalIntegral_sub_uniformMidpoint_cube_eq_zero n k
    have hi1 : IntervalIntegrable (fun t ↦ w' m * (t - m)) volume a b :=
      (by fun_prop : Continuous fun t ↦ w' m * (t - m)).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun t ↦ (1 / 6 : ℝ) * A * (t - m) ^ 3) volume a b :=
      (by fun_prop : Continuous fun t ↦ (1 / 6 : ℝ) * A * (t - m) ^ 3).intervalIntegrable a b
    rw [intervalIntegral.integral_const_mul]
    have hq0 : ∫ t in a..b, q t = 0 := by
      dsimp [q]
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hq1, hq3, mul_zero, mul_zero, add_zero]
    rw [hq0, mul_zero]
  have hsplit_int : (∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * (wExt t - wExt m)) =
      (∫ t in a..b, (greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s.1, m)) * q t) +
      ∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * r_rem t := by
    have h1 : IntervalIntegrable (fun t ↦ greenGlue κ₁ κ₂ (s.1, t) * q t) volume a b :=
      (hκ_cont.mul hq_cont).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (fun t ↦ greenGlue κ₁ κ₂ (s.1, m) * q t) volume a b :=
      (continuousOn_const.mul hq_cont).intervalIntegrable_of_Icc hab
    have h3 : IntervalIntegrable (fun t ↦ greenGlue κ₁ κ₂ (s.1, t) * r_rem t) volume a b :=
      (hκ_cont.mul hr_cont).intervalIntegrable_of_Icc hab
    calc (∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * (wExt t - wExt m))
        = ∫ t in a..b, (greenGlue κ₁ κ₂ (s.1, t) * q t + greenGlue κ₁ κ₂ (s.1, t) * r_rem t) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp [r_rem]; ring
      _ = (∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * q t) +
            ∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * r_rem t :=
          intervalIntegral.integral_add h1 h3
      _ = ((∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * q t) -
            ∫ t in a..b, greenGlue κ₁ κ₂ (s.1, m) * q t) +
            ∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * r_rem t := by rw [hq_int, sub_zero]
      _ = (∫ t in a..b, (greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s.1, m)) * q t) +
            ∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * r_rem t := by
          rw [← intervalIntegral.integral_sub h1 h2]
          congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hsplit_int]
  have hnq : ‖∫ t in a..b, (greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s.1, m)) * q t‖ ≤
      (25 / 48 : ℝ) * C13 ^ 2 * Cx * (meshStep n) ^ 5 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t ↦ (greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s.1, m)) * q t)
      (C := (25 / 48 : ℝ) * C13 ^ 2 * Cx * (meshStep n) ^ 4) fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht
      have ht_ab : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hκ_lip t ht_ab) (hq_bd t ht_ab) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    rw [abs_of_nonneg (sub_nonneg.mpr hab), hba] at hb
    exact hb.trans_eq (by ring)
  have hnr : ‖∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * r_rem t‖ ≤
      (5 / 4 : ℝ) * C13 ^ 2 * Cx * (meshStep n) ^ 5 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t ↦ greenGlue κ₁ κ₂ (s.1, t) * r_rem t)
      (C := (5 / 4 : ℝ) * C13 ^ 2 * Cx * (meshStep n) ^ 4) fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht
      have ht_ab : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      have hκ_bd : |greenGlue κ₁ κ₂ (s.1, t)| ≤ C13 :=
        abs_greenGlue_le_greenConstC13 hκ (p := (s.1, t)) ⟨s.2, hsub_ab ht_ab⟩
      exact (mul_le_mul hκ_bd (hr_bd t ht_ab) (abs_nonneg _) hC13).trans_eq (by ring)
    rw [abs_of_nonneg (sub_nonneg.mpr hab), hba] at hb
    exact hb.trans_eq (by ring)
  calc ‖(∫ t in a..b, (greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s.1, m)) * q t) +
          ∫ t in a..b, greenGlue κ₁ κ₂ (s.1, t) * r_rem t‖
      ≤ _ := norm_add_le _ _
    _ ≤ (25 / 48 : ℝ) * C13 ^ 2 * Cx * (meshStep n) ^ 5 +
          (5 / 4 : ℝ) * C13 ^ 2 * Cx * (meshStep n) ^ 5 := add_le_add hnq hnr
    _ = (85 / 48 : ℝ) * C13 ^ 2 * Cx * (meshStep n) ^ 5 := by ring
    _ ≤ 2 * C13 ^ 2 * Cx * (meshStep n) ^ 5 := by
        have h0 : 0 ≤ C13 ^ 2 * Cx * (meshStep n) ^ 5 := by positivity
        nlinarith

/-! ### Main `r = 0` iterated superconvergence theorems -/

/-- **Proposition 3 (`\label{p3}`, `r = 0`, explicit bound):** for any `C^α` Green's function type
kernel `(κ₁, κ₂)` with `3 ≤ α`, any `0 < n`, and any `x ∈ C^2([0, 1])`,
`‖K (I - P_{n, 0}) K (I - P_{n, 0}) x‖_∞ ≤ 22 * C_{1,3}^2 * ‖x‖_{2, ∞} * h^4`. -/
theorem norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero_le {α n : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α) (hn : 0 < n)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n 0)
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
            ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                piecewiseInterpProj n 0)
              (continuousToLpInftyIcc x))))‖ ≤
      22 * (greenConstC13 κ₁ κ₂) ^ 2 * cNormIcc 2 (Set.IccExtend zero_le_one x) *
        (meshStep n) ^ 4 := by
  let u := continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)
  let w := greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge u
  let C13 := greenConstC13 κ₁ κ₂
  let Cx := cNormIcc 2 (Set.IccExtend zero_le_one x)
  have hC13 : 0 ≤ C13 := greenConstC13_nonneg κ₁ κ₂
  have hCx : 0 ≤ Cx := cNormIcc_nonneg 2 _
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  change ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
      (continuousToLpInftyIcc w - piecewiseInterpProj n 0 (continuousToLpInftyIcc w))‖ ≤ _
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
  have ⟨i, hi_cell⟩ : ∃ i : Fin n, s.1 ∈ uniformSubinterval n i := by
    rw [← Set.mem_iUnion, iUnion_uniformSubinterval hn]; exact s.2
  rw [greenFredholmFromLpCLM_apply, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  let y := continuousToLpInftyIcc w - piecewiseInterpProj n 0 (continuousToLpInftyIcc w)
  have hint_y : IntervalIntegrable (fun t ↦ greenGlue κ₁ κ₂ (s.1, t) * y t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (integrableOn_greenGlue_mul_lp hκ.of_ge y s.2)
  rw [intervalIntegral_eq_sum_uniformGridNode hn hint_y,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : ‖∫ t in (uniformGridNode n i.val)..(uniformGridNode n (i.val + 1)),
        greenGlue κ₁ κ₂ (s.1, t) * y t‖ ≤ C13 ^ 2 * Cx * (meshStep n) ^ 4 :=
    norm_integral_cell_diag_le hκ hα hn hx i s
  have hoff_sum : ‖∑ k ∈ Finset.univ.erase i,
        ∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)),
          greenGlue κ₁ κ₂ (s.1, t) * y t‖ ≤ 2 * C13 ^ 2 * Cx * (meshStep n) ^ 4 := by
    have hcard : (Finset.univ.erase i).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    calc ‖∑ k ∈ Finset.univ.erase i,
            ∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)),
              greenGlue κ₁ κ₂ (s.1, t) * y t‖
        ≤ ∑ k ∈ Finset.univ.erase i,
            ‖∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)),
              greenGlue κ₁ κ₂ (s.1, t) * y t‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase i, 2 * C13 ^ 2 * Cx * (meshStep n) ^ 5 :=
          Finset.sum_le_sum fun k hk ↦
            norm_integral_cell_offdiag_le hκ hα hn hx (Finset.mem_erase.mp hk).1 s hi_cell
      _ = ((Finset.univ.erase i).card : ℝ) * (2 * C13 ^ 2 * Cx * (meshStep n) ^ 5) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * C13 ^ 2 * Cx * (meshStep n) ^ 5) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * C13 ^ 2 * Cx * (meshStep n) ^ 4 := by
          rw [show (meshStep n) ^ 5 = meshStep n * (meshStep n) ^ 4 by ring, meshStep_def]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp [hn_ne]
  calc ‖(∫ t in (uniformGridNode n i.val)..(uniformGridNode n (i.val + 1)),
            greenGlue κ₁ κ₂ (s.1, t) * y t) +
          ∑ k ∈ Finset.univ.erase i,
            ∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)),
              greenGlue κ₁ κ₂ (s.1, t) * y t‖
      ≤ _ := norm_add_le _ _
    _ ≤ C13 ^ 2 * Cx * (meshStep n) ^ 4 + 2 * C13 ^ 2 * Cx * (meshStep n) ^ 4 :=
        add_le_add hdiag hoff_sum
    _ = 3 * C13 ^ 2 * Cx * (meshStep n) ^ 4 := by ring
    _ ≤ 22 * C13 ^ 2 * Cx * (meshStep n) ^ 4 := by
        have h0 : 0 ≤ C13 ^ 2 * Cx * (meshStep n) ^ 4 := by positivity
        nlinarith

/-- **Proposition 3 (`\label{p3}`, `r = 0`, norm asymptotic form):** for any `C^α` Green kernel
with `3 ≤ α` and `x ∈ C^2([0, 1])`,
`‖K (I - P_{n, 0}) K (I - P_{n, 0}) x‖_∞ = O(h^4)` as `n → ∞`. -/
theorem isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero {α : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n 0)
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
            ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                piecewiseInterpProj n 0)
              (continuousToLpInftyIcc x))))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ 4 := by
  refine IsBigO.of_bound
    (22 * (greenConstC13 κ₁ κ₂) ^ 2 * cNormIcc 2 (Set.IccExtend zero_le_one x)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (meshStep_nonneg n) _)]
  exact norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero_le hκ hα hn hx

/-- **Proposition 3 (`\label{p3}`, `r = 0`, Banach-space form):** for any `C^α` Green kernel with
`3 ≤ α` and `x ∈ C^2([0, 1])`, `K (I - P_{n, 0}) K (I - P_{n, 0}) x = O(h^4)` in
`C([0, 1], ℝ)`. -/
theorem isBigO_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero {α : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n 0)
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
            ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                piecewiseInterpProj n 0)
              (continuousToLpInftyIcc x))))) =O[atTop]
      fun n ↦ (meshStep n) ^ 4 :=
  isBigO_norm_left.mp
    (isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero hκ hα hx)

/-- **Proposition 3 (`\label{p3}`, unified cases):** for any `C^α` Green kernel with `3 ≤ α`
and `x ∈ C^{max 2 (2 * r + 1)}([0, 1])`,
`‖K (I - P_n) K (I - P_n) x‖_∞ = O(h^{if r = 0 then 4 else 2 * r + 3})`. -/
theorem isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_cases {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (max 2 (2 * r + 1)) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n r)
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
            ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                piecewiseInterpProj n r)
              (continuousToLpInftyIcc x))))‖) =O[atTop]
      fun n ↦ if r = 0 then (meshStep n) ^ 4 else (meshStep n) ^ (2 * r + 3) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero hκ hα
      (by simpa using hx)
  · have hord : ((2 * r + 1 : ℕ) : WithTop ℕ∞) ≤ ((max 2 (2 * r + 1) : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast le_max_right 2 (2 * r + 1)
    have hx' : ContDiffOn ℝ (2 * r + 1) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1) :=
      hx.of_le hord
    simpa [hr.ne'] using
      isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj hκ (by omega) hr hx'

end Papers.arxiv_2406_12343
