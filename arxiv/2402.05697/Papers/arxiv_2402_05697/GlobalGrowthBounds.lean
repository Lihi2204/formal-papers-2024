module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.OffSpectrumBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Exponential Growth Bounds for Fundamental Solutions (Eq. (2.7))

This module establishes the global exponential growth estimates (Eq. (2.7)) on `[0, b]` and `[b, T]`
for the canonical fundamental solutions `φ(x, ρ²)`, `φ'(x, ρ²)`, `ψ(x, ρ²)`, and `ψ'(x, ρ²)`
uniformly across all `ρ ∈ ℂ` (combining the large-`‖ρ‖` Birkhoff asymptotics with uniform
compact-disk Carathéodory ODE bounds), following V. A. Yurko, *"Global Solution of the Inverse
Spectral Problem for Differential Operators on a Finite Interval with Complex Weights"*
(`arXiv:2402.05697v1`).

## Main declarations

* `phi_expGrowth_bound_left`, `phiDeriv_expGrowth_bound_left`: global bounds for `φ(x, ρ²)` and
  `φ'(x, ρ²)` on `[0, b]`.
* `phi_expGrowth_bound_right`, `phi_expGrowth_bound_right_weaker`, `phiDeriv_expGrowth_bound_right`:
  global bounds for `φ(x, ρ²)` and `φ'(x, ρ²)` on `[b, T]`.
* `psi_expGrowth_bound_right`, `psiDeriv_expGrowth_bound_right`: global bounds for `ψ(x, ρ²)` and
  `ψ'(x, ρ²)` on `[b, T]`.
* `psi_expGrowth_bound_left`, `psiDeriv_expGrowth_bound_left`: global bounds for `ψ(x, ρ²)` and
  `ψ'(x, ρ²)` on `[0, b]`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 221–228 (Eq. (2.7)):
  global exponential growth estimates for `φ^{(ν)}(x, ρ²)` and `ψ^{(ν)}(x, ρ²)` (`ν = 0, 1`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Interval

namespace Papers.arxiv_2402_05697

private lemma norm_expGrowthE_mono_length (a ρ : ℂ) {u v : ℝ} (huv : u ≤ v) :
    ‖expGrowthE a ρ u‖ ≤ ‖expGrowthE a ρ v‖ := by
  rw [norm_expGrowthE, norm_expGrowthE]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv (abs_nonneg _))

private lemma intervalODESol_small_step_bound {q : ℝ → ℂ} {a lam : ℂ} {c u v d : ℝ}
    (hcu : c ≤ u) (huv : u ≤ v) (hvd : v ≤ d)
    (hq : IntervalIntegrable q volume c d) {R : ℝ} (hR : 0 ≤ R)
    (hint : (∫ t in u..v, (1 + ‖q t‖ + R * ‖a‖ ^ 2)) ≤ 1 / 2)
    (hlam : ‖lam‖ ≤ R) {y y' : ℝ → ℂ} (hy : IsIntervalODESol q a lam c d y y') :
    ∀ x ∈ Icc u v, ‖y x‖ + ‖y' x‖ ≤ 2 * (‖y u‖ + ‖y' u‖) := by
  obtain ⟨hy_cont, hy'_cont, hy_deriv, hy_int⟩ := hy
  have hcd : c ≤ d := hcu.trans (huv.trans hvd)
  have huv_sub : Icc u v ⊆ Icc c d := Icc_subset_Icc hcu hvd
  obtain ⟨xm, hxm_mem, hxm_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv)
    ((hy_cont.mono huv_sub).norm.add (hy'_cont.mono huv_sub).norm)
  set M : ℝ := ‖y xm‖ + ‖y' xm‖
  have hM_nonneg : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hxm_cd : xm ∈ Icc c d := huv_sub hxm_mem
  have huxm_sub : Icc u xm ⊆ Icc c d := Icc_subset_Icc hcu hxm_cd.2
  have hxm_v_sub : Icc u xm ⊆ Icc u v := Icc_subset_Icc le_rfl hxm_mem.2
  have hy'_uIcc : ContinuousOn y' (uIcc u xm) := by
    rw [uIcc_of_le hxm_mem.1]; exact hy'_cont.mono huxm_sub
  have hy_uIcc : ContinuousOn y (uIcc u xm) := by
    rw [uIcc_of_le hxm_mem.1]; exact hy_cont.mono huxm_sub
  have hy_diff : y xm - y u = ∫ t in u..xm, y' t := by
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxm_mem.1
      (hy_cont.mono huxm_sub) (fun s hs ↦ ?_) hy'_uIcc.intervalIntegrable).symm
    exact ((hy_deriv s (huxm_sub ⟨hs.1.le, hs.2.le⟩)).mono huxm_sub).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGT hs.2) (Icc_subset_Icc hs.1.le le_rfl))
  have hy_xm_le : ‖y xm‖ ≤ ‖y u‖ + ∫ t in u..xm, M := by
    calc
      ‖y xm‖ = ‖y u + (y xm - y u)‖ := by congr 1; ring
      _ ≤ ‖y u‖ + ‖y xm - y u‖ := norm_add_le _ _
      _ = ‖y u‖ + ‖∫ t in u..xm, y' t‖ := by rw [hy_diff]
      _ ≤ ‖y u‖ + ∫ t in u..xm, ‖y' t‖ := by
        gcongr; exact intervalIntegral.norm_integral_le_integral_norm hxm_mem.1
      _ ≤ ‖y u‖ + ∫ t in u..xm, M := by
        gcongr
        refine intervalIntegral.integral_mono_on hxm_mem.1
          hy'_uIcc.intervalIntegrable.norm intervalIntegrable_const fun t ht ↦ ?_
        have h1 : ‖y t‖ + ‖y' t‖ ≤ M := hxm_max (hxm_v_sub ht)
        linarith [norm_nonneg (y t)]
  have hq_uxm : IntervalIntegrable q volume u xm :=
    hq.mono_set (by rw [uIcc_of_le hxm_mem.1, uIcc_of_le hcd]; exact huxm_sub)
  have hqy_uxm : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * y t) volume u xm :=
    (hq_uxm.sub intervalIntegrable_const).mul_continuousOn hy_uIcc
  have hy'_diff : y' xm - y' u = ∫ t in u..xm, (q t - lam * a ^ 2) * y t := by
    have hq_cu : IntervalIntegrable q volume c u := hq.mono_set (by
      rw [uIcc_of_le hcu, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl (huv.trans hvd))
    have hy_cu : ContinuousOn y (uIcc c u) := by
      rw [uIcc_of_le hcu]; exact hy_cont.mono (Icc_subset_Icc le_rfl (huv.trans hvd))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hq_cu.sub intervalIntegrable_const).mul_continuousOn hy_cu) hqy_uxm
    rw [← hy_int u ⟨hcu, huv.trans hvd⟩, ← hy_int xm hxm_cd] at hadj
    linear_combination -hadj
  have hy'_xm_le : ‖y' xm‖ ≤ ‖y' u‖ + ∫ t in u..xm, (‖q t‖ + R * ‖a‖ ^ 2) * M := by
    calc
      ‖y' xm‖ = ‖y' u + (y' xm - y' u)‖ := by congr 1; ring
      _ ≤ ‖y' u‖ + ‖y' xm - y' u‖ := norm_add_le _ _
      _ = ‖y' u‖ + ‖∫ t in u..xm, (q t - lam * a ^ 2) * y t‖ := by rw [hy'_diff]
      _ ≤ ‖y' u‖ + ∫ t in u..xm, ‖(q t - lam * a ^ 2) * y t‖ := by
        gcongr; exact intervalIntegral.norm_integral_le_integral_norm hxm_mem.1
      _ ≤ ‖y' u‖ + ∫ t in u..xm, (‖q t‖ + R * ‖a‖ ^ 2) * M := by
        gcongr
        refine intervalIntegral.integral_mono_on hxm_mem.1 hqy_uxm.norm
          ((hq_uxm.norm.add intervalIntegrable_const).mul_const M) fun t ht ↦ ?_
        rw [norm_mul]
        have hq_bnd : ‖q t - lam * a ^ 2‖ ≤ ‖q t‖ + R * ‖a‖ ^ 2 := by
          calc
            ‖q t - lam * a ^ 2‖ ≤ ‖q t‖ + ‖lam * a ^ 2‖ := norm_sub_le _ _
            _ = ‖q t‖ + ‖lam‖ * ‖a‖ ^ 2 := by rw [norm_mul, norm_pow]
            _ ≤ ‖q t‖ + R * ‖a‖ ^ 2 := by gcongr
        have hy_bnd : ‖y t‖ ≤ M := by
          have h1 : ‖y t‖ + ‖y' t‖ ≤ M := hxm_max (hxm_v_sub ht)
          linarith [norm_nonneg (y' t)]
        exact mul_le_mul hq_bnd hy_bnd (norm_nonneg _)
          (add_nonneg (norm_nonneg _) (by positivity))
  set g : ℝ → ℝ := fun t ↦ 1 + ‖q t‖ + R * ‖a‖ ^ 2
  have hg_int : IntervalIntegrable g volume c d :=
    (intervalIntegrable_const.add hq.norm).add intervalIntegrable_const
  have hg_uxm : IntervalIntegrable g volume u xm :=
    hg_int.mono_set (by rw [uIcc_of_le hxm_mem.1, uIcc_of_le hcd]; exact huxm_sub)
  have hg_xmv : IntervalIntegrable g volume xm v := hg_int.mono_set (by
    rw [uIcc_of_le hxm_mem.2, uIcc_of_le hcd]; exact Icc_subset_Icc hxm_cd.1 hvd)
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦
    add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (by positivity)
  have hint_uxm_le : ∫ t in u..xm, g t ≤ ∫ t in u..v, g t := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals hg_uxm hg_xmv
    have hpos : 0 ≤ ∫ t in xm..v, g t :=
      intervalIntegral.integral_nonneg hxm_mem.2 fun t _ ↦ hg_nonneg t
    linarith
  have hsum_int : (∫ t in u..xm, M) + (∫ t in u..xm, (‖q t‖ + R * ‖a‖ ^ 2) * M) =
      (∫ t in u..xm, g t) * M := by
    have heq1 : (∫ t in u..xm, M) = ∫ t in u..xm, 1 * M := by simp only [one_mul]
    rw [heq1, ← intervalIntegral.integral_add intervalIntegrable_const
      ((hq_uxm.norm.add intervalIntegrable_const).mul_const M)]
    have heq2 : (fun t ↦ 1 * M + (‖q t‖ + R * ‖a‖ ^ 2) * M) = fun t ↦ g t * M := by
      ext t; dsimp only [g]; ring
    rw [heq2, intervalIntegral.integral_mul_const]
  have hM_le : M ≤ (1 / 2) * M + (‖y u‖ + ‖y' u‖) := by
    calc
      M = ‖y xm‖ + ‖y' xm‖ := rfl
      _ ≤ (‖y u‖ + ∫ t in u..xm, M) +
            (‖y' u‖ + ∫ t in u..xm, (‖q t‖ + R * ‖a‖ ^ 2) * M) :=
        add_le_add hy_xm_le hy'_xm_le
      _ = (∫ t in u..xm, g t) * M + (‖y u‖ + ‖y' u‖) := by linear_combination hsum_int
      _ ≤ (1 / 2) * M + (‖y u‖ + ‖y' u‖) := by
        have hmul : (∫ t in u..xm, g t) * M ≤ (1 / 2) * M :=
          mul_le_mul_of_nonneg_right (hint_uxm_le.trans hint) hM_nonneg
        linarith
  intro x hx
  have hx_le_M : ‖y x‖ + ‖y' x‖ ≤ M := hxm_max hx
  linarith

private lemma intervalODESol_uniform_bound_of_norm_le {q : ℝ → ℂ} (a : ℂ) {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K ≥ (1 : ℝ), ∀ (lam : ℂ) (y y' : ℝ → ℂ), ‖lam‖ ≤ R →
      IsIntervalODESol q a lam c d y y' →
      ∀ x ∈ Icc c d, ‖y x‖ + ‖y' x‖ ≤ K * (‖y c‖ + ‖y' c‖) := by
  set g : ℝ → ℝ := fun t ↦ 1 + ‖q t‖ + R * ‖a‖ ^ 2
  have hg_int : IntervalIntegrable g volume c d :=
    (intervalIntegrable_const.add hq.norm).add intervalIntegrable_const
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦
    add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (by positivity)
  set F : ℝ → ℝ := fun x ↦ ∫ t in c..x, g t
  have hF_cont : ContinuousOn F (Icc c d) := by
    have := intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
    rwa [uIcc_of_le hcd] at this
  have hF_nonneg : 0 ≤ F d := intervalIntegral.integral_nonneg hcd fun t _ ↦ hg_nonneg t
  set N : ℕ := Nat.ceil (2 * F d) + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hstep : F d / (N : ℝ) ≤ 1 / 2 := by
    have h1 : 2 * F d ≤ (N : ℝ) := by
      have hc1 : 2 * F d ≤ (Nat.ceil (2 * F d) : ℝ) := Nat.le_ceil _
      have hc2 : (Nat.ceil (2 * F d) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    rw [div_le_div_iff₀ hN_pos zero_lt_two]
    linarith
  have hpart : ∀ k : ℕ, k ≤ N → ∃ x ∈ Icc c d, F x = ((k : ℝ) / (N : ℝ)) * F d ∧
      ∀ (lam : ℂ) (y y' : ℝ → ℂ), ‖lam‖ ≤ R → IsIntervalODESol q a lam c d y y' →
      ∀ t ∈ Icc c x, ‖y t‖ + ‖y' t‖ ≤ (2 : ℝ) ^ k * (‖y c‖ + ‖y' c‖) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨c, left_mem_Icc.mpr hcd, by simp [F], fun lam y y' _ _ t ht ↦ ?_⟩
      obtain rfl : t = c := le_antisymm ht.2 ht.1
      simp
    | succ k ih =>
      intro hk
      obtain ⟨xk, hxk_mem, hxk_eq, hxk_bnd⟩ := ih (Nat.le_of_succ_le hk)
      set target : ℝ := (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * F d
      have hxk_le_t : F xk ≤ target := by
        rw [hxk_eq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le) hF_nonneg
      have ht_le_d : target ≤ F d := by
        have h1 : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ 1 :=
          (div_le_one hN_pos).mpr (by exact_mod_cast hk)
        calc
          target = (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * F d := rfl
          _ ≤ 1 * F d := mul_le_mul_of_nonneg_right h1 hF_nonneg
          _ = F d := one_mul _
      obtain ⟨xk1, hxk1_mem, hxk1_eq⟩ := intermediate_value_Icc hxk_mem.2
        (hF_cont.mono (Icc_subset_Icc hxk_mem.1 le_rfl)) ⟨hxk_le_t, ht_le_d⟩
      have hxk1_cd : xk1 ∈ Icc c d := ⟨hxk_mem.1.trans hxk1_mem.1, hxk1_mem.2⟩
      have hint_step : (∫ t in xk..xk1, g t) ≤ 1 / 2 := by
        have hgxk : IntervalIntegrable g volume c xk := hg_int.mono_set (by
          rw [uIcc_of_le hxk_mem.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hxk_mem.2)
        have hgxk1 : IntervalIntegrable g volume xk xk1 := hg_int.mono_set (by
          rw [uIcc_of_le hxk1_mem.1, uIcc_of_le hcd]; exact Icc_subset_Icc hxk_mem.1 hxk1_mem.2)
        have hadj := intervalIntegral.integral_add_adjacent_intervals hgxk hgxk1
        change F xk + ∫ t in xk..xk1, g t = F xk1 at hadj
        have hdiff : F xk1 - F xk = F d / (N : ℝ) := by
          dsimp only [target] at hxk1_eq
          rw [hxk1_eq, hxk_eq]; push_cast; ring
        linarith
      refine ⟨xk1, hxk1_cd, hxk1_eq, fun lam y y' hlam hy t ht ↦ ?_⟩
      rcases le_total t xk with htxk | hxk_t
      · have h1 := hxk_bnd lam y y' hlam hy t ⟨ht.1, htxk⟩
        have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        have hnn : 0 ≤ ‖y c‖ + ‖y' c‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hnn)
      · have h1 := intervalODESol_small_step_bound hxk_mem.1 hxk1_mem.1 hxk1_mem.2
          hq hR hint_step hlam hy t ⟨hxk_t, ht.2⟩
        have h2 := hxk_bnd lam y y' hlam hy xk ⟨hxk_mem.1, le_rfl⟩
        rw [pow_succ']
        linarith
  obtain ⟨xN, hxN_mem, hxN_eq, hxN_bnd⟩ := hpart N le_rfl
  have hxN_Fd : F xN = F d := by rw [hxN_eq, div_self hN_pos.ne', one_mul]
  have hint_tail : (∫ t in xN..d, g t) ≤ 1 / 2 := by
    have hgxN : IntervalIntegrable g volume c xN := hg_int.mono_set (by
      rw [uIcc_of_le hxN_mem.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hxN_mem.2)
    have hgxNd : IntervalIntegrable g volume xN d := hg_int.mono_set (by
      rw [uIcc_of_le hxN_mem.2, uIcc_of_le hcd]; exact Icc_subset_Icc hxN_mem.1 le_rfl)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hgxN hgxNd
    change F xN + ∫ t in xN..d, g t = F d at hadj
    linarith
  refine ⟨(2 : ℝ) ^ (N + 1), one_le_pow₀ (by norm_num), fun lam y y' hlam hy x hx ↦ ?_⟩
  rcases le_total x xN with hxxN | hxN_x
  · have h1 := hxN_bnd lam y y' hlam hy x ⟨hx.1, hxxN⟩
    have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
    have hnn : 0 ≤ ‖y c‖ + ‖y' c‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hnn)
  · have h1 := intervalODESol_small_step_bound hxN_mem.1 hxN_mem.2 le_rfl
      hq hR hint_tail hlam hy x ⟨hxN_x, hx.2⟩
    have h2 := hxN_bnd lam y y' hlam hy xN ⟨hxN_mem.1, le_rfl⟩
    rw [pow_succ']
    linarith

private lemma intervalODESol_uniform_bound_right_of_norm_le {q : ℝ → ℂ} (a : ℂ) {c d : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K ≥ (1 : ℝ), ∀ (lam : ℂ) (y y' : ℝ → ℂ), ‖lam‖ ≤ R →
      IsIntervalODESol q a lam c d y y' →
      ∀ x ∈ Icc c d, ‖y x‖ + ‖y' x‖ ≤ K * (‖y d‖ + ‖y' d‖) := by
  let q_rev : ℝ → ℂ := fun u ↦ q (c + d - u)
  have hq_rev : IntervalIntegrable q_rev volume c d := by
    simpa [q_rev, add_sub_cancel_left, add_sub_cancel_right] using
      (hq.comp_sub_left (c + d)).symm
  obtain ⟨K, hK, hbnd⟩ := intervalODESol_uniform_bound_of_norm_le a hcd hq_rev hR
  refine ⟨K, hK, fun lam y y' hlam hy x hx ↦ ?_⟩
  obtain ⟨hy_cont, hy'_cont, hy_deriv, hy_int⟩ := hy
  let z : ℝ → ℂ := fun u ↦ y (c + d - u)
  let z' : ℝ → ℂ := fun u ↦ -y' (c + d - u)
  have hmap : ∀ u ∈ Icc c d, c + d - u ∈ Icc c d :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hrev_cont : ContinuousOn (fun u : ℝ ↦ c + d - u) (Icc c d) :=
    (continuous_const.sub continuous_id).continuousOn
  have hz_sol : IsIntervalODESol q_rev a lam c d z z' := by
    refine ⟨hy_cont.comp hrev_cont hmap, (hy'_cont.comp hrev_cont hmap).neg,
      fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hlin : HasDerivWithinAt (fun t : ℝ ↦ c + d - t) (-1 : ℝ) (Icc c d) u := by
        simpa using (hasDerivWithinAt_id u (Icc c d)).const_sub (c + d)
      have hcomp : HasDerivWithinAt z ((-1 : ℝ) • y' (c + d - u)) (Icc c d) u :=
        (hy_deriv (c + d - u) (hmap u hu)).scomp u hlin hmap
      rw [neg_smul, one_smul] at hcomp
      exact hcomp
    · have h1 := hy_int d (right_mem_Icc.mpr hcd)
      have h2 := hy_int (c + d - u) (hmap u hu)
      have hy_u : ContinuousOn y (uIcc c d) := by rwa [uIcc_of_le hcd]
      have hf_int : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * y t) volume c d :=
        (hq.sub intervalIntegrable_const).mul_continuousOn hy_u
      have hf_sub1 := hf_int.mono_set (by
        rw [uIcc_of_le (hmap u hu).1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl (hmap u hu).2)
      have hf_sub2 := hf_int.mono_set (by
        rw [uIcc_of_le (hmap u hu).2, uIcc_of_le hcd]; exact Icc_subset_Icc (hmap u hu).1 le_rfl)
      have hadj := intervalIntegral.integral_add_adjacent_intervals hf_sub1 hf_sub2
      have hsub_eq : (∫ t in (c + d - u)..d, (q t - lam * a ^ 2) * y t) =
          ∫ s in c..u, (q_rev s - lam * a ^ 2) * z s := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun t ↦ (q t - lam * a ^ 2) * y t) (c + d) (a := c) (b := u)
        simpa [q_rev, z, add_sub_cancel_left, add_sub_cancel_right] using hcomp.symm
      calc
        z' u - z' c = (y' d - y' c) - (y' (c + d - u) - y' c) := by
          dsimp only [z']; ring
        _ = (∫ t in c..d, (q t - lam * a ^ 2) * y t) -
              (∫ t in c..(c + d - u), (q t - lam * a ^ 2) * y t) := by rw [h1, h2]
        _ = ∫ t in (c + d - u)..d, (q t - lam * a ^ 2) * y t := by linear_combination -hadj
        _ = ∫ s in c..u, (q_rev s - lam * a ^ 2) * z s := hsub_eq
  have h0 := hbnd lam z z' hlam hz_sol (c + d - x) (hmap x hx)
  simpa [z, z', norm_neg] using h0

private lemma jump_comb_norm_le {a ω₁ ω₂ ω₃ ω₄ scale scale' z₁ z₂ w₁ w₂
    ε₁₁ ε₁₂ ε₂₁ ε₂₂ : ℂ} {M_ω C₁ s E_out E_in : ℝ}
    (hM_ω : 0 ≤ M_ω) (hC₁ : 0 ≤ C₁) (hs : 0 ≤ s) (hE_out : 0 ≤ E_out)
    (hω₁ : ‖ω₁‖ ≤ M_ω) (hω₂ : ‖ω₂‖ ≤ M_ω) (hω₃ : ‖ω₃‖ ≤ M_ω) (hω₄ : ‖ω₄‖ ≤ M_ω)
    (hε₁₁ : ‖1 + ε₁₁‖ ≤ C₁) (hε₁₂ : ‖1 + ε₁₂‖ ≤ C₁)
    (hε₂₁ : ‖1 + ε₂₁‖ ≤ C₁) (hε₂₂ : ‖1 + ε₂₂‖ ≤ C₁)
    (hsc : ‖scale‖ ≤ s) (hsc' : ‖scale'‖ ≤ s)
    (hz₁ : ‖z₁‖ ≤ E_out) (hz₂ : ‖z₂‖ ≤ E_out)
    (hw₁ : ‖w₁‖ ≤ E_in) (hw₂ : ‖w₂‖ ≤ E_in) :
    ‖(4 * a)⁻¹ *
      ((ω₁ * z₁ * (1 + ε₁₁) + ω₂ * z₂ * (1 + ε₁₂)) * scale * w₁ +
       (ω₃ * z₁ * (1 + ε₂₁) + ω₄ * z₂ * (1 + ε₂₂)) * scale' * w₂)‖ ≤
      ((M_ω * C₁) / ‖a‖) * s * E_out * E_in := by
  have hbnd1 : ‖ω₁ * z₁ * (1 + ε₁₁) + ω₂ * z₂ * (1 + ε₁₂)‖ ≤ 2 * M_ω * C₁ * E_out := by
    calc
      ‖ω₁ * z₁ * (1 + ε₁₁) + ω₂ * z₂ * (1 + ε₁₂)‖
          ≤ ‖ω₁ * z₁ * (1 + ε₁₁)‖ + ‖ω₂ * z₂ * (1 + ε₁₂)‖ := norm_add_le _ _
      _ = ‖ω₁‖ * ‖z₁‖ * ‖1 + ε₁₁‖ + ‖ω₂‖ * ‖z₂‖ * ‖1 + ε₁₂‖ := by simp only [norm_mul]
      _ ≤ M_ω * E_out * C₁ + M_ω * E_out * C₁ := by gcongr
      _ = 2 * M_ω * C₁ * E_out := by ring
  have hbnd2 : ‖ω₃ * z₁ * (1 + ε₂₁) + ω₄ * z₂ * (1 + ε₂₂)‖ ≤ 2 * M_ω * C₁ * E_out := by
    calc
      ‖ω₃ * z₁ * (1 + ε₂₁) + ω₄ * z₂ * (1 + ε₂₂)‖
          ≤ ‖ω₃ * z₁ * (1 + ε₂₁)‖ + ‖ω₄ * z₂ * (1 + ε₂₂)‖ := norm_add_le _ _
      _ = ‖ω₃‖ * ‖z₁‖ * ‖1 + ε₂₁‖ + ‖ω₄‖ * ‖z₂‖ * ‖1 + ε₂₂‖ := by simp only [norm_mul]
      _ ≤ M_ω * E_out * C₁ + M_ω * E_out * C₁ := by gcongr
      _ = 2 * M_ω * C₁ * E_out := by ring
  have h4a : ‖(4 * a)⁻¹‖ = (4 * ‖a‖)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat]
  rw [norm_mul, h4a]
  calc
    (4 * ‖a‖)⁻¹ * ‖_‖
        ≤ (4 * ‖a‖)⁻¹ *
            ((2 * M_ω * C₁ * E_out) * s * E_in + (2 * M_ω * C₁ * E_out) * s * E_in) := by
          gcongr
          calc
            ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
            _ = ‖ω₁ * z₁ * (1 + ε₁₁) + ω₂ * z₂ * (1 + ε₁₂)‖ * ‖scale‖ * ‖w₁‖ +
                ‖ω₃ * z₁ * (1 + ε₂₁) + ω₄ * z₂ * (1 + ε₂₂)‖ * ‖scale'‖ * ‖w₂‖ := by
              simp only [norm_mul]
            _ ≤ (2 * M_ω * C₁ * E_out) * s * E_in + (2 * M_ω * C₁ * E_out) * s * E_in := by
              gcongr
    _ = ((M_ω * C₁) / ‖a‖) * s * E_out * E_in := by ring

/-- Eq. (2.7) global exponential growth bound for `φ(x, ρ²)` on `[0, b]`:
`‖φ(x, ρ²)‖ ≤ C * ‖expGrowthE L.a₁ ρ x‖` for all `ρ : ℂ` and `x ∈ [0, b]`. -/
theorem phi_expGrowth_bound_left (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ C > (0 : ℝ), ∀ (ρ : ℂ), ∀ x ∈ Icc 0 L.b,
      ‖L.phiLeft (ρ ^ 2) x‖ ≤ C * ‖expGrowthE L.a₁ ρ x‖ := by
  obtain ⟨ρ₀, hρ₀, C_as, hC_as, hasymp⟩ := phi_asymptotics_left L F
  obtain ⟨K, _, hK⟩ := intervalODESol_uniform_bound_of_norm_le L.a₁ L.hb_pos.le
    L.hq_int_left (sq_nonneg ρ₀)
  set C_cpt : ℝ := K * (1 + ‖L.h‖)
  set C : ℝ := max (1 + C_as) (max C_cpt 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun ρ x hx ↦ ?_⟩
  rcases le_total ρ₀ ‖ρ‖ with hlarge | hsmall
  · obtain ⟨ε₁, ε₂, _, _, hε₁, hε₂, _, _, hphi, _⟩ := hasymp ρ hlarge x hx
    have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρ₀ hlarge
    have h1ε₁ : ‖1 + ε₁‖ ≤ 1 + C_as := norm_one_add_le_of_div hC_as hρ_1 hε₁
    have h1ε₂ : ‖1 + ε₂‖ ≤ 1 + C_as := norm_one_add_le_of_div hC_as hρ_1 hε₂
    obtain ⟨hp, hn⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₁ ρ hx.1
    rw [hphi]
    calc
      ‖(1 / 2 : ℂ) * (Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + ε₁) +
          Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + ε₂))‖
          ≤ (1 / 2) * (‖Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ))‖ * ‖1 + ε₁‖ +
              ‖Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ))‖ * ‖1 + ε₂‖) := by
            rw [norm_mul]
            have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [hhalf]
            gcongr
            calc
              ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
              _ = ‖Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ))‖ * ‖1 + ε₁‖ +
                  ‖Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ))‖ * ‖1 + ε₂‖ := by
                simp only [norm_mul]
      _ ≤ (1 / 2) * (‖expGrowthE L.a₁ ρ x‖ * (1 + C_as) +
              ‖expGrowthE L.a₁ ρ x‖ * (1 + C_as)) := by gcongr
      _ = (1 + C_as) * ‖expGrowthE L.a₁ ρ x‖ := by ring
      _ ≤ C * ‖expGrowthE L.a₁ ρ x‖ := by gcongr; exact le_max_left _ _
  · have hlam : ‖ρ ^ 2‖ ≤ ρ₀ ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hsmall 2
    have hsol := hK (ρ ^ 2) (L.phiLeft (ρ ^ 2)) (L.phiDerivLeft (ρ ^ 2)) hlam
      (L.phi_isJumpODESol (ρ ^ 2)).1 x hx
    rw [L.phiLeft_zero, L.phiDerivLeft_zero, norm_one] at hsol
    have hle_cpt : ‖L.phiLeft (ρ ^ 2) x‖ ≤ C_cpt := by
      linarith [norm_nonneg (L.phiDerivLeft (ρ ^ 2) x)]
    have hE1 : 1 ≤ ‖expGrowthE L.a₁ ρ x‖ := norm_expGrowthE_ge_one L.a₁ ρ hx.1
    have hC_cpt : C_cpt ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      ‖L.phiLeft (ρ ^ 2) x‖ ≤ C_cpt * 1 := by linarith
      _ ≤ C * ‖expGrowthE L.a₁ ρ x‖ := by gcongr

/-- Eq. (2.7) global exponential growth bound for `φ'(x, ρ²)` on `[0, b]` for `1 ≤ ‖ρ‖`:
`‖φ'(x, ρ²)‖ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖`. -/
theorem phiDeriv_expGrowth_bound_left (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ C > (0 : ℝ), ∀ (ρ : ℂ), 1 ≤ ‖ρ‖ → ∀ x ∈ Icc 0 L.b,
      ‖L.phiDerivLeft (ρ ^ 2) x‖ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖ := by
  obtain ⟨ρ₀, hρ₀, C_as, hC_as, hasymp⟩ := phi_asymptotics_left L F
  obtain ⟨K, _, hK⟩ := intervalODESol_uniform_bound_of_norm_le L.a₁ L.hb_pos.le
    L.hq_int_left (sq_nonneg ρ₀)
  set C_cpt : ℝ := K * (1 + ‖L.h‖)
  set C : ℝ := max (‖L.a₁‖ * (1 + C_as)) (max C_cpt 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun ρ hρ_1 x hx ↦ ?_⟩
  rcases le_total ρ₀ ‖ρ‖ with hlarge | hsmall
  · obtain ⟨_, _, δ₁, δ₂, _, _, hδ₁, hδ₂, _, hphi'⟩ := hasymp ρ hlarge x hx
    have h1δ₁ : ‖1 + δ₁‖ ≤ 1 + C_as := norm_one_add_le_of_div hC_as hρ_1 hδ₁
    have h1δ₂ : ‖1 + δ₂‖ ≤ 1 + C_as := norm_one_add_le_of_div hC_as hρ_1 hδ₂
    obtain ⟨hp, hn⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₁ ρ hx.1
    have hIpa : ‖Complex.I * ρ * L.a₁‖ = ‖ρ‖ * ‖L.a₁‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have hnIpa : ‖-Complex.I * ρ * L.a₁‖ = ‖ρ‖ * ‖L.a₁‖ := by
      rw [show -Complex.I * ρ * L.a₁ = -(Complex.I * ρ * L.a₁) by ring, norm_neg, hIpa]
    rw [hphi']
    calc
      ‖(1 / 2 : ℂ) * ((Complex.I * ρ * L.a₁) *
            Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + δ₁) +
          (-Complex.I * ρ * L.a₁) *
            Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + δ₂))‖
          ≤ (1 / 2) * (‖ρ‖ * ‖L.a₁‖ * ‖Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ))‖ * ‖1 + δ₁‖ +
              ‖ρ‖ * ‖L.a₁‖ * ‖Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ))‖ * ‖1 + δ₂‖) := by
            rw [norm_mul]
            have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [hhalf]
            gcongr
            calc
              ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
              _ = ‖ρ‖ * ‖L.a₁‖ * ‖Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ))‖ * ‖1 + δ₁‖ +
                  ‖ρ‖ * ‖L.a₁‖ * ‖Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ))‖ * ‖1 + δ₂‖ := by
                simp only [norm_mul, hIpa, hnIpa]
      _ ≤ (1 / 2) * (‖ρ‖ * ‖L.a₁‖ * ‖expGrowthE L.a₁ ρ x‖ * (1 + C_as) +
              ‖ρ‖ * ‖L.a₁‖ * ‖expGrowthE L.a₁ ρ x‖ * (1 + C_as)) := by gcongr
      _ = (‖L.a₁‖ * (1 + C_as)) * ‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖ := by ring
      _ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖ := by gcongr; exact le_max_left _ _
  · have hlam : ‖ρ ^ 2‖ ≤ ρ₀ ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hsmall 2
    have hsol := hK (ρ ^ 2) (L.phiLeft (ρ ^ 2)) (L.phiDerivLeft (ρ ^ 2)) hlam
      (L.phi_isJumpODESol (ρ ^ 2)).1 x hx
    rw [L.phiLeft_zero, L.phiDerivLeft_zero, norm_one] at hsol
    have hle_cpt : ‖L.phiDerivLeft (ρ ^ 2) x‖ ≤ C_cpt := by
      linarith [norm_nonneg (L.phiLeft (ρ ^ 2) x)]
    have hE1 : 1 ≤ ‖expGrowthE L.a₁ ρ x‖ := norm_expGrowthE_ge_one L.a₁ ρ hx.1
    have hC_cpt : C_cpt ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      ‖L.phiDerivLeft (ρ ^ 2) x‖ ≤ C_cpt * 1 * 1 := by linarith
      _ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖ := by gcongr

private lemma phi_right_compact_bound (L : JumpSturmLiouville) (R : ℝ) :
    ∃ C_cpt ≥ (0 : ℝ), ∀ (ρ : ℂ), ‖ρ‖ ≤ R → ∀ x ∈ Icc L.b L.T,
      ‖L.phiRight (ρ ^ 2) x‖ + ‖L.phiDerivRight (ρ ^ 2) x‖ ≤ C_cpt := by
  obtain ⟨KL, _, hKL⟩ := intervalODESol_uniform_bound_of_norm_le L.a₁ L.hb_pos.le
    L.hq_int_left (sq_nonneg R)
  obtain ⟨KR, _, hKR⟩ := intervalODESol_uniform_bound_of_norm_le L.a₂ L.hb_lt.le
    L.hq_int_right (sq_nonneg R)
  set CL : ℝ := KL * (1 + ‖L.h‖)
  set C_cpt : ℝ := KR * ((‖L.d₁‖ + ‖L.d₁‖⁻¹ + ‖L.d₂‖) * CL)
  refine ⟨C_cpt, by positivity, fun ρ hρ x hx ↦ ?_⟩
  have hlam : ‖ρ ^ 2‖ ≤ R ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hρ 2
  have hsolL := hKL (ρ ^ 2) (L.phiLeft (ρ ^ 2)) (L.phiDerivLeft (ρ ^ 2)) hlam
    (L.phi_isJumpODESol (ρ ^ 2)).1 L.b (right_mem_Icc.mpr L.hb_pos.le)
  rw [L.phiLeft_zero, L.phiDerivLeft_zero, norm_one] at hsolL
  have hphi_b : ‖L.phiLeft (ρ ^ 2) L.b‖ ≤ CL := by
    linarith [norm_nonneg (L.phiDerivLeft (ρ ^ 2) L.b)]
  have hphi'_b : ‖L.phiDerivLeft (ρ ^ 2) L.b‖ ≤ CL := by
    linarith [norm_nonneg (L.phiLeft (ρ ^ 2) L.b)]
  have hsolR := hKR (ρ ^ 2) (L.phiRight (ρ ^ 2)) (L.phiDerivRight (ρ ^ 2)) hlam
    (L.phi_isJumpODESol (ρ ^ 2)).2.1 x hx
  have hb_sum : ‖L.phiRight (ρ ^ 2) L.b‖ + ‖L.phiDerivRight (ρ ^ 2) L.b‖ ≤
      (‖L.d₁‖ + ‖L.d₁‖⁻¹ + ‖L.d₂‖) * CL := by
    rw [L.phiRight_b, L.phiDerivRight_b, norm_mul]
    have h1 : ‖L.d₁‖ * ‖L.phiLeft (ρ ^ 2) L.b‖ ≤ ‖L.d₁‖ * CL := by gcongr
    have h2 : ‖L.phiDerivLeft (ρ ^ 2) L.b / L.d₁ + L.d₂ * L.phiLeft (ρ ^ 2) L.b‖ ≤
        (‖L.d₁‖⁻¹ + ‖L.d₂‖) * CL := by
      calc
        ‖L.phiDerivLeft (ρ ^ 2) L.b / L.d₁ + L.d₂ * L.phiLeft (ρ ^ 2) L.b‖
            ≤ ‖L.phiDerivLeft (ρ ^ 2) L.b‖ / ‖L.d₁‖ + ‖L.d₂‖ * ‖L.phiLeft (ρ ^ 2) L.b‖ := by
              rw [← norm_div, ← norm_mul]; exact norm_add_le _ _
        _ = ‖L.d₁‖⁻¹ * ‖L.phiDerivLeft (ρ ^ 2) L.b‖ + ‖L.d₂‖ * ‖L.phiLeft (ρ ^ 2) L.b‖ := by
              rw [div_eq_inv_mul]
        _ ≤ ‖L.d₁‖⁻¹ * CL + ‖L.d₂‖ * CL := by gcongr
        _ = (‖L.d₁‖⁻¹ + ‖L.d₂‖) * CL := by ring
    linarith
  exact hsolR.trans (mul_le_mul_of_nonneg_left hb_sum (by positivity))

/-- Eq. (2.7) global exponential growth bound for `φ(x, ρ²)` on `[b, T]`:
`‖φ(x, ρ²)‖ ≤ C * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖`. -/
theorem phi_expGrowth_bound_right (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ C > (0 : ℝ), ∀ (ρ : ℂ), ∀ x ∈ Icc L.b L.T,
      ‖L.phiRight (ρ ^ 2) x‖ ≤
        C * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖ := by
  obtain ⟨ρ₀, hρ₀, C_as, hC_as, hasymp⟩ := phi_asymptotics_right L F
  obtain ⟨C_cpt, _, hcpt⟩ := phi_right_compact_bound L ρ₀
  set M_ω : ℝ := ‖L.omegaPlusL‖ + ‖L.omegaMinusL‖
  set C_large : ℝ := (M_ω * (1 + C_as)) / ‖L.a₂‖
  set C : ℝ := max C_large (max C_cpt 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun ρ x hx ↦ ?_⟩
  rcases le_total ρ₀ ‖ρ‖ with hlarge | hsmall
  · obtain ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, _, _, _, _,
        hε₁₁, hε₁₂, hε₂₁, hε₂₂, _, _, _, _, hphi, _⟩ := hasymp ρ hlarge x hx
    have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρ₀ hlarge
    obtain ⟨hp1, hn1⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₁ ρ L.hl₁_pos.le
    obtain ⟨hp2, hn2⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₂ ρ (sub_nonneg.mpr hx.1)
    rw [hphi]
    have hjb := jump_comb_norm_le (a := L.a₂)
      (ω₁ := L.omegaPlusL) (ω₂ := L.omegaMinusL)
      (ω₃ := L.omegaMinusL) (ω₄ := L.omegaPlusL)
      (scale := (1 : ℂ)) (scale' := (1 : ℂ))
      (by positivity) (by positivity) zero_le_one (norm_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
      (norm_one_add_le_of_div hC_as hρ_1 hε₁₁) (norm_one_add_le_of_div hC_as hρ_1 hε₁₂)
      (norm_one_add_le_of_div hC_as hρ_1 hε₂₁) (norm_one_add_le_of_div hC_as hρ_1 hε₂₂)
      (by simp) (by simp) hp1 hn1 hp2 hn2
    simp only [mul_one] at hjb ⊢
    exact hjb.trans (by gcongr; exact le_max_left _ _)
  · have hsum := hcpt ρ hsmall x hx
    have hle : ‖L.phiRight (ρ ^ 2) x‖ ≤ C_cpt := by
      linarith [norm_nonneg (L.phiDerivRight (ρ ^ 2) x)]
    have hE1 : 1 ≤ ‖expGrowthE L.a₁ ρ L.l₁‖ := norm_expGrowthE_ge_one L.a₁ ρ L.hl₁_pos.le
    have hE2 : 1 ≤ ‖expGrowthE L.a₂ ρ (x - L.b)‖ :=
      norm_expGrowthE_ge_one L.a₂ ρ (sub_nonneg.mpr hx.1)
    have hC_cpt : C_cpt ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      ‖L.phiRight (ρ ^ 2) x‖ ≤ C_cpt * 1 * 1 := by linarith
      _ ≤ C * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖ := by gcongr

/-- Weaker uniform bound on `[b, T]`:
`‖φ(x, ρ²)‖ ≤ C * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖`. -/
theorem phi_expGrowth_bound_right_weaker (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ C > (0 : ℝ), ∀ (ρ : ℂ), ∀ x ∈ Icc L.b L.T,
      ‖L.phiRight (ρ ^ 2) x‖ ≤
        C * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
  obtain ⟨C, hC, hbnd⟩ := phi_expGrowth_bound_right L F
  refine ⟨C, hC, fun ρ x hx ↦ ?_⟩
  have h1 := hbnd ρ x hx
  have hmono : ‖expGrowthE L.a₂ ρ (x - L.b)‖ ≤ ‖expGrowthE L.a₂ ρ L.l₂‖ := by
    rw [L.l₂_def]; exact norm_expGrowthE_mono_length L.a₂ ρ (sub_le_sub_right hx.2 L.b)
  exact h1.trans (by gcongr)

/-- Eq. (2.7) global exponential growth bound for `φ'(x, ρ²)` on `[b, T]` for `1 ≤ ‖ρ‖`:
`‖φ'(x, ρ²)‖ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖`. -/
theorem phiDeriv_expGrowth_bound_right (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ C > (0 : ℝ), ∀ (ρ : ℂ), 1 ≤ ‖ρ‖ → ∀ x ∈ Icc L.b L.T,
      ‖L.phiDerivRight (ρ ^ 2) x‖ ≤
        C * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖ := by
  obtain ⟨ρ₀, hρ₀, C_as, hC_as, hasymp⟩ := phi_asymptotics_right L F
  obtain ⟨C_cpt, _, hcpt⟩ := phi_right_compact_bound L ρ₀
  set M_ω : ℝ := ‖L.omegaPlusL‖ + ‖L.omegaMinusL‖
  set C_large : ℝ := ((M_ω * (1 + C_as)) / ‖L.a₂‖) * ‖L.a₂‖
  set C : ℝ := max C_large (max C_cpt 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun ρ hρ_1 x hx ↦ ?_⟩
  rcases le_total ρ₀ ‖ρ‖ with hlarge | hsmall
  · obtain ⟨_, _, _, _, δ₁₁, δ₁₂, δ₂₁, δ₂₂,
        _, _, _, _, hδ₁₁, hδ₁₂, hδ₂₁, hδ₂₂, _, hphi'⟩ := hasymp ρ hlarge x hx
    obtain ⟨hp1, hn1⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₁ ρ L.hl₁_pos.le
    obtain ⟨hp2, hn2⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₂ ρ (sub_nonneg.mpr hx.1)
    have hIpa : ‖Complex.I * ρ * L.a₂‖ = ‖ρ‖ * ‖L.a₂‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have hnIpa : ‖-Complex.I * ρ * L.a₂‖ = ‖ρ‖ * ‖L.a₂‖ := by
      rw [show -Complex.I * ρ * L.a₂ = -(Complex.I * ρ * L.a₂) by ring, norm_neg, hIpa]
    rw [hphi']
    have hjb := jump_comb_norm_le (a := L.a₂)
      (ω₁ := L.omegaPlusL) (ω₂ := L.omegaMinusL)
      (ω₃ := L.omegaMinusL) (ω₄ := L.omegaPlusL)
      (scale := Complex.I * ρ * L.a₂) (scale' := -Complex.I * ρ * L.a₂)
      (by positivity) (by positivity) (by positivity) (norm_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
      (norm_one_add_le_of_div hC_as hρ_1 hδ₁₁) (norm_one_add_le_of_div hC_as hρ_1 hδ₁₂)
      (norm_one_add_le_of_div hC_as hρ_1 hδ₂₁) (norm_one_add_le_of_div hC_as hρ_1 hδ₂₂)
      hIpa.le hnIpa.le hp1 hn1 hp2 hn2
    have hre : ((M_ω * (1 + C_as)) / ‖L.a₂‖) * (‖ρ‖ * ‖L.a₂‖) *
        ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖ =
        C_large * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖ := by
      dsimp only [C_large]; ring
    rw [hre] at hjb
    exact hjb.trans (by gcongr; exact le_max_left _ _)
  · have hsum := hcpt ρ hsmall x hx
    have hle : ‖L.phiDerivRight (ρ ^ 2) x‖ ≤ C_cpt := by
      linarith [norm_nonneg (L.phiRight (ρ ^ 2) x)]
    have hE1 : 1 ≤ ‖expGrowthE L.a₁ ρ L.l₁‖ := norm_expGrowthE_ge_one L.a₁ ρ L.hl₁_pos.le
    have hE2 : 1 ≤ ‖expGrowthE L.a₂ ρ (x - L.b)‖ :=
      norm_expGrowthE_ge_one L.a₂ ρ (sub_nonneg.mpr hx.1)
    have hC_cpt : C_cpt ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      ‖L.phiDerivRight (ρ ^ 2) x‖ ≤ C_cpt * 1 * 1 * 1 := by linarith
      _ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖ := by gcongr

/-- Eq. (2.7) global exponential growth bound for `ψ(x, ρ²)` on `[b, T]`:
`‖ψ(x, ρ²)‖ ≤ C * ‖expGrowthE L.a₂ ρ (L.T - x)‖`. -/
theorem psi_expGrowth_bound_right (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ C > (0 : ℝ), ∀ (ρ : ℂ), ∀ x ∈ Icc L.b L.T,
      ‖L.psiRight (ρ ^ 2) x‖ ≤ C * ‖expGrowthE L.a₂ ρ (L.T - x)‖ := by
  obtain ⟨ρ₀, hρ₀, C_as, hC_as, hasymp⟩ := psi_asymptotics_right L F
  obtain ⟨K, _, hK⟩ := intervalODESol_uniform_bound_right_of_norm_le L.a₂ L.hb_lt.le
    L.hq_int_right (sq_nonneg ρ₀)
  set C_cpt : ℝ := K * (1 + ‖L.H‖)
  set C : ℝ := max (1 + C_as) (max C_cpt 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun ρ x hx ↦ ?_⟩
  rcases le_total ρ₀ ‖ρ‖ with hlarge | hsmall
  · obtain ⟨ε₁, ε₂, _, _, hε₁, hε₂, _, _, hpsi, _⟩ := hasymp ρ hlarge x hx
    have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρ₀ hlarge
    have h1ε₁ : ‖1 + ε₁‖ ≤ 1 + C_as := norm_one_add_le_of_div hC_as hρ_1 hε₁
    have h1ε₂ : ‖1 + ε₂‖ ≤ 1 + C_as := norm_one_add_le_of_div hC_as hρ_1 hε₂
    obtain ⟨hp, hn⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₂ ρ (sub_nonneg.mpr hx.2)
    rw [hpsi]
    calc
      ‖(1 / 2 : ℂ) * (Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + ε₁) +
          Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + ε₂))‖
          ≤ (1 / 2) *
              (‖Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ))‖ * ‖1 + ε₁‖ +
               ‖Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ))‖ * ‖1 + ε₂‖) := by
            rw [norm_mul]
            have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [hhalf]
            gcongr
            calc
              ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
              _ = ‖Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ))‖ * ‖1 + ε₁‖ +
                  ‖Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ))‖ * ‖1 + ε₂‖ := by
                simp only [norm_mul]
      _ ≤ (1 / 2) * (‖expGrowthE L.a₂ ρ (L.T - x)‖ * (1 + C_as) +
              ‖expGrowthE L.a₂ ρ (L.T - x)‖ * (1 + C_as)) := by gcongr
      _ = (1 + C_as) * ‖expGrowthE L.a₂ ρ (L.T - x)‖ := by ring
      _ ≤ C * ‖expGrowthE L.a₂ ρ (L.T - x)‖ := by gcongr; exact le_max_left _ _
  · have hlam : ‖ρ ^ 2‖ ≤ ρ₀ ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hsmall 2
    have hsol := hK (ρ ^ 2) (L.psiRight (ρ ^ 2)) (L.psiDerivRight (ρ ^ 2)) hlam
      (L.psi_isJumpODESol (ρ ^ 2)).2.1 x hx
    rw [L.psiRight_T, L.psiDerivRight_T, norm_one, norm_neg] at hsol
    have hle_cpt : ‖L.psiRight (ρ ^ 2) x‖ ≤ C_cpt := by
      linarith [norm_nonneg (L.psiDerivRight (ρ ^ 2) x)]
    have hE1 : 1 ≤ ‖expGrowthE L.a₂ ρ (L.T - x)‖ :=
      norm_expGrowthE_ge_one L.a₂ ρ (sub_nonneg.mpr hx.2)
    have hC_cpt : C_cpt ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      ‖L.psiRight (ρ ^ 2) x‖ ≤ C_cpt * 1 := by linarith
      _ ≤ C * ‖expGrowthE L.a₂ ρ (L.T - x)‖ := by gcongr

/-- Eq. (2.7) global exponential growth bound for `ψ'(x, ρ²)` on `[b, T]` for `1 ≤ ‖ρ‖`:
`‖ψ'(x, ρ²)‖ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖`. -/
theorem psiDeriv_expGrowth_bound_right (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ C > (0 : ℝ), ∀ (ρ : ℂ), 1 ≤ ‖ρ‖ → ∀ x ∈ Icc L.b L.T,
      ‖L.psiDerivRight (ρ ^ 2) x‖ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖ := by
  obtain ⟨ρ₀, hρ₀, C_as, hC_as, hasymp⟩ := psi_asymptotics_right L F
  obtain ⟨K, _, hK⟩ := intervalODESol_uniform_bound_right_of_norm_le L.a₂ L.hb_lt.le
    L.hq_int_right (sq_nonneg ρ₀)
  set C_cpt : ℝ := K * (1 + ‖L.H‖)
  set C : ℝ := max (‖L.a₂‖ * (1 + C_as)) (max C_cpt 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun ρ hρ_1 x hx ↦ ?_⟩
  rcases le_total ρ₀ ‖ρ‖ with hlarge | hsmall
  · obtain ⟨_, _, δ₁, δ₂, _, _, hδ₁, hδ₂, _, hpsi'⟩ := hasymp ρ hlarge x hx
    have h1δ₁ : ‖1 + δ₁‖ ≤ 1 + C_as := norm_one_add_le_of_div hC_as hρ_1 hδ₁
    have h1δ₂ : ‖1 + δ₂‖ ≤ 1 + C_as := norm_one_add_le_of_div hC_as hρ_1 hδ₂
    obtain ⟨hp, hn⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₂ ρ (sub_nonneg.mpr hx.2)
    have hIpa : ‖Complex.I * ρ * L.a₂‖ = ‖ρ‖ * ‖L.a₂‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have hnIpa : ‖-Complex.I * ρ * L.a₂‖ = ‖ρ‖ * ‖L.a₂‖ := by
      rw [show -Complex.I * ρ * L.a₂ = -(Complex.I * ρ * L.a₂) by ring, norm_neg, hIpa]
    rw [hpsi']
    calc
      ‖(1 / 2 : ℂ) * ((-Complex.I * ρ * L.a₂) *
            Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + δ₁) +
          (Complex.I * ρ * L.a₂) *
            Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + δ₂))‖
          ≤ (1 / 2) *
              (‖ρ‖ * ‖L.a₂‖ *
                  ‖Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ))‖ * ‖1 + δ₁‖ +
               ‖ρ‖ * ‖L.a₂‖ *
                  ‖Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ))‖ * ‖1 + δ₂‖) := by
            rw [norm_mul]
            have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [hhalf]
            gcongr
            calc
              ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
              _ = ‖ρ‖ * ‖L.a₂‖ *
                    ‖Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ))‖ * ‖1 + δ₁‖ +
                  ‖ρ‖ * ‖L.a₂‖ *
                    ‖Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ))‖ * ‖1 + δ₂‖ := by
                simp only [norm_mul, hnIpa, hIpa]
      _ ≤ (1 / 2) * (‖ρ‖ * ‖L.a₂‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖ * (1 + C_as) +
              ‖ρ‖ * ‖L.a₂‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖ * (1 + C_as)) := by gcongr
      _ = (‖L.a₂‖ * (1 + C_as)) * ‖ρ‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖ := by ring
      _ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖ := by gcongr; exact le_max_left _ _
  · have hlam : ‖ρ ^ 2‖ ≤ ρ₀ ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hsmall 2
    have hsol := hK (ρ ^ 2) (L.psiRight (ρ ^ 2)) (L.psiDerivRight (ρ ^ 2)) hlam
      (L.psi_isJumpODESol (ρ ^ 2)).2.1 x hx
    rw [L.psiRight_T, L.psiDerivRight_T, norm_one, norm_neg] at hsol
    have hle_cpt : ‖L.psiDerivRight (ρ ^ 2) x‖ ≤ C_cpt := by
      linarith [norm_nonneg (L.psiRight (ρ ^ 2) x)]
    have hE1 : 1 ≤ ‖expGrowthE L.a₂ ρ (L.T - x)‖ :=
      norm_expGrowthE_ge_one L.a₂ ρ (sub_nonneg.mpr hx.2)
    have hC_cpt : C_cpt ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      ‖L.psiDerivRight (ρ ^ 2) x‖ ≤ C_cpt * 1 * 1 := by linarith
      _ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖ := by gcongr

private lemma psi_left_compact_bound (L : JumpSturmLiouville) (R : ℝ) :
    ∃ C_cpt ≥ (0 : ℝ), ∀ (ρ : ℂ), ‖ρ‖ ≤ R → ∀ x ∈ Icc 0 L.b,
      ‖L.psiLeft (ρ ^ 2) x‖ + ‖L.psiDerivLeft (ρ ^ 2) x‖ ≤ C_cpt := by
  obtain ⟨KR, _, hKR⟩ := intervalODESol_uniform_bound_right_of_norm_le L.a₂ L.hb_lt.le
    L.hq_int_right (sq_nonneg R)
  obtain ⟨KL, _, hKL⟩ := intervalODESol_uniform_bound_right_of_norm_le L.a₁ L.hb_pos.le
    L.hq_int_left (sq_nonneg R)
  set CR : ℝ := KR * (1 + ‖L.H‖)
  set C_cpt : ℝ := KL * ((‖L.d₁‖⁻¹ + ‖L.d₁‖ + ‖L.d₂‖) * CR)
  refine ⟨C_cpt, by positivity, fun ρ hρ x hx ↦ ?_⟩
  have hlam : ‖ρ ^ 2‖ ≤ R ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hρ 2
  have hsolR := hKR (ρ ^ 2) (L.psiRight (ρ ^ 2)) (L.psiDerivRight (ρ ^ 2)) hlam
    (L.psi_isJumpODESol (ρ ^ 2)).2.1 L.b (left_mem_Icc.mpr L.hb_lt.le)
  rw [L.psiRight_T, L.psiDerivRight_T, norm_one, norm_neg] at hsolR
  have hpsi_b : ‖L.psiRight (ρ ^ 2) L.b‖ ≤ CR := by
    linarith [norm_nonneg (L.psiDerivRight (ρ ^ 2) L.b)]
  have hpsi'_b : ‖L.psiDerivRight (ρ ^ 2) L.b‖ ≤ CR := by
    linarith [norm_nonneg (L.psiRight (ρ ^ 2) L.b)]
  have hsolL := hKL (ρ ^ 2) (L.psiLeft (ρ ^ 2)) (L.psiDerivLeft (ρ ^ 2)) hlam
    (L.psi_isJumpODESol (ρ ^ 2)).1 x hx
  have hb_sum : ‖L.psiLeft (ρ ^ 2) L.b‖ + ‖L.psiDerivLeft (ρ ^ 2) L.b‖ ≤
      (‖L.d₁‖⁻¹ + ‖L.d₁‖ + ‖L.d₂‖) * CR := by
    rw [L.psiLeft_b, L.psiDerivLeft_b, norm_div, div_eq_inv_mul]
    have h1 : ‖L.d₁‖⁻¹ * ‖L.psiRight (ρ ^ 2) L.b‖ ≤ ‖L.d₁‖⁻¹ * CR := by gcongr
    have h2 : ‖L.d₁ * L.psiDerivRight (ρ ^ 2) L.b - L.d₂ * L.psiRight (ρ ^ 2) L.b‖ ≤
        (‖L.d₁‖ + ‖L.d₂‖) * CR := by
      calc
        ‖L.d₁ * L.psiDerivRight (ρ ^ 2) L.b - L.d₂ * L.psiRight (ρ ^ 2) L.b‖
            ≤ ‖L.d₁ * L.psiDerivRight (ρ ^ 2) L.b‖ + ‖L.d₂ * L.psiRight (ρ ^ 2) L.b‖ :=
          norm_sub_le _ _
        _ = ‖L.d₁‖ * ‖L.psiDerivRight (ρ ^ 2) L.b‖ + ‖L.d₂‖ * ‖L.psiRight (ρ ^ 2) L.b‖ := by
          rw [norm_mul, norm_mul]
        _ ≤ ‖L.d₁‖ * CR + ‖L.d₂‖ * CR := by gcongr
        _ = (‖L.d₁‖ + ‖L.d₂‖) * CR := by ring
    linarith
  exact hsolL.trans (mul_le_mul_of_nonneg_left hb_sum (by positivity))

/-- Eq. (2.7) global exponential growth bound for `ψ(x, ρ²)` on `[0, b]`:
`‖ψ(x, ρ²)‖ ≤ C * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖`. -/
theorem psi_expGrowth_bound_left (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ C > (0 : ℝ), ∀ (ρ : ℂ), ∀ x ∈ Icc 0 L.b,
      ‖L.psiLeft (ρ ^ 2) x‖ ≤
        C * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖ := by
  obtain ⟨ρ₀, hρ₀, C_as, hC_as, hasymp⟩ := psi_asymptotics_left L F
  obtain ⟨C_cpt, _, hcpt⟩ := psi_left_compact_bound L ρ₀
  set M_ω : ℝ := ‖L.omegaPlusL‖ + ‖L.omegaMinusL‖
  set C_large : ℝ := (M_ω * (1 + C_as)) / ‖L.a₁‖
  set C : ℝ := max C_large (max C_cpt 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun ρ x hx ↦ ?_⟩
  rcases le_total ρ₀ ‖ρ‖ with hlarge | hsmall
  · obtain ⟨ε₁₁, ε₁₂, ε₂₁, ε₂₂, _, _, _, _,
        hε₁₁, hε₁₂, hε₂₁, hε₂₂, _, _, _, _, hpsi, _⟩ := hasymp ρ hlarge x hx
    have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρ₀ hlarge
    obtain ⟨hp2, hn2⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₂ ρ L.hl₂_pos.le
    obtain ⟨hp1, hn1⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₁ ρ (sub_nonneg.mpr hx.2)
    have hpsi' : L.psiLeft (ρ ^ 2) x = (4 * L.a₁)⁻¹ *
        ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₁₁) +
          (-L.omegaMinusL) * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₁₂)) *
            (1 : ℂ) * Complex.exp (Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)) +
         ((-L.omegaMinusL) * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₂₁) +
          L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + ε₂₂)) *
            (1 : ℂ) * Complex.exp (-Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ))) := by
      rw [hpsi]; ring
    rw [hpsi']
    have hjb := jump_comb_norm_le (a := L.a₁) (M_ω := M_ω)
      (ω₁ := L.omegaPlusL) (ω₂ := -L.omegaMinusL)
      (ω₃ := -L.omegaMinusL) (ω₄ := L.omegaPlusL)
      (scale := (1 : ℂ)) (scale' := (1 : ℂ))
      (by positivity) (by positivity) zero_le_one (norm_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg _))
      (by rw [norm_neg]; exact le_add_of_nonneg_left (norm_nonneg _))
      (by rw [norm_neg]; exact le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))
      (norm_one_add_le_of_div hC_as hρ_1 hε₁₁) (norm_one_add_le_of_div hC_as hρ_1 hε₁₂)
      (norm_one_add_le_of_div hC_as hρ_1 hε₂₁) (norm_one_add_le_of_div hC_as hρ_1 hε₂₂)
      (by simp) (by simp) hp2 hn2 hp1 hn1
    simp only [mul_one] at hjb ⊢
    exact hjb.trans (by gcongr; exact le_max_left _ _)
  · have hsum := hcpt ρ hsmall x hx
    have hle : ‖L.psiLeft (ρ ^ 2) x‖ ≤ C_cpt := by
      linarith [norm_nonneg (L.psiDerivLeft (ρ ^ 2) x)]
    have hE2 : 1 ≤ ‖expGrowthE L.a₂ ρ L.l₂‖ := norm_expGrowthE_ge_one L.a₂ ρ L.hl₂_pos.le
    have hE1 : 1 ≤ ‖expGrowthE L.a₁ ρ (L.b - x)‖ :=
      norm_expGrowthE_ge_one L.a₁ ρ (sub_nonneg.mpr hx.2)
    have hC_cpt : C_cpt ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      ‖L.psiLeft (ρ ^ 2) x‖ ≤ C_cpt * 1 * 1 := by linarith
      _ ≤ C * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖ := by gcongr

/-- Eq. (2.7) global exponential growth bound for `ψ'(x, ρ²)` on `[0, b]` for `1 ≤ ‖ρ‖`:
`‖ψ'(x, ρ²)‖ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖`. -/
theorem psiDeriv_expGrowth_bound_left (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ C > (0 : ℝ), ∀ (ρ : ℂ), 1 ≤ ‖ρ‖ → ∀ x ∈ Icc 0 L.b,
      ‖L.psiDerivLeft (ρ ^ 2) x‖ ≤
        C * ‖ρ‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖ := by
  obtain ⟨ρ₀, hρ₀, C_as, hC_as, hasymp⟩ := psi_asymptotics_left L F
  obtain ⟨C_cpt, _, hcpt⟩ := psi_left_compact_bound L ρ₀
  set M_ω : ℝ := ‖L.omegaPlusL‖ + ‖L.omegaMinusL‖
  set C_large : ℝ := ((M_ω * (1 + C_as)) / ‖L.a₁‖) * ‖L.a₁‖
  set C : ℝ := max C_large (max C_cpt 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun ρ hρ_1 x hx ↦ ?_⟩
  rcases le_total ρ₀ ‖ρ‖ with hlarge | hsmall
  · obtain ⟨_, _, _, _, δ₁₁, δ₁₂, δ₂₁, δ₂₂,
        _, _, _, _, hδ₁₁, hδ₁₂, hδ₂₁, hδ₂₂, _, hpsi'⟩ := hasymp ρ hlarge x hx
    obtain ⟨hp2, hn2⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₂ ρ L.hl₂_pos.le
    obtain ⟨hp1, hn1⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₁ ρ (sub_nonneg.mpr hx.2)
    have hIpa : ‖Complex.I * ρ * L.a₁‖ = ‖ρ‖ * ‖L.a₁‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have hnIpa : ‖-Complex.I * ρ * L.a₁‖ = ‖ρ‖ * ‖L.a₁‖ := by
      rw [show -Complex.I * ρ * L.a₁ = -(Complex.I * ρ * L.a₁) by ring, norm_neg, hIpa]
    have hpsi'' : L.psiDerivLeft (ρ ^ 2) x = (4 * L.a₁)⁻¹ *
        ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₁₁) +
          (-L.omegaMinusL) * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₁₂)) *
            (-Complex.I * ρ * L.a₁) * Complex.exp (Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)) +
         ((-L.omegaMinusL) * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₂₁) +
          L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (1 + δ₂₂)) *
            (Complex.I * ρ * L.a₁) *
            Complex.exp (-Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ))) := by
      rw [hpsi']; ring
    rw [hpsi'']
    have hjb := jump_comb_norm_le (a := L.a₁) (M_ω := M_ω)
      (ω₁ := L.omegaPlusL) (ω₂ := -L.omegaMinusL)
      (ω₃ := -L.omegaMinusL) (ω₄ := L.omegaPlusL)
      (scale := -Complex.I * ρ * L.a₁) (scale' := Complex.I * ρ * L.a₁)
      (by positivity) (by positivity) (by positivity) (norm_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg _))
      (by rw [norm_neg]; exact le_add_of_nonneg_left (norm_nonneg _))
      (by rw [norm_neg]; exact le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))
      (norm_one_add_le_of_div hC_as hρ_1 hδ₁₁) (norm_one_add_le_of_div hC_as hρ_1 hδ₁₂)
      (norm_one_add_le_of_div hC_as hρ_1 hδ₂₁) (norm_one_add_le_of_div hC_as hρ_1 hδ₂₂)
      hnIpa.le hIpa.le hp2 hn2 hp1 hn1
    have hre : ((M_ω * (1 + C_as)) / ‖L.a₁‖) * (‖ρ‖ * ‖L.a₁‖) *
        ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖ =
        C_large * ‖ρ‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖ := by
      dsimp only [C_large]; ring
    rw [hre] at hjb
    exact hjb.trans (by gcongr; exact le_max_left _ _)
  · have hsum := hcpt ρ hsmall x hx
    have hle : ‖L.psiDerivLeft (ρ ^ 2) x‖ ≤ C_cpt := by
      linarith [norm_nonneg (L.psiLeft (ρ ^ 2) x)]
    have hE2 : 1 ≤ ‖expGrowthE L.a₂ ρ L.l₂‖ := norm_expGrowthE_ge_one L.a₂ ρ L.hl₂_pos.le
    have hE1 : 1 ≤ ‖expGrowthE L.a₁ ρ (L.b - x)‖ :=
      norm_expGrowthE_ge_one L.a₁ ρ (sub_nonneg.mpr hx.2)
    have hC_cpt : C_cpt ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      ‖L.psiDerivLeft (ρ ^ 2) x‖ ≤ C_cpt * 1 * 1 * 1 := by linarith
      _ ≤ C * ‖ρ‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖ := by gcongr

end Papers.arxiv_2402_05697
