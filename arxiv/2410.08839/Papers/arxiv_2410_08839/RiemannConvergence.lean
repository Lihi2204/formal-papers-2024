module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Agustin, Xavier Mestre, "Exploiting
   Multiple Polarizations in Extra Large Holographic MIMO", arXiv:2410.08839 (v1),
   https://arxiv.org/abs/2410.08839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08839.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform 1D and 2D Symmetric-Grid Riemann Sum Convergence

Proves uniform 1D and 2D symmetric-grid Riemann-sum convergence theorems for continuous integrands
and matrix/real-to-complex limit helpers for `arXiv:2410.08839v1` (Propositions 1–4, App. B–C).

## Main declarations
- `tendsto_ulaAverage_of_continuousOn`, `tendsto_ulaAverage_of_continuous`
- `tendsto_upaAverage_of_continuousOn`, `tendsto_upaAverage_of_continuous`,
  `tendsto_upaAverage_mul_of_continuousOn`, `tendsto_upaAverage_mul_of_continuous`
- `tendsto_matrix_of_entrywise`, `tendsto_complex_of_real`
-/

public section
noncomputable section

open scoped BigOperators Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2410_08839

/-! ### 1. Matrix and Scalar Limit Helpers -/

/-- Entrywise convergence implies convergence of matrices in the product topology. -/
theorem tendsto_matrix_of_entrywise {α m n R : Type*} [TopologicalSpace R]
    {l : Filter α} {A : α → Matrix m n R} {B : Matrix m n R}
    (h : ∀ i j, Tendsto (fun a ↦ A a i j) l (𝓝 (B i j))) : Tendsto A l (𝓝 B) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j

/-- Convergence of real-valued functions lifts to convergence in `ℂ`. -/
theorem tendsto_complex_of_real {α : Type*} {l : Filter α} {f : α → ℝ} {x : ℝ}
    (hf : Tendsto f l (𝓝 x)) : Tendsto (fun a ↦ (f a : ℂ)) l (𝓝 (x : ℂ)) :=
  (Complex.continuous_ofReal.tendsto x).comp hf

/-! ### 2. Grid Decomposition and Interval Integral Helpers -/

private def gridPt (M : ℕ) (Δ : ℝ) (j : ℕ) : ℝ := (-(M : ℝ) + (j : ℝ)) * Δ
private lemma gridPt_zero (M : ℕ) (Δ : ℝ) : gridPt M Δ 0 = -((M : ℝ) * Δ) := by simp [gridPt]
private lemma gridPt_end (M : ℕ) (Δ : ℝ) : gridPt M Δ (2 * M) = (M : ℝ) * Δ := by
  simp only [gridPt, Nat.cast_mul, Nat.cast_ofNat]; ring
private lemma gridPt_sub (M : ℕ) (Δ : ℝ) (j : ℕ) : gridPt M Δ (j + 1) - gridPt M Δ j = Δ := by
  simp only [gridPt, Nat.cast_add, Nat.cast_one]; ring
private lemma gridPt_le_succ {M : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (j : ℕ) :
    gridPt M Δ j ≤ gridPt M Δ (j + 1) := by linarith [gridPt_sub M Δ j]

private lemma gridPt_mem_Icc {M : ℕ} {Δ R : ℝ} (hΔ : 0 ≤ Δ) (hMR : (M : ℝ) * Δ ≤ R)
    {j : ℕ} (hj : j ≤ 2 * M) : gridPt M Δ j ∈ Icc (-R) R := by
  have hjR : (j : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hj
  rw [gridPt]
  exact ⟨(neg_le_neg hMR).trans ((show -((M : ℝ) * Δ) = (-(M : ℝ)) * Δ by ring).symm ▸
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg j)) hΔ),
    (mul_le_mul_of_nonneg_right (show -(M : ℝ) + (j : ℝ) ≤ (M : ℝ) by linarith) hΔ).trans hMR⟩

private lemma gridPt_Icc_subset {M : ℕ} {Δ R : ℝ} (hΔ : 0 ≤ Δ) (hMR : (M : ℝ) * Δ ≤ R)
    {j : ℕ} (hj : j < 2 * M) : Icc (gridPt M Δ j) (gridPt M Δ (j + 1)) ⊆ Icc (-R) R :=
  Icc_subset_Icc (gridPt_mem_Icc hΔ hMR hj.le).1 (gridPt_mem_Icc hΔ hMR hj).2

private lemma sum_ulaIdx_gridPt (M : ℕ) (Δ : ℝ) (f : ℝ → ℝ) :
    ∑ m : UlaIdx M, f ((m.1 : ℝ) * Δ) =
      (∑ j ∈ Finset.range (2 * M), f (gridPt M Δ j)) + f ((M : ℝ) * Δ) := by
  rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.Icc (-(M : ℤ)) (M : ℤ))
      (fun m : ℤ ↦ f ((m : ℝ) * Δ)),
    ← Finset.insert_right_Ico (show -(M : ℤ) ≤ (M : ℤ) by omega),
    Finset.sum_insert Finset.right_notMem_Ico, add_comm]
  refine congrArg (· + f ((M : ℝ) * Δ)) (Finset.sum_bij (fun (j : ℕ) _ ↦ -(M : ℤ) + (j : ℤ))
    (fun j hj ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hj; omega))
    (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ⟨(k + (M : ℤ)).toNat, Finset.mem_range.mpr
      (by rw [Finset.mem_Ico] at hk; omega), by rw [Finset.mem_Ico] at hk; omega⟩)
    (fun j _ ↦ by simp [gridPt])).symm

private lemma exists_bound_on_prod_Icc {R_x R_y : ℝ} {F : ℝ × ℝ → ℝ} (hRx : 0 ≤ R_x)
    (hRy : 0 ≤ R_y) (hF : ContinuousOn F (Icc (-R_x) R_x ×ˢ Icc (-R_y) R_y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc (-R_x) R_x ×ˢ Icc (-R_y) R_y, |F p| ≤ C := by
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.mpr (by linarith)).prod (nonempty_Icc.mpr (by linarith)))
    (continuous_abs.comp_continuousOn hF)
  exact ⟨|F p₀| + 1, by positivity, fun p hp ↦
    le_trans (hp₀ hp : |F p| ≤ |F p₀|) (le_add_of_nonneg_right zero_le_one)⟩

private lemma abs_integral_le_const_mul_abs {a b C R : ℝ} {f : ℝ → ℝ}
    (ha : a ∈ Icc (-R) R) (hb : b ∈ Icc (-R) R) (hC : ∀ y ∈ Icc (-R) R, |f y| ≤ C) :
    |∫ y in a..b, f y| ≤ C * |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C) (f := f)
    fun y hy ↦ by rw [Real.norm_eq_abs]; exact hC y (uIcc_subset_Icc ha hb (Ioc_subset_Icc_self hy))
  rwa [Real.norm_eq_abs] at h

private lemma abs_sub_integral_le {a b c ε : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hbd : ∀ y ∈ Icc a b, |c - g y| ≤ ε) :
    |(b - a) * c - ∫ y in a..b, g y| ≤ ε * (b - a) := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub intervalIntegrable_const hg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ε)
    (f := fun y ↦ c - g y) fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact hbd y (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hy))
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h

private lemma abs_integral_symm_sub_le {u L R C : ℝ} {f : ℝ → ℝ} (hu0 : 0 ≤ u) (huR : u ≤ R)
    (hL0 : 0 ≤ L) (hLR : L ≤ R) (hf : ContinuousOn f (Icc (-R) R))
    (hC : ∀ y ∈ Icc (-R) R, |f y| ≤ C) :
    |(∫ y in (-u)..u, f y) - ∫ y in (-L)..L, f y| ≤ 2 * C * |u - L| := by
  have mem : ∀ {z}, 0 ≤ z → z ≤ R → z ∈ Icc (-R) R ∧ -z ∈ Icc (-R) R :=
    fun hz0 hzR ↦ ⟨⟨by linarith, hzR⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨hum, hnum⟩ := mem hu0 huR; obtain ⟨hLm, hnLm⟩ := mem hL0 hLR
  have hint : ∀ a b, a ∈ Icc (-R) R → b ∈ Icc (-R) R → IntervalIntegrable f volume a b :=
    fun a b ha hb ↦ (hf.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint (-u) (-L) hnum hnLm) (hint (-L) L hnLm hLm)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint (-u) L hnum hLm) (hint L u hLm hum)
  rw [show (∫ y in (-u)..u, f y) - ∫ y in (-L)..L, f y =
      (∫ y in (-u)..(-L), f y) + ∫ y in L..u, f y by linarith]
  have b1 := abs_integral_le_const_mul_abs hnum hnLm hC
  rw [show -L - -u = u - L by ring] at b1
  linarith [abs_add_le (∫ y in (-u)..(-L), f y) (∫ y in L..u, f y),
    abs_integral_le_const_mul_abs hLm hum hC]

private lemma integral_symm_eq_sum_range {M : ℕ} {Δ R : ℝ} {f : ℝ → ℝ}
    (hΔ : 0 ≤ Δ) (hMR : (M : ℝ) * Δ ≤ R) (hf : ContinuousOn f (Icc (-R) R)) :
    ∑ j ∈ Finset.range (2 * M), ∫ y in gridPt M Δ j..gridPt M Δ (j + 1), f y =
      ∫ y in -((M : ℝ) * Δ)..((M : ℝ) * Δ), f y := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := gridPt M Δ) (n := 2 * M) fun j hj ↦ (hf.mono
      ((uIcc_of_le (gridPt_le_succ hΔ j)).symm ▸ gridPt_Icc_subset hΔ hMR hj)).intervalIntegrable
  simpa [gridPt_zero, gridPt_end] using hsum

private lemma tendsto_denom_1d {α : Type*} {l : Filter α} {M : α → ℕ} {Δ : α → ℝ} {L : ℝ}
    (hΔ : Tendsto Δ l (𝓝 0)) (hL : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) :
    Tendsto (fun a ↦ ((2 * M a + 1 : ℕ) : ℝ) * Δ a) l (𝓝 (2 * L)) := by
  have hcast : (fun a ↦ ((2 * M a + 1 : ℕ) : ℝ) * Δ a) =
      fun a ↦ 2 * ((M a : ℝ) * Δ a) + Δ a := by ext a; push_cast; ring
  rw [hcast, show 2 * L = 2 * L + 0 by ring]; exact (tendsto_const_nhds.mul hL).add hΔ

private lemma abs_add3_le (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

private lemma dist_gridPt_lt {M : ℕ} {Δ δ y : ℝ} {j : ℕ} (hΔδ : Δ < δ)
    (hy : y ∈ Icc (gridPt M Δ j) (gridPt M Δ (j + 1))) : dist (gridPt M Δ j) y < δ := by
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  exact (sub_le_sub_right hy.2 _).trans_lt (by rw [gridPt_sub]; exact hΔδ)

/-! ### 3. 2D Symmetric-Grid Riemann Sum Convergence -/

private lemma continuousOn_intervalIntegral_prod {R_x R_y a b : ℝ} {F : ℝ × ℝ → ℝ}
    (ha : a ∈ Icc (-R_y) R_y) (hb : b ∈ Icc (-R_y) R_y)
    (hF : ContinuousOn F (Icc (-R_x) R_x ×ˢ Icc (-R_y) R_y)) :
    ContinuousOn (fun x ↦ ∫ y in a..b, F (x, y)) (Icc (-R_x) R_x) := by
  rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF)
    (ε / (|b - a| + 1)) (by positivity)
  refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
  have hint : ∀ z ∈ Icc (-R_x) R_x, IntervalIntegrable (fun y ↦ F (z, y)) volume a b :=
    fun z hz ↦ (hF.comp (Continuous.prodMk_right z).continuousOn
      fun y hy ↦ ⟨hz, uIcc_subset_Icc ha hb hy⟩).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint x hx) (hint x₀ hx₀)]
  have hbd := abs_integral_le_const_mul_abs ha hb (R := R_y) fun y hyR ↦ by
    simpa only [Real.dist_eq] using (hδ (x, y) ⟨hx, hyR⟩ (x₀, y) ⟨hx₀, hyR⟩
      (by rw [Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨hdist, hδ_pos⟩)).le
  refine hbd.trans_lt (by rw [div_mul_eq_mul_div,
    div_lt_iff₀ (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)]; nlinarith [abs_nonneg (b - a)])

private lemma double_integral_symm_eq_sum_range {K M : ℕ} {Δ R_x R_y : ℝ} {F : ℝ × ℝ → ℝ}
    (hΔ : 0 ≤ Δ) (hKR : (K : ℝ) * Δ ≤ R_x) (hMR : (M : ℝ) * Δ ≤ R_y)
    (hF : ContinuousOn F (Icc (-R_x) R_x ×ˢ Icc (-R_y) R_y)) :
    ∑ i ∈ Finset.range (2 * K), ∑ j ∈ Finset.range (2 * M),
        ∫ x in gridPt K Δ i..gridPt K Δ (i + 1),
          ∫ y in gridPt M Δ j..gridPt M Δ (j + 1), F (x, y) =
      ∫ x in -((K : ℝ) * Δ)..((K : ℝ) * Δ),
        ∫ y in -((M : ℝ) * Δ)..((M : ℝ) * Δ), F (x, y) := by
  have hMnn : 0 ≤ (M : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ
  have houter := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := gridPt K Δ) (n := 2 * K) fun i hi ↦ ((continuousOn_intervalIntegral_prod
      (⟨neg_le_neg hMR, by linarith⟩ : -((M : ℝ) * Δ) ∈ Icc (-R_y) R_y) ⟨by linarith, hMR⟩ hF).mono
      ((uIcc_of_le (gridPt_le_succ hΔ i)).symm ▸ gridPt_Icc_subset hΔ hKR hi)).intervalIntegrable
  simp only [gridPt_zero, gridPt_end] at houter; rw [← houter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hinner : ∀ x ∈ uIcc (gridPt K Δ i) (gridPt K Δ (i + 1)),
      (∑ j ∈ Finset.range (2 * M), ∫ y in gridPt M Δ j..gridPt M Δ (j + 1), F (x, y)) =
        ∫ y in -((M : ℝ) * Δ)..((M : ℝ) * Δ), F (x, y) := fun x hx ↦
    integral_symm_eq_sum_range hΔ hMR (hF.comp (Continuous.prodMk_right x).continuousOn
      fun y hy ↦ ⟨gridPt_Icc_subset hΔ hKR (Finset.mem_range.mp hi)
        (uIcc_of_le (gridPt_le_succ hΔ i) ▸ hx), hy⟩)
  rw [← intervalIntegral.integral_congr hinner, intervalIntegral.integral_finsetSum]
  intro j hj
  exact ((continuousOn_intervalIntegral_prod (gridPt_mem_Icc hΔ hMR (Finset.mem_range.mp hj).le)
    (gridPt_mem_Icc hΔ hMR (Finset.mem_range.mp hj)) hF).mono
    ((uIcc_of_le (gridPt_le_succ hΔ i)).symm ▸
      gridPt_Icc_subset hΔ hKR (Finset.mem_range.mp hi))).intervalIntegrable

private lemma sum_txIdx_split (K M : ℕ) (Δ : ℝ) (F : ℝ × ℝ → ℝ) :
    ∑ k : UlaIdx K, ∑ m : UlaIdx M, F ((k.1 : ℝ) * Δ, (m.1 : ℝ) * Δ) =
      (∑ i ∈ Finset.range (2 * K), ∑ j ∈ Finset.range (2 * M), F (gridPt K Δ i, gridPt M Δ j)) +
      (∑ i ∈ Finset.range (2 * K), F (gridPt K Δ i, (M : ℝ) * Δ)) +
      (∑ j ∈ Finset.range (2 * M), F ((K : ℝ) * Δ, gridPt M Δ j)) +
      F ((K : ℝ) * Δ, (M : ℝ) * Δ) := by
  simp_rw [fun k : ℤ ↦ sum_ulaIdx_gridPt M Δ (fun y ↦ F ((k : ℝ) * Δ, y)), Finset.sum_add_distrib]
  rw [sum_ulaIdx_gridPt K Δ (fun x ↦ ∑ j ∈ Finset.range (2 * M), F (x, gridPt M Δ j)),
    sum_ulaIdx_gridPt K Δ (fun x ↦ F (x, (M : ℝ) * Δ))]; ring

private lemma upa_tail_bound {R_x R_y L_x L_y u v C ε : ℝ} {F : ℝ × ℝ → ℝ}
    (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y) (hLxR : L_x < R_x) (hLyR : L_y < R_y)
    (hu0 : 0 < u) (hv0 : 0 < v) (huRx : u < R_x) (hvRy : v < R_y) (hC_pos : 0 < C)
    (hC : ∀ p ∈ Icc (-R_x) R_x ×ˢ Icc (-R_y) R_y, |F p| ≤ C)
    (hF : ContinuousOn F (Icc (-R_x) R_x ×ˢ Icc (-R_y) R_y))
    (hLxu : |u - L_x| < ε / (24 * R_y * C)) (hLyv : |v - L_y| < ε / (24 * R_x * C)) :
    |(∫ x in (-u)..u, ∫ y in (-v)..v, F (x, y)) -
      ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, F (x, y)| < ε / 3 := by
  have hRx_pos : 0 < R_x := hLx_pos.trans hLxR
  have hRy_pos : 0 < R_y := hLy_pos.trans hLyR
  have h_ov := continuousOn_intervalIntegral_prod (R_x := R_x) (R_y := R_y)
    ⟨neg_le_neg hvRy.le, by linarith⟩ ⟨by linarith, hvRy.le⟩ hF
  have h_oL := continuousOn_intervalIntegral_prod (R_x := R_x) (R_y := R_y)
    ⟨neg_le_neg hLyR.le, by linarith⟩ ⟨by linarith, hLyR.le⟩ hF
  have hint_sub : |(∫ x in (-u)..u, ∫ y in (-v)..v, F (x, y)) -
      ∫ x in (-u)..u, ∫ y in (-L_y)..L_y, F (x, y)| ≤ 4 * R_x * C * |v - L_y| := by
    have hum : u ∈ Icc (-R_x) R_x := ⟨by linarith, huRx.le⟩
    have hnum : -u ∈ Icc (-R_x) R_x := ⟨by linarith, by linarith⟩
    have hsub := uIcc_subset_Icc hnum hum
    rw [← intervalIntegral.integral_sub (h_ov.mono hsub).intervalIntegrable
      (h_oL.mono hsub).intervalIntegrable]
    have hbd := abs_integral_le_const_mul_abs hnum hum fun x hxR ↦
      abs_integral_symm_sub_le hv0.le hvRy.le hLy_pos.le hLyR.le
        (hF.comp (Continuous.prodMk_right x).continuousOn fun y hy ↦ ⟨hxR, hy⟩)
        (fun y hy ↦ hC (x, y) ⟨hxR, hy⟩)
    rw [abs_of_pos (by linarith : 0 < u - -u)] at hbd
    exact (hbd.trans (mul_le_mul_of_nonneg_left (by linarith : u - -u ≤ 2 * R_x)
      (by positivity))).trans_eq (by ring)
  have hGL : ∀ x ∈ Icc (-R_x) R_x, |∫ y in (-L_y)..L_y, F (x, y)| ≤ 2 * R_y * C := fun x hx ↦
    (abs_integral_le_const_mul_abs (R := R_y) ⟨neg_le_neg hLyR.le, by linarith⟩
      ⟨by linarith, hLyR.le⟩ fun y hy ↦ hC (x, y) ⟨hx, hy⟩).trans
      (by rw [abs_of_pos (by linarith : 0 < L_y - -L_y)]; nlinarith)
  have hint_dom := (abs_integral_symm_sub_le hu0.le huRx.le hLx_pos.le hLxR.le h_oL hGL).trans_eq
    (by ring : 2 * (2 * R_y * C) * |u - L_x| = 4 * R_y * C * |u - L_x|)
  have ht1 : 4 * R_x * C * |v - L_y| < ε / 6 :=
    (mul_lt_mul_of_pos_left hLyv (by positivity)).trans_eq (by field_simp; ring)
  have ht2 : 4 * R_y * C * |u - L_x| < ε / 6 :=
    (mul_lt_mul_of_pos_left hLxu (by positivity)).trans_eq (by field_simp; ring)
  exact (abs_sub_le _ (∫ x in (-u)..u, ∫ y in (-L_y)..L_y, F (x, y)) _).trans_lt (by linarith)

private lemma tendsto_upaIntegral_of_continuousOn {α : Type*} {l : Filter α}
    {K M : α → ℕ} {Δ : α → ℝ} {L_x L_y R_x R_y : ℝ} {F : ℝ × ℝ → ℝ}
    (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y) (hLxR : L_x < R_x) (hLyR : L_y < R_y)
    (hK : Tendsto K l atTop) (_hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y))
    (hF : ContinuousOn F (Icc (-R_x) R_x ×ˢ Icc (-R_y) R_y)) :
    Tendsto (fun a ↦ (Δ a) ^ 2 *
        ∑ k : UlaIdx (K a), ∑ m : UlaIdx (M a), F ((k.1 : ℝ) * Δ a, (m.1 : ℝ) * Δ a)) l
      (𝓝 (∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, F (x, y))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hRx_pos : 0 < R_x := hLx_pos.trans hLxR
  have hRy_pos : 0 < R_y := hLy_pos.trans hLyR
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_on_prod_Icc hRx_pos.le hRy_pos.le hF
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF)
    (ε / (12 * R_x * R_y)) (by positivity)
  filter_upwards [hK.eventually_ge_atTop 1,
    hLx.eventually (Ioo_mem_nhds hLx_pos hLxR), hLy.eventually (Ioo_mem_nhds hLy_pos hLyR),
    hLx.eventually (Metric.ball_mem_nhds L_x (by positivity : 0 < ε / (24 * R_y * C))),
    hLy.eventually (Metric.ball_mem_nhds L_y (by positivity : 0 < ε / (24 * R_x * C))),
    hΔ.eventually (Iio_mem_nhds (lt_min hδ_pos
      (lt_min one_pos (by positivity : 0 < ε / (3 * ((2 * R_x + 2 * R_y + 1) * C))))))]
    with a hK1 hKx hMy hLxu hLyv hΔbd
  let u := (K a : ℝ) * Δ a; let v := (M a : ℝ) * Δ a
  let gx := gridPt (K a) (Δ a); let gy := gridPt (M a) (Δ a)
  let S₀ := ∑ i ∈ Finset.range (2 * K a), ∑ j ∈ Finset.range (2 * M a), F (gx i, gy j)
  let S₁ := ∑ i ∈ Finset.range (2 * K a), F (gx i, v)
  let S₂ := ∑ j ∈ Finset.range (2 * M a), F (u, gy j); let S₃ := F (u, v)
  let Iuv := ∫ x in (-u)..u, ∫ y in (-v)..v, F (x, y)
  let Ixy := ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, F (x, y)
  have hΔ_pos : 0 < Δ a := (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hK1)).mp hKx.1
  have hΔδ : Δ a < δ := lt_of_lt_of_le hΔbd (min_le_left _ _)
  have hΔ_lt_one : Δ a < 1 := lt_of_lt_of_le hΔbd ((min_le_right _ _).trans (min_le_left _ _))
  have hΔ_lt_eps : Δ a < ε / (3 * ((2 * R_x + 2 * R_y + 1) * C)) :=
    lt_of_lt_of_le hΔbd ((min_le_right _ _).trans (min_le_right _ _))
  have hsq : ∀ i ∈ Finset.range (2 * K a), ∀ j ∈ Finset.range (2 * M a),
      |(Δ a) ^ 2 * F (gx i, gy j) -
        ∫ x in gx i..gx (i + 1), ∫ y in gy j..gy (j + 1), F (x, y)| ≤
        (ε / (12 * R_x * R_y)) * (Δ a) ^ 2 := fun i hi j hj ↦ by
    have hsubX := gridPt_Icc_subset hΔ_pos.le hKx.2.le (Finset.mem_range.mp hi)
    have hsubY := gridPt_Icc_subset hΔ_pos.le hMy.2.le (Finset.mem_range.mp hj)
    have hint1 : IntervalIntegrable (fun x ↦ ∫ y in gy j..gy (j + 1), F (x, y))
        volume (gx i) (gx (i + 1)) := ((continuousOn_intervalIntegral_prod
      (gridPt_mem_Icc hΔ_pos.le hMy.2.le (Finset.mem_range.mp hj).le)
      (gridPt_mem_Icc hΔ_pos.le hMy.2.le (Finset.mem_range.mp hj)) hF).mono
      ((uIcc_of_le (gridPt_le_succ hΔ_pos.le i)).symm ▸ hsubX)).intervalIntegrable
    have houter := abs_sub_integral_le (gridPt_le_succ hΔ_pos.le i) hint1
      (c := Δ a * F (gx i, gy j)) (ε := (ε / (12 * R_x * R_y)) * Δ a) fun x hx ↦ by
        have hint_y : IntervalIntegrable (fun y ↦ F (x, y)) volume (gy j) (gy (j + 1)) :=
          (hF.comp (Continuous.prodMk_right x).continuousOn fun y hy ↦ ⟨hsubX hx,
            (uIcc_of_le (gridPt_le_succ hΔ_pos.le j) ▸ hsubY) hy⟩).intervalIntegrable
        simpa only [gridPt_sub] using abs_sub_integral_le (gridPt_le_succ hΔ_pos.le j) hint_y
          (c := F (gx i, gy j)) (ε := ε / (12 * R_x * R_y)) fun y hy ↦ (hδ _
            ⟨hsubX (left_mem_Icc.mpr (gridPt_le_succ hΔ_pos.le i)),
              hsubY (left_mem_Icc.mpr (gridPt_le_succ hΔ_pos.le j))⟩ _ ⟨hsubX hx, hsubY hy⟩
            (by rw [Prod.dist_eq, max_lt_iff]
                exact ⟨dist_gridPt_lt hΔδ hx, dist_gridPt_lt hΔδ hy⟩)).le
    rwa [gridPt_sub, ← mul_assoc, ← sq, mul_assoc (ε / (12 * R_x * R_y)), ← sq] at houter
  have h_main : |(Δ a) ^ 2 * S₀ - Iuv| ≤ ε / 3 := by
    dsimp only [Iuv]; rw [← double_integral_symm_eq_sum_range hΔ_pos.le hKx.2.le hMy.2.le hF]
    dsimp only [S₀]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hrow : ∀ i ∈ Finset.range (2 * K a),
        |(Δ a) ^ 2 * (∑ j ∈ Finset.range (2 * M a), F (gx i, gy j)) -
          ∑ j ∈ Finset.range (2 * M a), ∫ x in gx i..gx (i + 1), ∫ y in gy j..gy (j + 1),
            F (x, y)| ≤ 2 * (M a : ℝ) * ((ε / (12 * R_x * R_y)) * (Δ a) ^ 2) := fun i hi ↦ by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j hj ↦ hsq i hi j hj).trans_eq (by simp [Nat.cast_mul]))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hrow).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [show 2 * (K a : ℝ) * (2 * (M a : ℝ) * ((ε / (12 * R_x * R_y)) * (Δ a) ^ 2)) =
        4 * u * v * (ε / (12 * R_x * R_y)) by dsimp only [u, v]; ring]
    exact (mul_le_mul_of_nonneg_right (by nlinarith [hKx.1, hMy.1, hKx.2, hMy.2] :
      4 * u * v ≤ 4 * R_x * R_y) (by positivity)).trans_eq (by field_simp; ring)
  have h_bdry : |(Δ a) ^ 2 * (S₁ + S₂ + S₃)| < ε / 3 := by
    have hb1 : |S₁| ≤ 2 * (K a : ℝ) * C := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i hi ↦ hC _ ⟨gridPt_mem_Icc hΔ_pos.le hKx.2.le
        (Finset.mem_range.mp hi).le, ⟨by linarith [hMy.1], hMy.2.le⟩⟩).trans_eq
        (by simp [Nat.cast_mul]))
    have hb2 : |S₂| ≤ 2 * (M a : ℝ) * C := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j hj ↦ hC _ ⟨⟨by linarith [hKx.1], hKx.2.le⟩,
        gridPt_mem_Icc hΔ_pos.le hMy.2.le (Finset.mem_range.mp hj).le⟩).trans_eq
        (by simp [Nat.cast_mul]))
    have hbd := (abs_add3_le S₁ S₂ S₃).trans (add_le_add (add_le_add hb1 hb2)
      (hC _ ⟨⟨by linarith [hKx.1], hKx.2.le⟩, ⟨by linarith [hMy.1], hMy.2.le⟩⟩))
    have h1' := mul_le_mul_of_nonneg_left hbd (sq_nonneg (Δ a))
    rw [show (Δ a) ^ 2 * (2 * (K a : ℝ) * C + 2 * (M a : ℝ) * C + C) =
        Δ a * ((2 * u + 2 * v + Δ a) * C) by dsimp only [u, v]; ring] at h1'
    have h2' := h1'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith [hKx.2, hMy.2] : 2 * u + 2 * v + Δ a ≤ 2 * R_x + 2 * R_y + 1) hC_pos.le)
      hΔ_pos.le)
    rw [abs_mul, abs_pow, abs_of_pos hΔ_pos]
    exact h2'.trans_lt
      ((mul_lt_mul_of_pos_right hΔ_lt_eps (by positivity)).trans_eq (by field_simp))
  have h_tail : |Iuv - Ixy| < ε / 3 := upa_tail_bound hLx_pos hLy_pos hLxR hLyR hKx.1 hMy.1
    hKx.2 hMy.2 hC_pos hC hF hLxu hLyv
  rw [Real.dist_eq, sum_txIdx_split]
  change |(Δ a) ^ 2 * (S₀ + S₁ + S₂ + S₃) - Ixy| < ε
  rw [show (Δ a) ^ 2 * (S₀ + S₁ + S₂ + S₃) - Ixy =
      ((Δ a) ^ 2 * S₀ - Iuv) + (Iuv - Ixy) + (Δ a) ^ 2 * (S₁ + S₂ + S₃) by ring]
  exact (abs_add3_le _ _ _).trans_lt (by linarith)

/-- 2D symmetric-grid Riemann sum convergence for functions continuous on
`[-R_x, R_x] × [-R_y, R_y]` (`R_x > L_x`, `R_y > L_y`). -/
theorem tendsto_upaAverage_of_continuousOn {α : Type*} {l : Filter α} {K M : α → ℕ} {Δ : α → ℝ}
    {L_x L_y R_x R_y : ℝ} {F : ℝ × ℝ → ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hLxR : L_x < R_x) (hLyR : L_y < R_y) (hK : Tendsto K l atTop) (hM : Tendsto M l atTop)
    (hΔ : Tendsto Δ l (𝓝 0)) (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y))
    (hF : ContinuousOn F (Icc (-R_x) R_x ×ˢ Icc (-R_y) R_y)) :
    Tendsto (fun a ↦ (((2 * K a + 1 : ℕ) * (2 * M a + 1 : ℕ) : ℕ) : ℝ)⁻¹ *
        ∑ k : UlaIdx (K a), ∑ m : UlaIdx (M a), F ((k.1 : ℝ) * Δ a, (m.1 : ℝ) * Δ a)) l
      (𝓝 ((4 * L_x * L_y)⁻¹ * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, F (x, y))) := by
  have hden := ((tendsto_denom_1d hΔ hLx).mul (tendsto_denom_1d hΔ hLy)).inv₀ (by positivity)
  rw [show (2 * L_x * (2 * L_y))⁻¹ = (4 * L_x * L_y)⁻¹ by ring] at hden
  refine (hden.mul (tendsto_upaIntegral_of_continuousOn hLx_pos hLy_pos hLxR hLyR hK hM hΔ hLx
    hLy hF)).congr' ?_
  filter_upwards [hK.eventually_ge_atTop 1, hLx.eventually (Ioi_mem_nhds hLx_pos)]
    with a hK1 hKx_pos
  have hΔ_ne : Δ a ≠ 0 := ((mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hK1)).mp hKx_pos).ne'
  rw [show ((2 * K a + 1 : ℕ) : ℝ) * Δ a * (((2 * M a + 1 : ℕ) : ℝ) * Δ a) =
      (((2 * K a + 1 : ℕ) * (2 * M a + 1 : ℕ) : ℕ) : ℝ) * (Δ a) ^ 2 by push_cast; ring]
  field_simp

/-- Cast-product denominator variant of `tendsto_upaAverage_of_continuousOn`. -/
theorem tendsto_upaAverage_mul_of_continuousOn {α : Type*} {l : Filter α} {K M : α → ℕ}
    {Δ : α → ℝ} {L_x L_y R_x R_y : ℝ} {F : ℝ × ℝ → ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hLxR : L_x < R_x) (hLyR : L_y < R_y) (hK : Tendsto K l atTop) (hM : Tendsto M l atTop)
    (hΔ : Tendsto Δ l (𝓝 0)) (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y))
    (hF : ContinuousOn F (Icc (-R_x) R_x ×ˢ Icc (-R_y) R_y)) :
    Tendsto (fun a ↦ (((2 * K a + 1 : ℕ) : ℝ) * ((2 * M a + 1 : ℕ) : ℝ))⁻¹ *
        ∑ k : UlaIdx (K a), ∑ m : UlaIdx (M a), F ((k.1 : ℝ) * Δ a, (m.1 : ℝ) * Δ a)) l
      (𝓝 ((4 * L_x * L_y)⁻¹ * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, F (x, y))) := by
  simpa only [Nat.cast_mul] using
    tendsto_upaAverage_of_continuousOn hLx_pos hLy_pos hLxR hLyR hK hM hΔ hLx hLy hF

/-- 2D symmetric-grid Riemann sum convergence for globally continuous functions. -/
theorem tendsto_upaAverage_of_continuous {α : Type*} {l : Filter α} {K M : α → ℕ} {Δ : α → ℝ}
    {L_x L_y : ℝ} {F : ℝ × ℝ → ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) (hF : Continuous F) :
    Tendsto (fun a ↦ (((2 * K a + 1 : ℕ) * (2 * M a + 1 : ℕ) : ℕ) : ℝ)⁻¹ *
        ∑ k : UlaIdx (K a), ∑ m : UlaIdx (M a), F ((k.1 : ℝ) * Δ a, (m.1 : ℝ) * Δ a)) l
      (𝓝 ((4 * L_x * L_y)⁻¹ * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, F (x, y))) :=
  tendsto_upaAverage_of_continuousOn hLx_pos hLy_pos (lt_add_one L_x) (lt_add_one L_y)
    hK hM hΔ hLx hLy hF.continuousOn

/-- Cast-product denominator variant of `tendsto_upaAverage_of_continuous`. -/
theorem tendsto_upaAverage_mul_of_continuous {α : Type*} {l : Filter α} {K M : α → ℕ} {Δ : α → ℝ}
    {L_x L_y : ℝ} {F : ℝ × ℝ → ℝ} (hLx_pos : 0 < L_x) (hLy_pos : 0 < L_y)
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hLx : Tendsto (fun a ↦ (K a : ℝ) * Δ a) l (𝓝 L_x))
    (hLy : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L_y)) (hF : Continuous F) :
    Tendsto (fun a ↦ (((2 * K a + 1 : ℕ) : ℝ) * ((2 * M a + 1 : ℕ) : ℝ))⁻¹ *
        ∑ k : UlaIdx (K a), ∑ m : UlaIdx (M a), F ((k.1 : ℝ) * Δ a, (m.1 : ℝ) * Δ a)) l
      (𝓝 ((4 * L_x * L_y)⁻¹ * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, F (x, y))) :=
  tendsto_upaAverage_mul_of_continuousOn hLx_pos hLy_pos (lt_add_one L_x) (lt_add_one L_y)
    hK hM hΔ hLx hLy hF.continuousOn

/-! ### 4. 1D Symmetric-Grid Riemann Sum Convergence (Derived from 2D) -/

/-- 1D symmetric-grid Riemann sum convergence for functions continuous on `[-R, R]` (`R > L`). -/
theorem tendsto_ulaAverage_of_continuousOn {α : Type*} {l : Filter α} {M : α → ℕ} {Δ : α → ℝ}
    {L R : ℝ} {f : ℝ → ℝ} (hL_pos : 0 < L) (hLR : L < R) (hM : Tendsto M l atTop)
    (hΔ : Tendsto Δ l (𝓝 0)) (hL : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L))
    (hf : ContinuousOn f (Icc (-R) R)) :
    Tendsto (fun a ↦ (((2 * M a + 1 : ℕ) : ℝ)⁻¹) * ∑ m : UlaIdx (M a), f ((m.1 : ℝ) * Δ a)) l
      (𝓝 ((2 * L)⁻¹ * ∫ y in (-L)..L, f y)) := by
  have h2d := tendsto_upaAverage_of_continuousOn hL_pos hL_pos hLR hLR hM hM hΔ hL hL
    (hf.comp continuous_snd.continuousOn fun p hp ↦ hp.2)
  dsimp only [Function.comp_def] at h2d
  have hrhs : (4 * L * L)⁻¹ * ∫ _x in (-L)..L, ∫ y in (-L)..L, f y =
      (2 * L)⁻¹ * ∫ y in (-L)..L, f y := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; have hL0 := hL_pos.ne'; field_simp; ring
  rw [hrhs] at h2d; refine h2d.congr fun a ↦ ?_
  have hpos : ((2 * M a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, card_ulaIdx, nsmul_eq_mul, Nat.cast_mul, mul_inv,
    mul_assoc, inv_mul_cancel_left₀ hpos]

/-- 1D symmetric-grid Riemann sum convergence for globally continuous functions. -/
theorem tendsto_ulaAverage_of_continuous {α : Type*} {l : Filter α} {M : α → ℕ} {Δ : α → ℝ}
    {L : ℝ} {f : ℝ → ℝ} (hL_pos : 0 < L) (hM : Tendsto M l atTop) (hΔ : Tendsto Δ l (𝓝 0))
    (hL : Tendsto (fun a ↦ (M a : ℝ) * Δ a) l (𝓝 L)) (hf : Continuous f) :
    Tendsto (fun a ↦ (((2 * M a + 1 : ℕ) : ℝ)⁻¹) * ∑ m : UlaIdx (M a), f ((m.1 : ℝ) * Δ a)) l
      (𝓝 ((2 * L)⁻¹ * ∫ y in (-L)..L, f y)) :=
  tendsto_ulaAverage_of_continuousOn hL_pos (lt_add_one L) hM hΔ hL hf.continuousOn

end Papers.arxiv_2410_08839
end
