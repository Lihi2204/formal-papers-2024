module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2406_19510.IntervalConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2406_19510.MetricSpaces

/-!
# Uniform-Grid Graph Laplacian Convergence on the Interval

Uniform-grid graph Laplacian approximation estimates, combined convergence rates, `C³`
specialization, and boundary-layer obstruction on `[-1, 1]` from Sections 4.3–4.4 of Akwei et al.,
*Convergence, optimization and stability of singular eigenmaps* (`arXiv:2406.19510v2`),
isolated in `namespace Papers.arxiv_2406_19510`, proved under standard Lean axioms.

## Main results

- **Section 4.3**:
  `graphNeighborFinset_uniformIntervalGrid_nonempty`,
  `abs_intervalAveragingLaplacian_sub_graphLaplacianEps_le`,
  `abs_intervalAveragingLaplacian_sub_graphLaplacianEps_le_of_holder`,
  `exists_counterexample_oscillation_two_div_n`, and
  `erratum_uniformIntervalGrid_empty_of_inv_n_lt_eps`.
- **Section 4.4** (`\label{thm:rateLntoLoninterval}` and `C³` specialization):
  `exists_eps_and_bound_graphLaplacianEps_of_holder`,
  `exists_eps_and_bound_graphLaplacianEps_of_continuousOn_thirdDeriv`, and
  `boundaryLayerObstruction_graphLaplacianEps`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

/-! ### 1. Uniform-Grid Graph Laplacian Approximation on `[-1, 1]` -/

section UniformGridGraphLaplacian

open MeasureTheory Set

/-- **Nonemptiness of the uniform-grid `ε`-neighborhood**: for `n ≥ 2`, `1 / (n - 1) ≤ ε`, and
every `x ∈ [-1, 1]`, at least one grid point of `uniformIntervalGrid n` lies within distance `ε`
of `x`. -/
theorem graphNeighborFinset_uniformIntervalGrid_nonempty {n : ℕ} (hn : 2 ≤ n)
    {ε x : ℝ} (hε : 1 / ((n : ℝ) - 1) ≤ ε) (hx : x ∈ Icc (-1 : ℝ) 1) :
    (graphNeighborFinset (uniformIntervalGrid n) ε x).Nonempty := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let h : ℝ := 2 / ((n : ℝ) - 1); have hh_pos : 0 < h := by positivity
  let u : ℝ := (x + 1) / h; have hu_nn : 0 ≤ u := div_nonneg (by linarith [hx.1]) hh_pos.le
  have hu_le : u ≤ (n : ℝ) - 1 := by
    rw [div_le_iff₀ hh_pos]; simp only [h]; field_simp [hden_pos.ne']; linarith [hx.2]
  let m : ℕ := ⌊u⌋₊
  have hm_le_u : (m : ℝ) ≤ u := Nat.floor_le hu_nn
  have hu_lt_m1 : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  have hh2 : (1 / 2 : ℝ) * h = 1 / ((n : ℝ) - 1) := by simp only [h]; ring
  by_cases hhalf : u - (m : ℝ) ≤ 1 / 2
  · refine ⟨⟨m, by exact_mod_cast (show (m : ℝ) < n by linarith)⟩, ?_⟩
    rw [mem_graphNeighborFinset_iff, Real.dist_eq, uniformIntervalGrid_apply, Fin.val_mk,
      show x - (-1 + 2 * (m : ℝ) / ((n : ℝ) - 1)) = (u - m) * h by
        simp only [u, h]; field_simp [hden_pos.ne']; ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hm_le_u), abs_of_pos hh_pos]
    linarith [mul_le_mul_of_nonneg_right hhalf hh_pos.le]
  · push Not at hhalf
    have hm_nat : m < n - 1 := by
      exact_mod_cast (show (m : ℝ) < ((n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith)
    refine ⟨⟨m + 1, by omega⟩, ?_⟩
    rw [mem_graphNeighborFinset_iff, Real.dist_eq, uniformIntervalGrid_apply, Fin.val_mk,
      Nat.cast_add, Nat.cast_one,
      show x - (-1 + 2 * ((m : ℝ) + 1) / ((n : ℝ) - 1)) = -(((m : ℝ) + 1 - u) * h) by
        simp only [u, h]; field_simp [hden_pos.ne']; ring,
      abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hu_lt_m1), abs_of_pos hh_pos]
    linarith [mul_le_mul_of_nonneg_right (show (m : ℝ) + 1 - u ≤ 1 / 2 by linarith) hh_pos.le]

/-- **Repaired oscillation bound between averaging and uniform-grid graph Laplacians**:
for `n ≥ 2`, `1 / (n - 1) ≤ ε`, `x ∈ [-1, 1]`, and `f ∈ L¹([-1, 1])`,
`|L_ε f(x) - L_{n,ε} f(x)| ≤ sSup {|f(y) - f(z)| : y, z ∈ [-1, 1], |y - z| < 4 / (n - 1)}`. -/
theorem abs_intervalAveragingLaplacian_sub_graphLaplacianEps_le {n : ℕ} (hn : 2 ≤ n)
    {ε x : ℝ} (hε : 1 / ((n : ℝ) - 1) ≤ ε) (hx : x ∈ Icc (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Icc (-1 : ℝ) 1) volume)
    (hf_bdd : BddAbove {r : ℝ | ∃ y ∈ Icc (-1 : ℝ) 1, ∃ z ∈ Icc (-1 : ℝ) 1,
      |y - z| < 4 / ((n : ℝ) - 1) ∧ r = |f y - f z|}) :
    |intervalAveragingLaplacian ε f x - graphLaplacianEps (uniformIntervalGrid n) ε f x| ≤
      sSup {r : ℝ | ∃ y ∈ Icc (-1 : ℝ) 1, ∃ z ∈ Icc (-1 : ℝ) 1,
        |y - z| < 4 / ((n : ℝ) - 1) ∧ r = |f y - f z|} := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  let h : ℝ := 2 / ((n : ℝ) - 1); have hh_pos : 0 < h := by positivity
  let L : ℝ := max (-1 : ℝ) (x - ε); let R : ℝ := min (1 : ℝ) (x + ε)
  have hLR : L < R := by
    simp only [L, R, lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hLR_sub : Icc L R ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  let E : Finset (Fin n) := graphNeighborFinset (uniformIntervalGrid n) ε x
  have hE_ne : E.Nonempty := graphNeighborFinset_uniformIntervalGrid_nonempty hn hε hx
  let j₀ : Fin n := E.min' hE_ne; let j₁ : Fin n := E.max' hE_ne
  have hj₀_mem := Finset.min'_mem E hE_ne; have hj₁_mem := Finset.max'_mem E hE_ne
  have hj_mono : Monotone (uniformIntervalGrid n) := fun a b hab ↦ by
    simp only [uniformIntervalGrid_apply]
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith [div_le_div_of_nonneg_right (show 2 * (a : ℝ) ≤ 2 * (b : ℝ) by linarith) hden_pos.le]
  have hmem_E_iff : ∀ j : Fin n,
      j ∈ E ↔ L ≤ uniformIntervalGrid n j ∧ uniformIntervalGrid n j ≤ R := fun j ↦ by
    have hcc := uniformIntervalGrid_mem_Icc hn j
    rw [mem_graphNeighborFinset_iff, Real.dist_eq, abs_sub_le_iff]
    simp only [L, R, max_le_iff, le_min_iff, hcc.1, hcc.2, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hE_eq_Icc : E = Finset.Icc j₀ j₁ := by
    ext j; simp only [Finset.mem_Icc]
    refine ⟨fun hj ↦ ⟨Finset.min'_le E j hj, Finset.le_max' E j hj⟩, fun ⟨h1, h2⟩ ↦
      (hmem_E_iff j).mpr ⟨((hmem_E_iff j₀).mp hj₀_mem).1.trans (hj_mono h1),
        (hj_mono h2).trans ((hmem_E_iff j₁).mp hj₁_mem).2⟩⟩
  have hj₀_le_j₁ : j₀.val ≤ j₁.val := Finset.min'_le E j₁ hj₁_mem
  let k : ℕ := E.card
  have hk_eq : k = j₁.val - j₀.val + 1 := by
    rw [show k = E.card from rfl, hE_eq_Icc, ← Finset.card_map ⟨Fin.val, Fin.val_injective⟩,
      show (Finset.Icc j₀ j₁).map ⟨Fin.val, Fin.val_injective⟩ = Finset.Icc j₀.val j₁.val by
        ext m; simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, h12, hm⟩ ↦ hm ▸ h12,
          fun ⟨h1, h2⟩ ↦ ⟨⟨m, lt_of_le_of_lt h2 j₁.isLt⟩, ⟨h1, h2⟩, rfl⟩⟩,
      Nat.card_Icc]; omega
  have hk_pos : 1 ≤ k := by omega
  have hk_r_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let idx : Fin k → Fin n := fun r ↦ ⟨j₀.val + r.val, by omega⟩
  let pts : Fin k → ℝ := fun r ↦ uniformIntervalGrid n (idx r)
  let a : ℝ := uniformIntervalGrid n j₀
  have hpts_eq : ∀ r : Fin k, pts r = a + (r : ℝ) * h := fun r ↦ by
    simp only [pts, idx, a, uniformIntervalGrid_apply, h, Nat.cast_add]; ring
  have ⟨hL_le_a, ha_le_R⟩ := (hmem_E_iff j₀).mp hj₀_mem
  have ha_end_eq : a + ((k : ℝ) - 1) * h = uniformIntervalGrid n j₁ := by
    have h1 : (j₁ : ℝ) = ((j₀.val + (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j₁.val = j₀.val + (k - 1))
    rw [Nat.cast_add, Nat.cast_sub hk_pos, Nat.cast_one] at h1
    simp only [a, uniformIntervalGrid_apply, h, h1]; ring
  have ha_end_le_R : a + ((k : ℝ) - 1) * h ≤ R := ha_end_eq ▸ ((hmem_E_iff j₁).mp hj₁_mem).2
  have ha_sub_lt_L : a - h < L := by
    by_cases hj0 : j₀.val = 0
    · linarith [show a = -1 by simp [a, uniformIntervalGrid_apply, hj0],
        le_max_left (-1 : ℝ) (x - ε)]
    · let j₀' : Fin n := ⟨j₀.val - 1, by omega⟩
      have hnot : j₀' ∉ E := fun hm ↦ by
        have := Finset.min'_le E j₀' hm; change j₀.val ≤ j₀.val - 1 at this; omega
      rw [hmem_E_iff, show uniformIntervalGrid n j₀' = a - h by
        simp only [j₀', a, uniformIntervalGrid_apply, h, Nat.cast_sub (by omega : 1 ≤ j₀.val),
          Nat.cast_one]; ring, not_and_or, not_le, not_le] at hnot
      exact hnot.resolve_right fun _ ↦ by linarith [ha_le_R, hh_pos]
  have hR_lt_a_add : R < a + (k : ℝ) * h := by
    by_cases hj1 : j₁.val = n - 1
    · have hj1_eq : j₁ = ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := Fin.ext hj1
      have hlast := uniformIntervalGrid_last hn
      rw [← hj1_eq] at hlast
      linarith [ha_end_eq, hlast, min_le_left (1 : ℝ) (x + ε), hh_pos]
    · let j₁' : Fin n := ⟨j₁.val + 1, by omega⟩
      have hnot : j₁' ∉ E := fun hm ↦ by
        have := Finset.le_max' E j₁' hm; change j₁.val + 1 ≤ j₁.val at this; omega
      have hj1v : (j₁ : ℝ) + 1 = (j₀ : ℝ) + (k : ℝ) := by
        exact_mod_cast (by omega : j₁.val + 1 = j₀.val + k)
      rw [hmem_E_iff, show uniformIntervalGrid n j₁' = a + (k : ℝ) * h by
        simp only [j₁', a, uniformIntervalGrid_apply, h, Nat.cast_add, Nat.cast_one, hj1v]; ring,
        not_and_or, not_le, not_le] at hnot
      exact hnot.resolve_left fun _ ↦ by linarith [hL_le_a, mul_pos hk_r_pos hh_pos]
  let step : ℝ := (R - L) / (k : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hLR) hk_r_pos
  have hstep_lt : step < 4 / ((n : ℝ) - 1) := by
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    calc step = (R - L) / (k : ℝ) := rfl
      _ < (((k : ℝ) + 1) * h) / (k : ℝ) :=
        div_lt_div_of_pos_right (by linarith [ha_sub_lt_L, hR_lt_a_add]) hk_r_pos
      _ = ((k : ℝ) + 1) / (k : ℝ) * h := by ring
      _ ≤ 2 * h := mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hk_r_pos]; linarith) hh_pos.le
      _ = 4 / ((n : ℝ) - 1) := by simp only [h]; ring
  let N_cell : ℝ → Fin k → Set ℝ :=
    fun _ r ↦ Icc (L + (r : ℝ) * step) (L + ((r : ℝ) + 1) * step)
  have hpts_mem : ∀ r : Fin k, pts r ∈ N_cell x r := fun r ↦ by
    rw [hpts_eq r]
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hr_le : (r : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt r.isLt
    constructor
    · rw [show L + (r : ℝ) * step = (((k : ℝ) - r) * L + r * R) / k by
          simp only [step]; field_simp [hk_r_pos.ne']; ring, div_le_iff₀ hk_r_pos]
      nlinarith [hL_le_a, hR_lt_a_add, hr_nn, hr_le]
    · rw [show L + ((r : ℝ) + 1) * step = (((k : ℝ) - 1 - r) * L + ((r : ℝ) + 1) * R) / k by
          simp only [step]; field_simp [hk_r_pos.ne']; ring, le_div_iff₀ hk_r_pos]
      nlinarith [ha_sub_lt_L, ha_end_le_R, hr_nn, hr_le]
  have hN_union : Icc L R = ⋃ r : Fin k, N_cell x r := by
    ext y; simp only [mem_Icc, mem_iUnion, N_cell]
    refine ⟨fun ⟨hyL, hyR⟩ ↦ ?_, fun ⟨r, hr1, hr2⟩ ↦ ?_⟩
    · by_cases hy_eq : y = R
      · refine ⟨⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩, ?_, ?_⟩
        · rw [Nat.cast_sub hk_pos, Nat.cast_one, show L + ((k : ℝ) - 1) * step = R - step by
            simp only [step]; field_simp [hk_r_pos.ne']; ring, hy_eq]; linarith [hstep_pos]
        · rw [Nat.cast_sub hk_pos, Nat.cast_one, show L + ((k : ℝ) - 1 + 1) * step = R by
            simp only [step]; field_simp [hk_r_pos.ne']; ring, hy_eq]
      · let t : ℝ := (y - L) / step
        have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyL) hstep_pos.le
        exact ⟨⟨⌊t⌋₊, (Nat.floor_lt ht_nn).mpr (by
            simp only [t, step, div_lt_iff₀ hstep_pos]; rw [mul_div_cancel₀ _ hk_r_pos.ne']
            linarith [lt_of_le_of_ne hyR hy_eq])⟩,
          by linarith [(le_div_iff₀ hstep_pos).mp (Nat.floor_le ht_nn)],
          by linarith [(div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one t)]⟩
    · have hr_le : (r : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt r.isLt
      have hR_eq : L + (k : ℝ) * step = R := by
        simp only [step]; rw [mul_div_cancel₀ _ hk_r_pos.ne']; ring
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) r.val, hstep_pos],
        by linarith [add_le_add_right (mul_le_mul_of_nonneg_right hr_le hstep_pos.le) L]⟩
  have hN_disj : Pairwise fun r₁ r₂ : Fin k ↦ volume (N_cell x r₁ ∩ N_cell x r₂) = 0 := by
    have hlt : ∀ r₁ r₂ : Fin k, r₁.val < r₂.val → volume (N_cell x r₁ ∩ N_cell x r₂) = 0 :=
      fun r₁ r₂ h12 ↦ measure_mono_null (t := {L + ((r₁ : ℝ) + 1) * step}) (fun y ⟨hy1, hy2⟩ ↦ by
        have hle : (r₁ : ℝ) + 1 ≤ r₂ := by exact_mod_cast Nat.succ_le_of_lt h12
        exact mem_singleton_iff.mpr (le_antisymm hy1.2
          ((add_le_add_right (mul_le_mul_of_nonneg_right hle hstep_pos.le) L).trans hy2.1)))
        (measure_singleton _)
    exact fun r₁ r₂ hne ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (hlt r₁ r₂)
      fun h21 ↦ by dsimp only; rw [inter_comm]; exact hlt r₂ r₁ h21
  have hcell_sub : ∀ (r : Fin k) {y : ℝ}, y ∈ N_cell x r →
      |f (pts r) - f y| ∈ {s : ℝ | ∃ a ∈ Icc (-1 : ℝ) 1, ∃ b ∈ Icc (-1 : ℝ) 1,
        |a - b| < 4 / ((n : ℝ) - 1) ∧ s = |f a - f b|} := fun r y hy ↦
    ⟨pts r, uniformIntervalGrid_mem_Icc hn (idx r),
      y, hLR_sub (hN_union.symm ▸ mem_iUnion.mpr ⟨r, hy⟩),
      (abs_le.mpr ⟨by linarith [(hpts_mem r).1, hy.2],
        by linarith [(hpts_mem r).2, hy.1]⟩).trans_lt hstep_lt, rfl⟩
  have hdisc := abs_discreteGraphLaplacian_sub_averagingLaplacian_le
    (μ := volume) (N_union := fun _ ↦ Icc L R) hk_pos N_cell pts f x hN_union
    (fun _ ↦ measurableSet_Icc) hN_disj
    (fun _ _ ↦ by simp only [N_cell, Real.volume_Icc]; congr 1; ring)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hLR))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (hf_int.mono_set hLR_sub) (fun r ↦ hf_bdd.mono fun _ ⟨y, hy, hr⟩ ↦ hr ▸ hcell_sub r hy)
  rw [← show intervalAveragingLaplacian ε f x =
        averagingLaplacianSet volume (fun _ ↦ Icc L R) f x by
      have hae : (intervalTruncBall x ε : Set ℝ) =ᵐ[volume] Icc L R := MeasureTheory.ae_eq_set.mpr
        ⟨measure_mono_null (sdiff_eq_empty.mpr fun y hy ↦ by
            rw [intervalTruncBall_eq_Ioo_inter_Icc] at hy
            exact ⟨max_le hy.2.1 hy.1.1.le, le_min hy.2.2 hy.1.2.le⟩).subset measure_empty,
          measure_mono_null (sdiff_subset_sdiff_right fun y hy ↦ by
            rw [intervalTruncBall_eq_Ioo_inter_Icc]
            exact ⟨⟨(le_max_right _ _).trans_lt hy.1, hy.2.trans_le (min_le_right _ _)⟩,
              ⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩⟩)
            (MeasureTheory.ae_eq_set.mp (Ioo_ae_eq_Icc (a := L) (b := R))).2⟩
      rw [intervalAveragingLaplacian_apply, averagingLaplacianSet_apply, Measure.real,
        Measure.real, measure_congr hae, Measure.restrict_congr_set hae],
    ← show graphLaplacianEps (uniformIntervalGrid n) ε f x =
        (k : ℝ)⁻¹ * ∑ r : Fin k, (f (pts r) - f x) by
      rw [graphLaplacianEps_apply]; congr 1
      exact (Finset.sum_nbij idx (fun r _ ↦ by
          change idx r ∈ E; rw [hE_eq_Icc, Finset.mem_Icc]
          exact ⟨Nat.le_add_right _ _, by change j₀.val + r.val ≤ j₁.val; omega⟩)
        (fun _ _ _ _ heq ↦ Fin.ext (by
          have := congrArg Fin.val heq; simp only [idx] at this; omega))
        (fun j hj ↦ by
          change j ∈ (E : Set (Fin n)) at hj; rw [Finset.mem_coe, hE_eq_Icc, Finset.mem_Icc] at hj
          exact ⟨⟨j.val - j₀.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by simp only [idx]; omega)⟩) (fun _ _ ↦ rfl)).symm,
    abs_sub_comm] at hdisc
  exact hdisc.trans (Finset.sup'_le _ _ fun r _ ↦
    csSup_le ⟨|f (pts r) - f (pts r)|, pts r, hpts_mem r, rfl⟩ fun _ ⟨y, hy, hr⟩ ↦
      hr ▸ le_csSup hf_bdd (hcell_sub r hy))

/-- **Hölder convergence rate between averaging and uniform-grid graph Laplacians**:
if `f` is `α`-Hölder on `[-1, 1]` with constant `C`, then for `n ≥ 2`, `1 / (n - 1) ≤ ε`, and
every `x ∈ [-1, 1]`, `|L_ε f(x) - L_{n,ε} f(x)| ≤ (C · 8^α) n^{-α}`. -/
theorem abs_intervalAveragingLaplacian_sub_graphLaplacianEps_le_of_holder {n : ℕ} (hn : 2 ≤ n)
    {ε x C α : ℝ} (hε : 1 / ((n : ℝ) - 1) ≤ ε) (hx : x ∈ Icc (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Icc (-1 : ℝ) 1) volume) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f y - f z| ≤ C * |y - z| ^ α) :
    |intervalAveragingLaplacian ε f x - graphLaplacianEps (uniformIntervalGrid n) ε f x| ≤
      (C * 8 ^ α) * (n : ℝ) ^ (-α) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  let S : Set ℝ := {r : ℝ | ∃ y ∈ Icc (-1 : ℝ) 1, ∃ z ∈ Icc (-1 : ℝ) 1,
    |y - z| < 4 / ((n : ℝ) - 1) ∧ r = |f y - f z|}
  have hmem_le : ∀ r ∈ S, r ≤ C * (4 / ((n : ℝ) - 1)) ^ α := fun _ ⟨y, hy, z, hz, hyz, hr⟩ ↦
    hr ▸ (hhold y hy z hz).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hyz.le hα) hC)
  have hrpow : (4 / ((n : ℝ) - 1)) ^ α ≤ 8 ^ α * (n : ℝ) ^ (-α) := by
    calc (4 / ((n : ℝ) - 1)) ^ α
        ≤ (8 * (n : ℝ)⁻¹) ^ α :=
          Real.rpow_le_rpow (by positivity) (by
            rw [← div_eq_mul_inv, div_le_div_iff₀ hden_pos hn_pos]; linarith) hα
      _ = 8 ^ α * (n : ℝ) ^ (-α) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hn_pos.le,
            Real.rpow_neg hn_pos.le]
  refine ((abs_intervalAveragingLaplacian_sub_graphLaplacianEps_le hn hε hx hf_int
    ⟨_, hmem_le⟩).trans (csSup_le ⟨0, 0, by simp, 0, by simp,
      by simp only [sub_self, abs_zero]; positivity, by simp⟩ hmem_le)).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow hC

/-- **Verified counterexample to the literal `2 / n` oscillation bound**: at `n = 3`,
`ε = 99 / 100` (satisfying `n > 1 / ε`), and `x = 0 ∈ [-1, 1]`, there exists a continuous function
`g : ℝ → ℝ` whose oscillation at scale `2 / 3` is at most `1`, yet
`sSup_{|y - z| < 2 / 3} |g(y) - g(z)| < |L_{99/100} g(0) - L_{3, 99/100} g(0)|`. -/
theorem exists_counterexample_oscillation_two_div_n :
    let n : ℕ := 3
    let ε : ℝ := 99 / 100
    let x : ℝ := 0
    1 / ε < (n : ℝ) ∧ x ∈ Icc (-1 : ℝ) 1 ∧
      ∃ g : ℝ → ℝ, Continuous g ∧
        BddAbove {r : ℝ | ∃ y ∈ Icc (-1 : ℝ) 1, ∃ z ∈ Icc (-1 : ℝ) 1,
          |y - z| < 2 / (n : ℝ) ∧ r = |g y - g z|} ∧
        sSup {r : ℝ | ∃ y ∈ Icc (-1 : ℝ) 1, ∃ z ∈ Icc (-1 : ℝ) 1,
          |y - z| < 2 / (n : ℝ) ∧ r = |g y - g z|} <
          |intervalAveragingLaplacian ε g x -
            graphLaplacianEps (uniformIntervalGrid n) ε g x| := by
  intro n ε x; refine ⟨by norm_num [n, ε], by simp [x], ?_⟩
  let rmp : ℝ → ℝ → ℝ := fun c y ↦ min 1 (max 0 (200 * (|y| - c)))
  let g : ℝ → ℝ := fun y ↦ rmp (1 / 200) y + rmp (68 / 100) y
  have hg_cont : Continuous g := by fun_prop
  have hrmp_01 : ∀ c y, 0 ≤ rmp c y ∧ rmp c y ≤ 1 := fun c y ↦
    ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hg_osc : ∀ y z : ℝ, |y - z| < 2 / 3 → |g y - g z| ≤ 1 := by
    have haux : ∀ y z : ℝ, |y| ≤ |z| → |y - z| < 2 / 3 → g z - g y ≤ 1 := fun y z hyz hd ↦ by
      have h1 := hrmp_01 (1 / 200) y; have h2 := hrmp_01 (68 / 100) y
      have h3 := hrmp_01 (1 / 200) z; have h4 := hrmp_01 (68 / 100) z
      by_cases hz : |z| ≤ 68 / 100
      · have hz2 : rmp (68 / 100) z = 0 := by
          simp only [rmp, max_eq_left (by linarith : 200 * (|z| - 68 / 100) ≤ 0)]; norm_num
        simp only [g, hz2]; linarith
      · push Not at hz
        have habs : |z| - |y| ≤ |y - z| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub z y
        have hy1 : rmp (1 / 200) y = 1 := by
          simp only [rmp]; rw [max_eq_right (by linarith)]; exact min_eq_left (by linarith)
        simp only [g, hy1]; linarith
    have hg_mono : ∀ a b : ℝ, |a| ≤ |b| → g a ≤ g b := fun a b hab ↦
      add_le_add (min_le_min_left 1 (max_le_max_left 0 (by linarith)))
        (min_le_min_left 1 (max_le_max_left 0 (by linarith)))
    intro y z hd; rcases le_total |y| |z| with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hg_mono y z h))]; exact haux y z h hd
    · rw [abs_of_nonneg (sub_nonneg.mpr (hg_mono z y h))]
      exact haux z y h (by rwa [abs_sub_comm])
  let S : Set ℝ := {r : ℝ | ∃ y ∈ Icc (-1 : ℝ) 1, ∃ z ∈ Icc (-1 : ℝ) 1,
    |y - z| < 2 / (n : ℝ) ∧ r = |g y - g z|}
  have hmem_le : ∀ r ∈ S, r ≤ 1 := fun _ ⟨y, _, z, _, hd, hr⟩ ↦
    hr ▸ hg_osc y z (by simpa [n] using hd)
  have hsup_le : sSup S ≤ 1 :=
    csSup_le ⟨0, 0, by simp, 0, by simp, by norm_num [n], by simp⟩ hmem_le
  have hgraph0 : graphLaplacianEps (uniformIntervalGrid 3) ε g 0 = 0 := by
    rw [graphLaplacianEps_apply, show graphNeighborFinset (uniformIntervalGrid 3) ε 0 = {1} by
      ext j; fin_cases j <;> simp [mem_graphNeighborFinset_iff, uniformIntervalGrid_apply,
        Real.dist_eq, ε] <;> norm_num]
    simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
      uniformIntervalGrid_apply, Fin.val_one]; norm_num
  have hmono : ∀ {a b c : ℝ}, a ≤ b → (∀ y ∈ Icc a b, c ≤ g y) →
      c * (b - a) ≤ ∫ y in a..b, g y := fun {a b c} hab hc ↦ by
    rw [show c * (b - a) = ∫ _ in a..b, c by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hg_cont.intervalIntegrable _ _) hc
  have hrmp1 : ∀ c y : ℝ, 0 ≤ y → 1 ≤ 200 * (y - c) → 1 ≤ rmp c y := fun c y hy h ↦
    le_min le_rfl (le_max_of_le_right (by rwa [abs_of_nonneg hy]))
  have hpos_int : (128 / 100 : ℝ) ≤ ∫ y in (0 : ℝ)..ε, g y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (1 / 100)) (hg_cont.intervalIntegrable (1 / 100) ε),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (1 / 100) (69 / 100)) (hg_cont.intervalIntegrable _ ε)]
    have hi1 := hmono (a := 0) (b := 1 / 100) (c := 0) (by norm_num) fun y _ ↦
      add_nonneg (hrmp_01 _ _).1 (hrmp_01 _ _).1
    have hi2 := hmono (a := 1 / 100) (b := 69 / 100) (c := 1) (by norm_num) fun y hy ↦ by
      have := hrmp1 (1 / 200) y (by linarith [hy.1]) (by linarith [hy.1])
      simp only [g]; linarith [(hrmp_01 (68 / 100) y).1]
    have hi3 := hmono (a := 69 / 100) (b := ε) (c := 2) (by norm_num [ε]) fun y hy ↦ by
      have := hrmp1 (1 / 200) y (by linarith [hy.1]) (by linarith [hy.1])
      have := hrmp1 (68 / 100) y (by linarith [hy.1]) (by linarith [hy.1])
      simp only [g]; linarith
    norm_num [ε] at hi1 hi2 hi3; linarith
  have hav_gt : (1 : ℝ) < intervalAveragingLaplacian ε g 0 := by
    rw [intervalAveragingLaplacian_apply,
      intervalTruncBall_eq_ball_of_mem_Icc ⟨by norm_num [ε], by norm_num [ε]⟩,
      Real.ball_eq_Ioo, zero_sub, zero_add, Measure.real, Real.volume_Ioo,
      show ε - -ε = 2 * ε by ring, ENNReal.toReal_ofReal (by norm_num [ε]),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num [ε])]
    simp only [show g 0 = 0 by norm_num [g, rmp], sub_zero]
    rw [show (∫ y in (-ε)..ε, g y) = 2 * ∫ y in (0 : ℝ)..ε, g y by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (-ε) 0) (hg_cont.intervalIntegrable 0 ε),
        show (∫ y in (-ε)..(0 : ℝ), g y) = ∫ y in (0 : ℝ)..ε, g y by
          rw [← intervalIntegral.integral_congr fun y _ ↦ show g (-y) = g y by simp [g, rmp],
            intervalIntegral.integral_comp_neg]; simp]; ring]
    have hε_pos : (0 : ℝ) < ε := by norm_num [ε]
    rw [show (2 * ε)⁻¹ * (2 * ∫ y in (0 : ℝ)..ε, g y) = ε⁻¹ * ∫ y in (0 : ℝ)..ε, g y by
      field_simp [hε_pos.ne']]
    linarith [mul_le_mul_of_nonneg_left hpos_int (inv_nonneg.mpr hε_pos.le),
      show (1 : ℝ) < ε⁻¹ * (128 / 100 : ℝ) by norm_num [ε]]
  refine ⟨g, hg_cont, ⟨1, hmem_le⟩, ?_⟩
  change sSup S <
    |intervalAveragingLaplacian ε g 0 - graphLaplacianEps (uniformIntervalGrid 3) ε g 0|
  rw [hgraph0, sub_zero, abs_of_pos (by linarith)]; linarith

/-- **Verified counterexample to `n > 1 / ε` in Section 4.3**: at `n = 3`, `ε = 2 / 5`
(satisfying `1 / 3 < 2 / 5` and `2 / 5 < 1 / (3 - 1)`), `x = 1 / 2 ∈ [-1, 1]`, and
`f(t) = t^2`, the uniform grid `{-1, 0, 1}` has no points within `2 / 5` of `1 / 2`, so
`graphLaplacianEps (uniformIntervalGrid 3) (2 / 5) f (1 / 2) = 0`, whereas
`intervalAveragingLaplacian (2 / 5) f (1 / 2) = 4 / 75 ≠ 0`. -/
theorem erratum_uniformIntervalGrid_empty_of_inv_n_lt_eps :
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    graphNeighborFinset (uniformIntervalGrid 3) (2 / 5) (1 / 2) = ∅ ∧
      graphLaplacianEps (uniformIntervalGrid 3) (2 / 5) f (1 / 2) = 0 ∧
      intervalAveragingLaplacian (2 / 5) f (1 / 2) = 4 / 75 ∧
      intervalAveragingLaplacian (2 / 5) f (1 / 2) ≠
        graphLaplacianEps (uniformIntervalGrid 3) (2 / 5) f (1 / 2) := by
  intro f
  have hempty : graphNeighborFinset (uniformIntervalGrid 3) (2 / 5) (1 / 2) = ∅ := by
    ext j
    fin_cases j <;>
      simp [mem_graphNeighborFinset_iff, uniformIntervalGrid_apply, Real.dist_eq] <;>
      norm_num
  have hgraph0 : graphLaplacianEps (uniformIntervalGrid 3) (2 / 5) f (1 / 2) = 0 :=
    graphLaplacianEps_eq_zero_of_eq_empty hempty
  have havg : intervalAveragingLaplacian (2 / 5) f (1 / 2) = 4 / 75 := by
    rw [intervalAveragingLaplacian_apply,
      intervalTruncBall_eq_ball_of_mem_Icc ⟨by norm_num, by norm_num⟩,
      Real.ball_eq_Ioo, Measure.real, Real.volume_Ioo,
      show (1 / 2 : ℝ) + 2 / 5 - (1 / 2 - 2 / 5) = 4 / 5 by norm_num,
      ENNReal.toReal_ofReal (by norm_num), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hint : ∫ y in ((1 / 2 : ℝ) - 2 / 5)..((1 / 2 : ℝ) + 2 / 5), (f y - f (1 / 2)) =
        16 / 375 := by
      have hderiv : ∀ t ∈ uIcc ((1 / 2 : ℝ) - 2 / 5) ((1 / 2 : ℝ) + 2 / 5),
          HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - (1 / 2 : ℝ) ^ 2 * s) (f t - f (1 / 2)) t :=
        fun t _ ↦ (((hasDerivAt_pow 3 t).div_const 3).sub
          ((hasDerivAt_id t).const_mul ((1 / 2 : ℝ) ^ 2))).congr_deriv (by
            simp only [f]; norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun y : ℝ ↦ f y - f (1 / 2)).intervalIntegrable _ _)]
      norm_num
    rw [hint]
    norm_num
  refine ⟨hempty, hgraph0, havg, ?_⟩
  rw [havg, hgraph0]
  norm_num

end UniformGridGraphLaplacian

/-! ### 2. Combined Convergence Rate and Boundary-Layer Obstruction -/

section CombinedRateInterval

open Filter MeasureTheory Set
open scoped Topology

private lemma integral_eq_sub_of_continuousOn_hasDerivAt {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (-1) 1))
    (hg_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Icc (-1) 1)) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, g y - g x = ∫ t in x..y, g' t := by
  have hle : ∀ {a b : ℝ}, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 → a ≤ b →
      g b - g a = ∫ t in a..b, g' t := fun {a b} ha hb hab ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hg_cont.mono (Icc_subset_Icc ha.1 hb.2))
      (fun t ht ↦ hg_deriv t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩)
      ((hg'_cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)).symm
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact hle hx hy hxy
  · rw [intervalIntegral.integral_symm, ← hle hy hx hyx]; ring

private lemma exists_lipschitz_of_continuousOn_hasDerivAt {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (-1) 1))
    (hg_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Icc (-1) 1)) :
    ∃ L ≥ (0 : ℝ), ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      |g y - g z| ≤ L * |y - z| ^ (1 : ℝ) := by
  obtain ⟨t₀, _, ht₀max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hg'_cont.abs
  refine ⟨|g' t₀|, abs_nonneg _, fun y hy z hz ↦ ?_⟩
  rw [Real.rpow_one,
    integral_eq_sub_of_continuousOn_hasDerivAt hg_cont hg_deriv hg'_cont z hz y hy]
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := z) (b := y) (f := g') (C := |g' t₀|) fun t ht ↦ by
      simpa [Real.norm_eq_abs] using ht₀max ((uIcc_subset_Icc hz hy) (uIoc_subset_uIcc ht))

/-- **Combined convergence rate for uniform-grid graph Laplacians**: if `f'(-1) = f'(1) = 0` and
`f''` is `α`-Hölder on `[-1, 1]` with `α > 0`, then choosing `ε(n) = n^{-1 / (α + 2)}` gives
a constant `C ≥ 0` such that for all `n ≥ 3` and every `x ∈ [-1 + ε(n), 1 - ε(n)] ∪ {-1, 1}`,
`|(1 / 6) f''(x) - ε(n)⁻² L_{ε(n), n} f(x)| ≤ C n^{-α / (α + 2)}`. -/
theorem exists_eps_and_bound_graphLaplacianEps_of_holder {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf'_neg1 : f' (-1) = 0) (hf'_pos1 : f' 1 = 0)
    {C₂ α : ℝ} (hC₂ : 0 ≤ C₂) (hα0 : 0 < α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f'' y - f'' z| ≤ C₂ * |y - z| ^ α) :
    ∃ (ε : ℕ → ℝ) (C : ℝ),
      0 ≤ C ∧ (∀ n : ℕ, 3 ≤ n → 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, 3 ≤ n → ∀ x ∈ Icc (-1 + ε n) (1 - ε n) ∪ ({-1, 1} : Set ℝ),
        |(1 / 6 : ℝ) * f'' x -
            (ε n ^ 2)⁻¹ * graphLaplacianEps (uniformIntervalGrid n) (ε n) f x| ≤
          C * (n : ℝ) ^ (-α / (α + 2)) := by
  obtain ⟨C₁, hC₁, hf_lip⟩ :=
    exists_lipschitz_of_continuousOn_hasDerivAt hf_cont hf_deriv hf'_cont
  let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 : ℝ) / (α + 2))
  let C : ℝ := C₂ / 6 + 8 * C₁
  refine ⟨ε, C, by positivity, fun n hn ↦ Real.rpow_pos_of_pos (by positivity) _,
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / (α + 2) by positivity)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp only [Function.comp_apply, ε, neg_div],
    fun n hn x hx ↦ ?_⟩
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hε_pos : 0 < ε n := Real.rpow_pos_of_pos hn_pos _
  have hε_le1 : ε n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
  have hε_ge : 1 / ((n : ℝ) - 1) ≤ ε n := by
    rw [one_div, show ε n = ((n : ℝ) ^ ((1 : ℝ) / (α + 2)))⁻¹ by
      simp only [ε, neg_div, Real.rpow_neg hn_pos.le]]
    refine inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) ?_
    calc (n : ℝ) ^ ((1 : ℝ) / (α + 2)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (one_div_le_one_div_of_le (by norm_num) (by linarith))
      _ = √(n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
      _ ≤ (n : ℝ) - 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hx_cc : x ∈ Icc (-1 : ℝ) 1 := hx.elim
    (fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩) fun h ↦ by rcases h with rfl | rfl <;> simp
  have htri := abs_laplacian_sub_graphLaplacian_scalar_le ((1 / 6 : ℝ) * f'' x)
    (intervalAveragingLaplacian (ε n) f x)
    (graphLaplacianEps (uniformIntervalGrid n) (ε n) f x) (ε n) 2 hε_pos
  rw [Real.rpow_neg hε_pos.le, Real.rpow_two] at htri
  have hpart1 : |(1 / 6 : ℝ) * f'' x - ((ε n) ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x| ≤
      (C₂ / 6) * (ε n) ^ α := by
    rw [abs_sub_comm]
    exact abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_of_holder hf_cont hf_deriv hf'_cont
      hf'_deriv hf'_neg1 hf'_pos1 hC₂ hα0 hhold hε_pos (by linarith) hx
  have hpart2 : |intervalAveragingLaplacian (ε n) f x -
      graphLaplacianEps (uniformIntervalGrid n) (ε n) f x| ≤ (8 * C₁) * (n : ℝ) ^ (-(1 : ℝ)) := by
    simpa [Real.rpow_one, mul_comm] using
      abs_intervalAveragingLaplacian_sub_graphLaplacianEps_le_of_holder (by omega : 2 ≤ n)
        hε_ge hx_cc hf_cont.integrableOn_Icc hC₁ zero_le_one hf_lip
  have hpow1 : (ε n) ^ α = (n : ℝ) ^ (-α / (α + 2)) := by
    simp only [ε, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hpow2 : ((ε n) ^ 2)⁻¹ * (n : ℝ) ^ (-(1 : ℝ)) = (n : ℝ) ^ (-α / (α + 2)) := by
    rw [show ((ε n) ^ 2)⁻¹ = (n : ℝ) ^ (2 / (α + 2)) by
      simp only [ε, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
      congr 1; push_cast; ring, ← Real.rpow_add hn_pos]
    congr 1; field_simp [show α + 2 ≠ 0 by linarith]; ring
  refine (htri.trans
    (add_le_add hpart1 (mul_le_mul_of_nonneg_left hpart2 (by positivity)))).trans_eq ?_
  rw [hpow1, show ((ε n) ^ 2)⁻¹ * ((8 * C₁) * (n : ℝ) ^ (-(1 : ℝ))) =
    (8 * C₁) * (((ε n) ^ 2)⁻¹ * (n : ℝ) ^ (-(1 : ℝ))) by ring, hpow2]; simp only [C]; ring

/-- **`C³` specialization (`α = 1`, rate `n^{-1/3}`)**: if `f'''` is continuous on `[-1, 1]` and
`f'(-1) = f'(1) = 0`, then `ε(n) = n^{-1/3}` achieves the error rate `C n^{-1/3}` uniformly on
`[-1 + ε(n), 1 - ε(n)] ∪ {-1, 1}`. -/
theorem exists_eps_and_bound_graphLaplacianEps_of_continuousOn_thirdDeriv {f f' f'' f''' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1))
    (hf''_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f'' (f''' t) t)
    (hf'''_cont : ContinuousOn f''' (Icc (-1) 1))
    (hf'_neg1 : f' (-1) = 0) (hf'_pos1 : f' 1 = 0) :
    ∃ (ε : ℕ → ℝ) (C : ℝ),
      0 ≤ C ∧ (∀ n : ℕ, 3 ≤ n → 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, 3 ≤ n → ∀ x ∈ Icc (-1 + ε n) (1 - ε n) ∪ ({-1, 1} : Set ℝ),
        |(1 / 6 : ℝ) * f'' x -
            (ε n ^ 2)⁻¹ * graphLaplacianEps (uniformIntervalGrid n) (ε n) f x| ≤
          C * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨L, hL, hlip⟩ :=
    exists_lipschitz_of_continuousOn_hasDerivAt hf''_cont hf''_deriv hf'''_cont
  obtain ⟨ε, C, hC, hpos, htend, hbound⟩ :=
    exists_eps_and_bound_graphLaplacianEps_of_holder hf_cont hf_deriv hf'_cont hf'_deriv
      hf'_neg1 hf'_pos1 hL zero_lt_one hlip
  exact ⟨ε, C, hC, hpos, htend, fun n hn x hx ↦ by
    simpa [show (-(1 : ℝ) / ((1 : ℝ) + 2)) = -(1 / 3 : ℝ) by norm_num] using hbound n hn x hx⟩

/-- **Boundary-layer obstruction for uniform-grid graph Laplacians**: for `f(y) = (1 - y²)²` and
any scale sequence `ε(n) → 0⁺` with `n ε(n)² → ∞` (in particular `ε(n) = c n^{-1 / (α + 2)}`),
evaluating at `x_n = -1 + ε(n) / 2 ∈ [-1, 1]` yields
`ε(n)⁻² L_{ε(n), n} f(x_n) - (1 / 6) f''(x_n) → 2 / 3 ≠ 0`, precluding a global uniform bound
over all `x ∈ [-1, 1]`. -/
theorem boundaryLayerObstruction_graphLaplacianEps {ε : ℕ → ℝ}
    (hε_zero : Tendsto ε atTop (𝓝[>] 0))
    (hε_scale : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ 2) atTop atTop) :
    let f : ℝ → ℝ := fun y ↦ (1 - y ^ 2) ^ 2
    let f'' : ℝ → ℝ := fun y ↦ 12 * y ^ 2 - 4
    Tendsto (fun n : ℕ ↦
        (ε n ^ 2)⁻¹ * graphLaplacianEps (uniformIntervalGrid n) (ε n) f (-1 + ε n / 2) -
          (1 / 6 : ℝ) * f'' (-1 + ε n / 2))
      atTop (𝓝 (2 / 3 : ℝ)) := by
  intro f f''
  have hf_lip : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      |f y - f z| ≤ 4 * |y - z| ^ (1 : ℝ) := fun y hy z hz ↦ by
    rw [Real.rpow_one, show f y - f z = (2 - y ^ 2 - z ^ 2) * (z + y) * (z - y) by
      simp only [f]; ring, abs_mul, abs_mul, abs_sub_comm z y]
    have h1 : |2 - y ^ 2 - z ^ 2| ≤ 2 := abs_le.mpr
      ⟨by nlinarith [hy.1, hy.2, hz.1, hz.2], by nlinarith [sq_nonneg y, sq_nonneg z]⟩
    have h2 : |z + y| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
      (abs_nonneg (y - z))]
  have havg_tend : Tendsto (fun n : ℕ ↦
      (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f (-1 + ε n / 2) -
        (1 / 6 : ℝ) * f'' (-1 + ε n / 2)) atTop (𝓝 (2 / 3 : ℝ)) :=
    (not_uniform_holder_bound_intervalAveragingLaplacian.2.2.2.2.2.1).comp hε_zero
  have hdiff_tend : Tendsto (fun n : ℕ ↦
      (ε n ^ 2)⁻¹ * (graphLaplacianEps (uniformIntervalGrid n) (ε n) f (-1 + ε n / 2) -
        intervalAveragingLaplacian (ε n) f (-1 + ε n / 2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp hε_scale).const_mul (32 : ℝ))
    filter_upwards [eventually_ge_atTop 2, hε_zero.eventually self_mem_nhdsWithin,
      (hε_zero.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one),
      hε_scale.eventually (eventually_ge_atTop (2 : ℝ))] with n hn hε_pos hε_lt1 hbig
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hbd := abs_intervalAveragingLaplacian_sub_graphLaplacianEps_le_of_holder hn
      (ε := ε n) (x := -1 + ε n / 2) (C := 4) (α := 1)
      (by rw [div_le_iff₀ (by linarith)]; nlinarith) ⟨by linarith, by linarith⟩
      ((by fun_prop : Continuous f).continuousOn.integrableOn_Icc) (by norm_num)
      zero_le_one hf_lip
    rw [Real.rpow_one, Real.rpow_neg_one, show (4 : ℝ) * 8 = 32 by norm_num] at hbd
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hbd
      (by positivity : (0 : ℝ) ≤ (ε n ^ 2)⁻¹)).trans_eq
      (by simp only [Function.comp_apply, mul_inv]; ring)
  simpa only [add_zero] using (havg_tend.add hdiff_tend).congr fun n ↦ by ring

end CombinedRateInterval

end Papers.arxiv_2406_19510

end
