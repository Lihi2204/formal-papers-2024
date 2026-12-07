module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v2,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2409_09498.SpectralPositivity

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Renewal Weight Negligibility for Long-Memory Linear Processes

This module formalizes Lemma 2(ii) (`\label{lem1}`, `\label{lindeberg}`) of Ould-Haye and
Philippe, *Asymptotics for irregularly observed long memory processes* (`arXiv:2409.09498`),
building on `Papers.arxiv-2409.09498.SpectralPositivity` (`lemma2_part_i`):

1. Deterministic upper bound $\sup_{j \in \mathbb{Z}} |d_{n, j}(\omega)| \le K n^d$
   (`abs_sampledLinearWeight_le`).
2. Almost-sure linear lower growth $d_n^2(\omega) \ge \delta n$ eventually via the $m$-dependent
   strong law of large numbers (`ae_eventually_le_sampledLinearWeightSqSum`) and divergence
   $d_n^2(\omega) / n^{2d} \to \infty$ (`ae_tendsto_sampledLinearWeightSqSum_div_rpow_atTop`).
3. Feller weight negligibility $\sup_{j \in \mathbb{Z}} d_{n, j}^2 / d_n^2 \to 0$ almost surely
   (`lemma2_part_ii_ae`) and in probability (`lemma2_part_ii`).

## Main declarations

* `Papers.«arxiv-2409.09498».abs_sampledLinearWeight_le`,
  `Papers.«arxiv-2409.09498».ae_eventually_le_sampledLinearWeightSqSum`,
  `Papers.«arxiv-2409.09498».ae_tendsto_sampledLinearWeightSqSum_div_rpow_atTop`,
  `Papers.«arxiv-2409.09498».lemma2_part_ii_ae`,
  `Papers.«arxiv-2409.09498».lemma2_part_ii`

## Source correspondence

Corresponds to `subsampling.tex` (up to `\end{document}`):

* Lemma 2(ii) (`\label{lem1}`, `\label{lindeberg}`): `lemma2_part_ii_ae`, `lemma2_part_ii`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Function NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2409_09498

section Lemma2PartII

/-- Deterministic upper bound on the renewal-sampled linear filter weights:
$\sup_{j \in \mathbb{Z}} |d_{n, j}(\omega)| \le K n^d$ for all $n \ge 1$ and $\omega \in \Omega$. -/
lemma abs_sampledLinearWeight_le {Ω : Type*} {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) (τ : ℕ → Ω → ℕ) (hτ_pos : ∀ i ω, 1 ≤ τ i ω) :
    ∃ K > 0, ∀ n ≥ 1, ∀ (j : ℤ) (ω : Ω),
      |sampledLinearWeight a τ n j ω| ≤ K * (n : ℝ) ^ d := by
  obtain ⟨M, hM, hbd⟩ := ha.exists_bound
  have hd_pos : 0 < d := ha.1
  have hrpow_sum_le : ∀ n : ℕ, 1 ≤ n →
      ∑ r ∈ Finset.range n, ((r : ℝ) + 1) ^ (d - 1) ≤ (1 + d⁻¹) * (n : ℝ) ^ d := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
        Nat.cast_one, Real.one_rpow, mul_one]; linarith [inv_pos.mpr hd_pos]
    | succ m hm ih =>
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hderiv : ∀ x ∈ Set.Icc (m : ℝ) (m + 1),
          HasDerivAt (fun t : ℝ ↦ t ^ d) (d * x ^ (d - 1)) x := fun x hx ↦
        Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm0 hx.1).ne')
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ d)
        (fun t : ℝ ↦ d * t ^ (d - 1)) (by linarith : (m : ℝ) < m + 1)
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
      have hc_le : ((m : ℝ) + 1) ^ (d - 1) ≤ c ^ (d - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm0 hc.1.le) hc.2.le (by linarith [ha.2.1])
      have hmvt : d * ((m : ℝ) + 1) ^ (d - 1) ≤ ((m : ℝ) + 1) ^ d - (m : ℝ) ^ d := by
        rw [show (m : ℝ) + 1 - m = 1 by ring, div_one] at hc_eq
        linarith [mul_le_mul_of_nonneg_left hc_le hd_pos.le]
      have hstep : ((m : ℝ) + 1) ^ (d - 1) ≤ d⁻¹ * (((m : ℝ) + 1) ^ d - (m : ℝ) ^ d) := by
        calc ((m : ℝ) + 1) ^ (d - 1) = d⁻¹ * (d * ((m : ℝ) + 1) ^ (d - 1)) := by
              field_simp [hd_pos.ne']
          _ ≤ d⁻¹ * (((m : ℝ) + 1) ^ d - (m : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hd_pos.le)
      have hpow_le : (m : ℝ) ^ d ≤ ((m : ℝ) + 1) ^ d :=
        Real.rpow_le_rpow hm0.le (by linarith) hd_pos.le
      rw [Finset.sum_range_succ]; push_cast; nlinarith [ih]
  refine ⟨M * (1 + d⁻¹), mul_pos hM (by linarith [inv_pos.mpr hd_pos]), fun n hn j ω ↦ ?_⟩
  let S := (Finset.range n).filter (fun k ↦ j ≤ (linearRenewalTime τ (k + 1) ω : ℤ))
  by_cases hS : S.Nonempty
  · set k₀ : ℕ := S.min' hS
    have hk₀_mem : k₀ ∈ S := S.min'_mem hS
    have hk₀_lt : k₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_le : j ≤ (linearRenewalTime τ (k₀ + 1) ω : ℤ) := (Finset.mem_filter.mp hk₀_mem).2
    have hsplit : sampledLinearWeight a τ n j ω =
        ∑ k ∈ Finset.Ico k₀ n, coeffAt a ((linearRenewalTime τ (k + 1) ω : ℤ) - j) := by
      rw [sampledLinearWeight_apply, ← Finset.sum_range_add_sum_Ico _ hk₀_lt.le]
      have hzero : ∑ k ∈ Finset.range k₀,
          coeffAt a ((linearRenewalTime τ (k + 1) ω : ℤ) - j) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_lt : k < k₀ := Finset.mem_range.mp hk
        have hlt_j : (linearRenewalTime τ (k + 1) ω : ℤ) < j := by
          by_contra hge
          exact hk_lt.not_ge (S.min'_le k (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (hk_lt.trans hk₀_lt), not_lt.mp hge⟩))
        exact coeffAt_of_neg a (by omega)
      rw [hzero, zero_add]
    rw [hsplit]
    calc |∑ k ∈ Finset.Ico k₀ n, coeffAt a ((linearRenewalTime τ (k + 1) ω : ℤ) - j)|
        ≤ ∑ k ∈ Finset.Ico k₀ n, |coeffAt a ((linearRenewalTime τ (k + 1) ω : ℤ) - j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico k₀ n, M * (((k - k₀ : ℕ) : ℝ) + 1) ^ (d - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hk_ge, _⟩ := Finset.mem_Ico.mp hk
          have hT_mono : (k + 1) - (k₀ + 1) ≤
              linearRenewalTime τ (k + 1) ω - linearRenewalTime τ (k₀ + 1) ω := by
            rw [linearRenewalTime_sub_eq_sum τ (by omega : k₀ + 1 ≤ k + 1)]
            simpa [Nat.card_Ico] using Finset.sum_le_sum (s := Finset.Ico (k₀ + 1) (k + 1))
              (f := fun _ ↦ 1) (g := fun i ↦ τ i ω) fun i _ ↦ hτ_pos i ω
          have hT_ge := linearRenewalTime_mono τ (by omega : k₀ + 1 ≤ k + 1) ω
          let u : ℕ := ((linearRenewalTime τ (k + 1) ω : ℤ) - j).toNat
          have hu_eq : (u : ℤ) = (linearRenewalTime τ (k + 1) ω : ℤ) - j :=
            Int.toNat_of_nonneg (by omega)
          rw [← hu_eq, coeffAt_natCast]
          exact (hbd u).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            (by positivity) (by exact_mod_cast (by omega : k - k₀ + 1 ≤ u + 1))
            (by linarith [ha.2.1])) hM.le)
      _ = M * ∑ r ∈ Finset.range (n - k₀), ((r : ℝ) + 1) ^ (d - 1) := by
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_bij (fun k _ ↦ k - k₀)
            (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
            (fun x hx y hy h ↦ by have := Finset.mem_Ico.mp hx; have := Finset.mem_Ico.mp hy; omega)
            (fun r hr ↦ ⟨r + k₀, Finset.mem_Ico.mpr ⟨by omega,
              by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
            fun _ _ ↦ rfl
      _ ≤ M * ∑ r ∈ Finset.range n, ((r : ℝ) + 1) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.sub_le n k₀)) fun _ _ _ ↦ by positivity) hM.le
      _ ≤ M * ((1 + d⁻¹) * (n : ℝ) ^ d) := mul_le_mul_of_nonneg_left (hrpow_sum_le n hn) hM.le
      _ = (M * (1 + d⁻¹)) * (n : ℝ) ^ d := by ring
  · have hzero : sampledLinearWeight a τ n j ω = 0 := by
      rw [sampledLinearWeight_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : (linearRenewalTime τ (k + 1) ω : ℤ) < j := by
        by_contra hge; exact hS ⟨k, Finset.mem_filter.mpr ⟨hk, not_lt.mp hge⟩⟩
      exact coeffAt_of_neg a (by omega)
    rw [hzero, abs_zero]; positivity

private lemma ae_tendsto_diagonal_autocov_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i)) (j : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ r ∈ Finset.range (n - j),
      linearAutocov a 1 ((∑ i ∈ Finset.Ico (r + 1) (r + 1 + j), τ i ω : ℕ) : ℤ))
      atTop (𝓝 (sampledLinearAutocov P a 1 τ (j : ℤ))) := by
  let Z : ℕ → Ω → ℝ := fun r ω ↦
    linearAutocov a 1 ((∑ i ∈ Finset.Ico (r + 1) (r + 1 + j), τ i ω : ℕ) : ℤ)
  have hZ_meas : ∀ r, Measurable (Z r) := fun r ↦
    (Measurable.of_discrete (α := ℕ) (β := ℝ) (f := fun m : ℕ ↦
      linearAutocov a 1 (m : ℤ))).comp (Finset.measurable_sum _ fun i _ ↦ hτ_meas i)
  have hZ_int : Integrable (Z 0) P := Integrable.of_bound (hZ_meas 0).aestronglyMeasurable
    (linearAutocov a 1 0) (ae_of_all _ fun _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_linearAutocov_le ha zero_le_one _)
  have hZ_mean : ∫ ω, Z 0 ω ∂P = sampledLinearAutocov P a 1 τ (j : ℤ) := by
    rw [sampledLinearAutocov_apply]
    have hid := ((identDistrib_sum_Ico_range hτ_indep hτ_ident hτ_meas 1 j).comp
      (u := fun m : ℕ ↦ linearAutocov a 1 (m : ℤ)) Measurable.of_discrete).integral_eq
    simpa only [Z, Function.comp_def, linearRenewalTime_apply, Int.natAbs_natCast] using hid
  have hZ_bd : ∀ r ω, |Z r ω| ≤ linearAutocov a 1 0 :=
    fun _ _ ↦ abs_linearAutocov_le ha zero_le_one _
  have hsl_rem : ∀ s : Fin (j + 1), ∀ᵐ ω ∂P,
      Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹ * ∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω)
        atTop (𝓝 (sampledLinearAutocov P a 1 τ (j : ℤ))) := fun s ↦ by
    let W : ℕ → Ω → ℝ := fun m ω ↦ Z (m * (j + 1) + s.1) ω
    have hW_id : ∀ m : ℕ, IdentDistrib (W m) (Z 0) P P := fun m ↦
      ((identDistrib_sum_Ico_range hτ_indep hτ_ident hτ_meas (m * (j + 1) + s.1 + 1) j).trans
        (identDistrib_sum_Ico_range hτ_indep hτ_ident hτ_meas 1 j).symm).comp
        (u := fun k : ℕ ↦ linearAutocov a 1 (k : ℤ)) Measurable.of_discrete
    have hW_indep : Pairwise (fun m₁ m₂ ↦ IndepFun (W m₁) (W m₂) P) := fun m₁ m₂ hm ↦ by
      let S₁ := Finset.Ico (m₁ * (j + 1) + s.1 + 1) (m₁ * (j + 1) + s.1 + 1 + j)
      let S₂ := Finset.Ico (m₂ * (j + 1) + s.1 + 1) (m₂ * (j + 1) + s.1 + 1 + j)
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨hx1l, hx1r⟩ := Finset.mem_Ico.mp hx1; obtain ⟨hx2l, hx2r⟩ := Finset.mem_Ico.mp hx2
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · nlinarith [Nat.mul_le_mul_right (j + 1) hlt, s.isLt]
        · nlinarith [Nat.mul_le_mul_right (j + 1) hgt, s.isLt]
      have hm1 : Measurable (fun f : (↑S₁ : Set ℕ) → ℕ ↦
          linearAutocov a 1 ((∑ i : ↑S₁, f i : ℕ) : ℤ)) :=
        (Measurable.of_discrete (α := ℕ) (β := ℝ) (f := fun m : ℕ ↦ linearAutocov a 1 (m : ℤ))).comp
          (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
      have hm2 : Measurable (fun f : (↑S₂ : Set ℕ) → ℕ ↦
          linearAutocov a 1 ((∑ i : ↑S₂, f i : ℕ) : ℤ)) :=
        (Measurable.of_discrete (α := ℕ) (β := ℝ) (f := fun m : ℕ ↦ linearAutocov a 1 (m : ℤ))).comp
          (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
      refine ((hτ_indep.indepFun_finset S₁ S₂ hdisj hτ_meas).comp hm1 hm2).congr
        (ae_of_all _ fun ω ↦ by
          dsimp only [W, Z, S₁, Function.comp_def]; congr 2
          exact Finset.sum_coe_sort S₁ (fun i ↦ τ i ω))
        (ae_of_all _ fun ω ↦ by
          dsimp only [W, Z, S₂, Function.comp_def]; congr 2
          exact Finset.sum_coe_sort S₂ (fun i ↦ τ i ω))
    have hW_int : Integrable (W 0) P := (hW_id 0).integrable_iff.mpr hZ_int
    have hW_mean : ∫ ω, W 0 ω ∂P = sampledLinearAutocov P a 1 τ (j : ℤ) := by
      rw [(hW_id 0).integral_eq, hZ_mean]
    filter_upwards [strong_law_ae_real W hW_int hW_indep fun m ↦
      (hW_id m).trans (hW_id 0).symm] with ω hω
    simpa only [hW_mean, div_eq_inv_mul] using hω
  filter_upwards [ae_all_iff.mpr hsl_rem] with ω hω
  rw [Metric.tendsto_nhds]; intro ε hε
  let L := sampledLinearAutocov P a 1 τ (j : ℤ)
  let B := linearAutocov a 1 0
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hZ_bd 0 ω)
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_all.mpr fun s : Fin (j + 1) ↦
    Metric.tendsto_nhds.mp (hω s) (ε / 2) (half_pos hε))
  obtain ⟨N₁, hN₁_pos, hN₁⟩ : ∃ N₁ : ℕ, 1 ≤ N₁ ∧
      ∀ n ≥ N₁, ((j + 1 : ℝ) * B + (j + 1 + j : ℝ) * |L|) / n < ε / 2 := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (Iio_mem_nhds (half_pos hε)))
    exact ⟨max N₁ 1, le_max_right _ _, fun n hn ↦ hN₁ n ((le_max_left N₁ 1).trans hn)⟩
  refine eventually_atTop.mpr ⟨max ((Q₀ + 1) * (j + 1) + j) N₁, fun n hn ↦ ?_⟩
  have hn_N1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hN₁_pos hn_N1)
  have hn_left : (Q₀ + 1) * (j + 1) + j ≤ n := le_trans (le_max_left _ _) hn
  let q : ℕ := (n - j) / (j + 1)
  have hq_ge : Q₀ + 1 ≤ q :=
    Nat.le_div_iff_mul_le (Nat.succ_pos j) |>.mpr (Nat.le_sub_of_add_le hn_left)
  have hpart : ∑ r ∈ Finset.range (q * (j + 1)), Z r ω =
      ∑ s : Fin (j + 1), ∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω := by
    symm; rw [Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_bij (fun (p : ℕ × Fin (j + 1)) _ ↦ p.1 * (j + 1) + p.2.1)
      (fun p hp ↦ Finset.mem_range.mpr (by
        have hp1 : p.1 < q := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        nlinarith [p.2.isLt, Nat.succ_le_of_lt hp1]))
      (fun p₁ _ p₂ _ heq ↦ by
        have hm_eq : (j + 1) * p₁.1 + p₁.2.1 = (j + 1) * p₂.1 + p₂.2.1 := by linarith
        ext
        · have h1 := congrArg (· / (j + 1)) hm_eq
          rwa [Nat.mul_add_div (Nat.succ_pos j), Nat.mul_add_div (Nat.succ_pos j),
            Nat.div_eq_of_lt p₁.2.isLt, Nat.div_eq_of_lt p₂.2.isLt, add_zero, add_zero] at h1
        · have h1 := congrArg (· % (j + 1)) hm_eq
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.isLt,
            Nat.mod_eq_of_lt p₂.2.isLt] at h1
          exact h1)
      (fun r hr ↦ ⟨(r / (j + 1), ⟨r % (j + 1), Nat.mod_lt r (Nat.succ_pos j)⟩),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul
          (by simpa [mul_comm] using Finset.mem_range.mp hr)), Finset.mem_univ _⟩,
        by dsimp only; linarith [Nat.div_add_mod r (j + 1)]⟩)
      fun _ _ ↦ rfl
  have hdiff_tail : |∑ r ∈ Finset.range (n - j), Z r ω -
      ∑ r ∈ Finset.range (q * (j + 1)), Z r ω| ≤ (j + 1 : ℝ) * B := by
    rw [← Finset.sum_range_add_sum_Ico (fun r ↦ Z r ω) (Nat.div_mul_le_self (n - j) (j + 1)),
      add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦ hZ_bd r ω).trans ?_)
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hlt_rem := Nat.lt_div_mul_add (a := n - j) (Nat.succ_pos j)
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.sub_le_of_le_add (by linarith)) hB_nn
  have hmain_err : |∑ s : Fin (j + 1), ((∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω) -
      (q : ℝ) * L)| < (j + 1 : ℝ) * (q : ℝ) * (ε / 2) := by
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ s : Fin (j + 1),
        |(∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω) - (q : ℝ) * L| < (q : ℝ) * (ε / 2) :=
      fun s ↦ by
        have hd := hQ₀ q (by omega) s
        rw [Real.dist_eq] at hd
        calc |(∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω) - (q : ℝ) * L|
            = |(q : ℝ) * ((q : ℝ)⁻¹ * ∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω - L)| := by
              rw [mul_sub, mul_inv_cancel_left₀ hq0.ne']
          _ = (q : ℝ) * |(q : ℝ)⁻¹ * ∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω - L| := by
              rw [abs_mul, abs_of_pos hq0]
          _ < (q : ℝ) * (ε / 2) := mul_lt_mul_of_pos_left hd hq0
    calc |∑ s : Fin (j + 1), ((∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω) - (q : ℝ) * L)|
        ≤ ∑ s : Fin (j + 1), |(∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω) - (q : ℝ) * L| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _s : Fin (j + 1), (q : ℝ) * (ε / 2) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ hterm s
      _ = (j + 1 : ℝ) * (q : ℝ) * (ε / 2) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hq_le_n : (q : ℝ) * (j + 1 : ℝ) ≤ n := by
    exact_mod_cast le_trans (Nat.div_mul_le_self (n - j) (j + 1)) (Nat.sub_le n j)
  have hrem_n : |((q : ℝ) * (j + 1 : ℝ)) - n| ≤ j + 1 + j := by
    have h2 : n - j < q * (j + 1) + (j + 1) := Nat.lt_div_mul_add (a := n - j) (Nat.succ_pos j)
    have hj_le_n : j ≤ n := le_trans (Nat.le_add_left _ _) hn_left
    have hn_le_r : (n : ℝ) ≤ (q : ℝ) * (j + 1 : ℝ) + (j + 1 + j : ℝ) := by
      have : (n : ℝ) ≤ ((q * (j + 1) + (j + 1) + j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this; linarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hsplit : (n : ℝ)⁻¹ * ∑ r ∈ Finset.range (n - j), Z r ω - L =
      (n : ℝ)⁻¹ * (∑ r ∈ Finset.range (n - j), Z r ω - ∑ r ∈ Finset.range (q * (j + 1)), Z r ω) +
      (n : ℝ)⁻¹ * (∑ s : Fin (j + 1),
        ((∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω) - (q : ℝ) * L)) +
      (((q : ℝ) * (j + 1 : ℝ) - n) / n) * L := by
    have hsum_sub : ∑ s : Fin (j + 1),
        ((∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω) - (q : ℝ) * L) =
        (∑ r ∈ Finset.range (q * (j + 1)), Z r ω) - (j + 1 : ℝ) * (q : ℝ) * L := by
      rw [Finset.sum_sub_distrib, ← hpart, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; push_cast; ring
    rw [hsum_sub]; field_simp [hn_real.ne']; ring
  rw [Real.dist_eq, hsplit]
  let T₁ := (n : ℝ)⁻¹ * (∑ r ∈ Finset.range (n - j), Z r ω -
    ∑ r ∈ Finset.range (q * (j + 1)), Z r ω)
  let T₂ := (n : ℝ)⁻¹ * (∑ s : Fin (j + 1),
    ((∑ m ∈ Finset.range q, Z (m * (j + 1) + s.1) ω) - (q : ℝ) * L))
  let T₃ := (((q : ℝ) * (j + 1 : ℝ) - n) / n) * L
  have htri : |T₁ + T₂ + T₃| ≤ (n : ℝ)⁻¹ * ((j + 1 : ℝ) * B) +
      (n : ℝ)⁻¹ * ((j + 1 : ℝ) * (q : ℝ) * (ε / 2)) + ((j + 1 + j : ℝ) / n) * |L| := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      (add_le_add (add_le_add ?_ ?_) ?_))
    · dsimp only [T₁]; rw [abs_mul, abs_of_pos (inv_pos.mpr hn_real)]
      exact mul_le_mul_of_nonneg_left hdiff_tail (inv_nonneg.mpr hn_real.le)
    · dsimp only [T₂]; rw [abs_mul, abs_of_pos (inv_pos.mpr hn_real)]
      exact mul_le_mul_of_nonneg_left hmain_err.le (inv_nonneg.mpr hn_real.le)
    · dsimp only [T₃]; rw [abs_mul, abs_div, abs_of_pos hn_real]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrem_n hn_real.le) (abs_nonneg _)
  have hmid : (n : ℝ)⁻¹ * ((j + 1 : ℝ) * (q : ℝ) * (ε / 2)) ≤ ε / 2 := by
    calc (n : ℝ)⁻¹ * ((j + 1 : ℝ) * (q : ℝ) * (ε / 2)) =
        (((q : ℝ) * (j + 1 : ℝ)) / n) * (ε / 2) := by ring
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
        ((div_le_one hn_real).mpr hq_le_n) (half_pos hε).le
      _ = ε / 2 := one_mul _
  linarith [hN₁ n hn_N1, show (n : ℝ)⁻¹ * ((j + 1 : ℝ) * B) + ((j + 1 + j : ℝ) / n) * |L| =
    ((j + 1 : ℝ) * B + (j + 1 + j : ℝ) * |L|) / n by ring]

/-- Almost-sure linear lower bound on the conditional weight sum of squares:
there almost surely exists $\delta > 0$ such that $d_n^2(\omega) \ge \delta n$ eventually. -/
theorem ae_eventually_le_sampledLinearWeightSqSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i)) :
    ∀ᵐ ω ∂P, ∃ δ > 0, ∀ᶠ n : ℕ in atTop, δ * (n : ℝ) ≤ sampledLinearWeightSqSum a τ n ω := by
  obtain ⟨m, hm_pos, hX_pos, hY_sum⟩ :=
    lemma2_part_i ha zero_lt_one hτ_pos hτ_indep hτ_ident hτ_meas
  let δ : ℝ := ∑ j ∈ Finset.Icc (-(m : ℤ)) m, sampledLinearAutocov P a 1 τ j
  have hδ_pos : 0 < δ := hY_sum
  have hae_diag : ∀ j ∈ Finset.Icc (-(m : ℤ)) m, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ r ∈ Finset.range (n - j.natAbs),
        linearAutocov a 1 ((∑ i ∈ Finset.Ico (r + 1) (r + 1 + j.natAbs), τ i ω : ℕ) : ℤ))
        atTop (𝓝 (sampledLinearAutocov P a 1 τ j)) := fun j _ ↦ by
    filter_upwards [ae_tendsto_diagonal_autocov_avg ha.summable_sq hτ_indep hτ_ident hτ_meas
      j.natAbs] with ω hω
    have heq_cov :
        sampledLinearAutocov P a 1 τ (j.natAbs : ℤ) = sampledLinearAutocov P a 1 τ j := by
      rw [sampledLinearAutocov_apply, sampledLinearAutocov_apply, Int.natAbs_natCast]
    rwa [heq_cov] at hω
  filter_upwards [(ae_ball_iff (Finset.Icc (-(m : ℤ)) m).countable_toSet).mpr hae_diag] with ω hω
  have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
      (n : ℝ)⁻¹ * ∑ r ∈ Finset.range (n - j.natAbs),
        linearAutocov a 1 ((∑ i ∈ Finset.Ico (r + 1) (r + 1 + j.natAbs), τ i ω : ℕ) : ℤ))
      atTop (𝓝 δ) := tendsto_finsetSum _ fun j hj ↦ hω j hj
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hsum_lim.eventually (Ioi_mem_nhds (half_lt_self hδ_pos)))
  refine ⟨δ / 2, half_pos hδ_pos, eventually_atTop.mpr ⟨max N₀ (m + 1), fun n hn ↦ ?_⟩⟩
  have hn_ge_m : m + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hge_sum : ∑ j ∈ Finset.Icc (-(m : ℤ)) m, ∑ r ∈ Finset.range (n - j.natAbs),
      linearAutocov a 1 ((∑ i ∈ Finset.Ico (r + 1) (r + 1 + j.natAbs), τ i ω : ℕ) : ℤ) ≤
      sampledLinearWeightSqSum a τ n ω := by
    rw [← one_mul (sampledLinearWeightSqSum a τ n ω),
      sampledLinearWeightSqSum_eq_sum_autocov ha.summable_sq 1 τ n ω]
    let P_band := ((Finset.range n) ×ˢ (Finset.range n)).filter fun p ↦ |(p.1 : ℤ) - p.2| ≤ m
    have hord_ge : ∀ u v : ℕ, u ≤ v → m < v - u → (m : ℤ) - 1 ≤
        ((linearRenewalTime τ (v + 1) ω : ℤ) - (linearRenewalTime τ (u + 1) ω : ℤ)).natAbs :=
      fun u v huv hgt ↦ by
        have hsub := linearRenewalTime_sub_eq_sum τ (by omega : u + 1 ≤ v + 1) ω
        have hT_le := linearRenewalTime_mono τ (by omega : u + 1 ≤ v + 1) ω
        have hsum_ge : v - u ≤ ∑ i ∈ Finset.Ico (u + 1) (v + 1), τ i ω := by
          simpa [Nat.card_Ico] using Finset.sum_le_sum (s := Finset.Ico (u + 1) (v + 1))
            (f := fun _ ↦ 1) (g := fun i ↦ τ i ω) fun i _ ↦ hτ_pos i ω
        have := hsub.symm ▸ hsum_ge; omega
    have hband_le : ∑ p ∈ P_band, linearAutocov a 1
        ((linearRenewalTime τ (p.1 + 1) ω : ℤ) - (linearRenewalTime τ (p.2 + 1) ω : ℤ)) ≤
        ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, linearAutocov a 1
          ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp hpnot ↦ ?_
      rw [Finset.mem_filter, not_and] at hpnot
      have hgt : (m : ℤ) < |(p.1 : ℤ) - p.2| := lt_of_not_ge (hpnot hp)
      refine (hX_pos _ ?_).le; rcases le_total p.2 p.1 with hle | hle
      · exact hord_ge p.2 p.1 hle (by rw [abs_of_nonneg (by omega)] at hgt; omega)
      · rw [← Int.natAbs_neg, neg_sub]
        exact hord_ge p.1 p.2 hle (by rw [abs_sub_comm, abs_of_nonneg (by omega)] at hgt; omega)
    refine le_trans (le_of_eq ?_) hband_le
    rw [← (Finset.sum_sigma (Finset.Icc (-(m : ℤ)) m) (fun j ↦ Finset.range (n - j.natAbs))
      (fun q : Σ _ : ℤ, ℕ ↦ linearAutocov a 1
        ((∑ i ∈ Finset.Ico (q.2 + 1) (q.2 + 1 + q.1.natAbs), τ i ω : ℕ) : ℤ)))]
    refine Finset.sum_bij (fun (q : Σ j : ℤ, ℕ) _ ↦
        if 0 ≤ q.1 then (q.2 + q.1.natAbs, q.2) else (q.2, q.2 + q.1.natAbs))
      (fun ⟨j, r⟩ hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
        simp only [P_band, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        split_ifs with hj <;> exact ⟨⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩)
      (fun ⟨j₁, r₁⟩ h₁ ⟨j₂, r₂⟩ h₂ heq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at h₁ h₂; dsimp only at heq
        split_ifs at heq with hj₁ hj₂
        · have h2 := congrArg Prod.snd heq; have h1 := congrArg Prod.fst heq
          have hj : j₁ = j₂ := by omega
          subst hj; subst h2; rfl
        · exfalso; have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; omega
        · exfalso; have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; omega
        · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          have hj : j₁ = j₂ := by omega
          subst hj; subst h1; rfl)
      (fun ⟨k, k'⟩ hk ↦ by
        simp only [P_band, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hk
        have := abs_le.mp hk.2; rcases le_or_gt k' k with hkk | hkk
        · exact ⟨⟨(k : ℤ) - k', k'⟩,
            by simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; omega,
            by
              dsimp only; split_ifs with h0
              · ext <;> dsimp only; omega
              · omega⟩
        · exact ⟨⟨(k : ℤ) - k', k⟩,
            by simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; omega,
            by
              dsimp only; split_ifs with h0
              · omega
              · ext <;> dsimp only; omega⟩)
      fun ⟨j, r⟩ hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
        have hsub := linearRenewalTime_sub_eq_sum τ (by omega : r + 1 ≤ r + 1 + j.natAbs) ω
        have hle := linearRenewalTime_mono τ (by omega : r + 1 ≤ r + 1 + j.natAbs) ω
        dsimp only; split_ifs with hj
        · rw [show r + j.natAbs + 1 = r + 1 + j.natAbs by omega,
            show (linearRenewalTime τ (r + 1 + j.natAbs) ω : ℤ) -
              linearRenewalTime τ (r + 1) ω = ((∑ i ∈ Finset.Ico (r + 1) (r + 1 + j.natAbs),
              τ i ω : ℕ) : ℤ) by omega]
        · rw [show (linearRenewalTime τ (r + 1) ω : ℤ) -
              linearRenewalTime τ (r + j.natAbs + 1) ω =
              -(((∑ i ∈ Finset.Ico (r + 1) (r + 1 + j.natAbs), τ i ω : ℕ) : ℤ)) by
              rw [show r + j.natAbs + 1 = r + 1 + j.natAbs by omega]; omega,
            linearAutocov_neg]
  have hN₀_n := hN₀ n (le_trans (le_max_left _ _) hn)
  rw [← Finset.mul_sum] at hN₀_n
  have hmul := mul_lt_mul_of_pos_left hN₀_n hn_pos
  rw [mul_inv_cancel_left₀ hn_pos.ne'] at hmul; nlinarith

/-- Almost-sure divergence of $d_n^2(\omega) / n^{2d} \to \infty$ as $n \to \infty$. -/
theorem ae_tendsto_sampledLinearWeightSqSum_div_rpow_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ sampledLinearWeightSqSum a τ n ω / (n : ℝ) ^ (2 * d))
      atTop atTop := by
  filter_upwards [ae_eventually_le_sampledLinearWeightSqSum ha hτ_pos hτ_indep hτ_ident hτ_meas]
    with ω ⟨δ, hδ, hlow⟩
  have hlim : Tendsto (fun n : ℕ ↦ δ * (n : ℝ) ^ (1 - 2 * d)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith [ha.2.1] : 0 < 1 - 2 * d)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [hlow, eventually_ge_atTop 1] with n hle hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 * d) := Real.rpow_pos_of_pos hn_pos _
  refine (le_div_iff₀ hpow_pos).mpr ?_
  calc δ * (n : ℝ) ^ (1 - 2 * d) * (n : ℝ) ^ (2 * d)
      = δ * ((n : ℝ) ^ (1 - 2 * d) * (n : ℝ) ^ (2 * d)) := by ring
    _ = δ * (n : ℝ) := by rw [← Real.rpow_add hn_pos]; ring_nf; rw [Real.rpow_one]
    _ ≤ sampledLinearWeightSqSum a τ n ω := hle

/-- Almost-sure Feller negligibility of renewal linear weights:
$\sup_{j \in \mathbb{Z}} d_{n, j}^2 / d_n^2 \to 0$ almost surely as $n \to \infty$. -/
theorem lemma2_part_ii_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ⨆ j : ℤ,
      (sampledLinearWeight a τ n j ω) ^ 2 / sampledLinearWeightSqSum a τ n ω) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbd⟩ := abs_sampledLinearWeight_le ha τ hτ_pos
  filter_upwards [ae_eventually_le_sampledLinearWeightSqSum ha hτ_pos hτ_indep hτ_ident hτ_meas]
    with ω ⟨δ, hδ_pos, hlow⟩
  have hsup_lim : Tendsto (fun n : ℕ ↦ (K ^ 2 / δ) * (n : ℝ) ^ (2 * d - 1)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * d - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith [ha.2.1] : 0 < 1 - 2 * d)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp only [Function.comp_def]; congr 1; ring
    simpa using hrpow.const_mul (K ^ 2 / δ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup_lim
    (eventually_atTop.mpr ⟨0, fun _ _ ↦ Real.iSup_nonneg fun _ ↦
      div_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)⟩) ?_
  filter_upwards [hlow, eventually_ge_atTop 1] with n hle hn1
  refine ciSup_le fun j ↦ ?_
  have hw_le := pow_le_pow_left₀ (abs_nonneg _) (hbd n hn1 j ω) 2
  rw [sq_abs, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ d) 2,
    ← Real.rpow_mul (Nat.cast_nonneg n), show d * ((2 : ℕ) : ℝ) = 2 * d by push_cast; ring] at hw_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  refine (div_le_div₀ (by positivity) hw_le (mul_pos hδ_pos hn_pos) hle).trans_eq ?_
  rw [show (K ^ 2 * (n : ℝ) ^ (2 * d)) / (δ * n) =
      (K ^ 2 / δ) * ((n : ℝ) ^ (2 * d) * (n : ℝ)⁻¹) by ring,
    ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, sub_eq_add_neg]

/-- Feller negligibility in probability of renewal linear weights:
$\sup_{j \in \mathbb{Z}} d_{n, j}^2 / d_n^2 \xrightarrow{P} 0$ as $n \to \infty$. -/
theorem lemma2_part_ii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i)) :
    TendstoInMeasure P
      (fun n ω ↦ ⨆ j : ℤ, (sampledLinearWeight a τ n j ω) ^ 2 / sampledLinearWeightSqSum a τ n ω)
      atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
    (lemma2_part_ii_ae ha hτ_pos hτ_indep hτ_ident hτ_meas)
  exact (Measurable.iSup fun j ↦
    (((measurable_sampledLinearWeight a τ n j).mono (renewalSigma_le hτ_meas)
      le_rfl).pow_const 2).div
      ((measurable_sampledLinearWeightSqSum ha.summable_sq τ n).mono
        (renewalSigma_le hτ_meas) le_rfl)).aestronglyMeasurable

end Lemma2PartII

end Papers.arxiv_2409_09498
