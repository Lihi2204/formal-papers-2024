module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle

import PaperLib.Analysis.Fourier.Summability.Convergence

/-!
# Fejér Kernel and Converse to the Riemann--Lebesgue Lemma

Formalization of the Fejér kernel identity and the converse to the Riemann--Lebesgue lemma from
Section 1 (`intro.tex`) of Acosta Babb, "A partial converse to the Riemann--Lebesgue lemma for
Bessel--Fourier series of order zero" (`arXiv:2410.17681v1`), proved under standard Lean axioms:

1. **Fejér kernel closed-form identity**: trigonometric quotient formula for the classical Fejér
   kernel on `[0, 1]` away from integer points (`sin (π x) ≠ 0`).
2. **Converse to the Riemann--Lebesgue lemma**: for every nonnegative sequence `a : ℤ → ℝ` with
   `a n → 0` as `|n| → ∞` (`Filter.cofinite`), there exists `f ∈ L¹([0, 1])` (and on
   `AddCircle 1`) whose Fourier coefficients are real and satisfy `a n ≤ f̂(n)` for all `n : ℤ`.

## Main declarations

* `Papers.arxiv_2410_17681.fejerKernel_unitInterval_eq`: trigonometric Fejér kernel identity on
  `[0, 1]`.
* `Papers.arxiv_2410_17681.exists_integrable_le_fourierCoeff`,
  `Papers.arxiv_2410_17681.exists_integrableOn_unitInterval_le_fourierCoeff`: converse to the
  Riemann--Lebesgue lemma on `AddCircle 1` and on `[0, 1]`.

## Source correspondence

From `intro.tex` (`arXiv:2410.17681v1`):
* `\label{eqn:fejer}` — `Papers.arxiv_2410_17681.fejerKernel_unitInterval_eq`.
* `\label{thm:ConRL}` — `Papers.arxiv_2410_17681.exists_integrable_le_fourierCoeff`,
  `Papers.arxiv_2410_17681.exists_integrableOn_unitInterval_le_fourierCoeff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_17681

open Filter MeasureTheory Set AddCircle
open scoped ENNReal Topology Real

/-! ### 1. Fejér Kernel Identity on `[0, 1]` -/

/-- Closed-form trigonometric identity for the periodic Fejér kernel on `[0, 1]`: for any
`N : ℕ` and `x : ℝ` with `sin (π x) ≠ 0`,
`∑ n ∈ [-N, N], (1 - |n| / (N + 1)) e^{2 π i n x} =`
`(N + 1)⁻¹ (sin (π (N + 1) x) / sin (π x)) ^ 2`. -/
theorem fejerKernel_unitInterval_eq (N : ℕ) {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        ((1 - |(n : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * n * x) =
      (((1 / ((N : ℝ) + 1)) *
        (Real.sin (Real.pi * ((N : ℝ) + 1) * x) / Real.sin (Real.pi * x)) ^ 2 : ℝ) : ℂ) := by
  have hset :
      Finset.Ioo (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) = Finset.Icc (-(N : ℤ)) N := by
    ext n; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
  have hkern := circleFejerKernel_coe_of_sin_ne_zero (T := (1 : ℝ)) (Nat.succ_pos N) (t := x)
    (by simpa [div_one] using hx)
  rw [circleFejerKernel_def] at hkern
  have hkern' :
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          ((1 - |(n : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * x) =
        circleFejerKernel (T := (1 : ℝ)) (N + 1) (x : AddCircle (1 : ℝ)) := by
    rw [circleFejerKernel_def, hset]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [fourier_coe_apply, Nat.cast_add, Nat.cast_one]
    simp [div_one]
  rw [hkern', circleFejerKernel_coe_of_sin_ne_zero (T := (1 : ℝ)) (Nat.succ_pos N) (t := x)
    (by simpa [div_one] using hx)]
  congr 1
  rw [one_div, Nat.cast_succ, div_one, div_one,
    show ((N : ℝ) + 1) * Real.pi * x = Real.pi * ((N : ℝ) + 1) * x by ring]

/-! ### 2. Converse to the Riemann--Lebesgue Lemma -/

private lemma exists_antitone_majorant_of_cofinite (a : ℤ → ℝ) (ha_nonneg : ∀ n : ℤ, 0 ≤ a n)
    (ha_tendsto : Tendsto a cofinite (𝓝 0)) :
    ∃ b : ℕ → ℝ, (∀ m : ℕ, 0 ≤ b m) ∧ Antitone b ∧ (∀ n : ℤ, a n ≤ b n.natAbs) ∧
      Tendsto b atTop (𝓝 0) := by
  have hS1 : {k : ℤ | ¬ dist (a k) 0 < 1}.Finite :=
    eventually_cofinite.mp (ha_tendsto.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  have hbdd_range : BddAbove (Set.range a) := by
    refine ⟨1 + ∑ j ∈ hS1.toFinset, a j, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ∈ hS1.toFinset
    · have hle := Finset.single_le_sum (fun j _ ↦ ha_nonneg j) hk
      linarith
    · have hlt : dist (a k) 0 < 1 := by
        simpa [Set.Finite.mem_toFinset] using hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg k)] at hlt
      linarith [Finset.sum_nonneg (s := hS1.toFinset) fun j _ ↦ ha_nonneg j]
  let b : ℕ → ℝ := fun m ↦ sSup (a '' {k : ℤ | m ≤ k.natAbs})
  have hne : ∀ m : ℕ, (a '' {k : ℤ | m ≤ k.natAbs}).Nonempty := fun m ↦
    ⟨a m, m, by simp, rfl⟩
  have hbdd : ∀ m : ℕ, BddAbove (a '' {k : ℤ | m ≤ k.natAbs}) := fun m ↦
    hbdd_range.mono (Set.image_subset_range _ _)
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro m
    exact (ha_nonneg m).trans (le_csSup (hbdd m) ⟨m, by simp, rfl⟩)
  · intro m n hmn
    refine csSup_le_csSup (hbdd m) (hne n) ?_
    exact Set.image_mono fun k hk ↦ hmn.trans hk
  · intro n
    exact le_csSup (hbdd n.natAbs) ⟨n, show n.natAbs ≤ n.natAbs from le_rfl, rfl⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hS : {k : ℤ | ¬ dist (a k) 0 < ε / 2}.Finite :=
      eventually_cofinite.mp (ha_tendsto.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    refine ⟨hS.toFinset.sup Int.natAbs + 1, fun m hm ↦ ?_⟩
    have hb_nn : 0 ≤ b m := (ha_nonneg m).trans (le_csSup (hbdd m) ⟨m, by simp, rfl⟩)
    have hb_le : b m ≤ ε / 2 := by
      refine csSup_le (hne m) ?_
      rintro _ ⟨k, hk, rfl⟩
      have hkn : k ∉ hS.toFinset := by
        intro hmem
        have hsup : k.natAbs ≤ hS.toFinset.sup Int.natAbs := Finset.le_sup hmem
        have hk_le : m ≤ k.natAbs := hk
        omega
      have hlt : dist (a k) 0 < ε / 2 := by simpa [Set.Finite.mem_toFinset] using hkn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg k)] at hlt
      exact hlt.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb_nn]
    linarith

private lemma summable_half_pow_weight (b0 : ℝ) :
    Summable fun j : ℕ ↦ if j = 0 then 2 * b0 else 2 * (1 / 2 : ℝ) ^ j := by
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine hgeom.congr fun j ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ]
  ring

/-- **Converse to the Riemann--Lebesgue lemma on `AddCircle 1`**: for any nonnegative sequence
`a : ℤ → ℝ` with `a n → 0` along `Filter.cofinite`, there exists `g ∈ L¹(AddCircle 1)` whose
Fourier coefficients are real and satisfy `a n ≤ (fourierCoeff g n).re` for all `n : ℤ`. -/
theorem exists_integrable_le_fourierCoeff (a : ℤ → ℝ) (ha_nonneg : ∀ n : ℤ, 0 ≤ a n)
    (ha_tendsto : Tendsto a cofinite (𝓝 0)) :
    ∃ g : AddCircle (1 : ℝ) → ℝ,
      Integrable g haarAddCircle ∧
      ∀ n : ℤ,
        (fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ (g x : ℂ)) n).im = 0 ∧
        a n ≤ (fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ (g x : ℂ)) n).re := by
  classical
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨b, hb_nn, hb_anti, ha_le_b, hb_tend⟩ :=
    exists_antitone_majorant_of_cofinite a ha_nonneg ha_tendsto
  have hcutoff : ∀ j : ℕ, ∃ N : ℕ, ∀ m ≥ N, b m ≤ (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
    have hlt :=
      hb_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1)))
    rw [eventually_atTop] at hlt
    obtain ⟨N, hN⟩ := hlt
    exact ⟨N, fun m hm ↦ (hN m hm).le⟩
  let M : ℕ → ℕ := fun j ↦ Nat.find (hcutoff j)
  have hM_spec : ∀ j m : ℕ, M j ≤ m → b m ≤ (1 / 2 : ℝ) ^ (j + 1) :=
    fun j ↦ Nat.find_spec (hcutoff j)
  let Nseq : ℕ → ℕ := fun j ↦ 2 * M j + 1
  have hNseq_pos : ∀ j : ℕ, 0 < Nseq j := fun j ↦ by dsimp [Nseq]; omega
  let w : ℕ → ℝ := fun j ↦ if j = 0 then 2 * b 0 else 2 * (1 / 2 : ℝ) ^ j
  have hw_nn : ∀ j : ℕ, 0 ≤ w j := fun j ↦ by
    dsimp [w]; split_ifs <;> [exact mul_nonneg zero_le_two (hb_nn 0); positivity]
  have hw_sum : Summable w := summable_half_pow_weight (b 0)
  let F : ℕ → AddCircle (1 : ℝ) → ℝ := fun j x ↦
    w j * (circleFejerKernel (T := (1 : ℝ)) (Nseq j) x).re
  have hF_cont : ∀ j : ℕ, Continuous (F j) := fun j ↦
    continuous_const.mul (Complex.continuous_re.comp (continuous_circleFejerKernel (Nseq j)))
  have hF_nn : ∀ j x, 0 ≤ F j x := fun j x ↦
    mul_nonneg (hw_nn j) (circleFejerKernel_re_nonneg (Nseq j) x)
  have hF_int : ∀ j : ℕ, Integrable (F j) haarAddCircle := fun j ↦
    (hF_cont j).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF_norm_int : ∀ j : ℕ, ∫ x : AddCircle (1 : ℝ), ‖F j x‖ ∂haarAddCircle = w j := fun j ↦ by
    have heq : (fun x : AddCircle (1 : ℝ) ↦ ‖F j x‖) = F j := funext fun x ↦
      Real.norm_of_nonneg (hF_nn j x)
    rw [heq]
    have hK_int : Integrable (circleFejerKernel (T := (1 : ℝ)) (Nseq j)) haarAddCircle :=
      (continuous_circleFejerKernel (Nseq j)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hre : ∫ x : AddCircle (1 : ℝ), (circleFejerKernel (T := (1 : ℝ)) (Nseq j) x).re
          ∂haarAddCircle = 1 := by
      have hcomm := Complex.reCLM.integral_comp_comm hK_int
      simpa [integral_circleFejerKernel (T := (1 : ℝ)) (hNseq_pos j)] using hcomm
    rw [show F j = fun x ↦ w j * (circleFejerKernel (T := (1 : ℝ)) (Nseq j) x).re from rfl,
      integral_const_mul, hre, mul_one]
  have hf'_enorm : ∑' j : ℕ, ∫⁻ x : AddCircle (1 : ℝ), ‖F j x‖ₑ ∂haarAddCircle ≠ ∞ := by
    have hterm : ∀ j : ℕ,
        ∫⁻ x : AddCircle (1 : ℝ), ‖F j x‖ₑ ∂haarAddCircle = (‖w j‖₊ : ℝ≥0∞) := fun j ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int j), hF_norm_int j,
        ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw_nn j)]
    simp_rw [hterm]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hw_sum.abs)
  have hae_sum : ∀ᵐ x : AddCircle (1 : ℝ) ∂haarAddCircle, Summable fun j : ℕ ↦ F j x := by
    have hlt_top : ∫⁻ x : AddCircle (1 : ℝ), ∑' j : ℕ, ‖F j x‖ₑ ∂haarAddCircle ≠ ∞ := by
      rwa [lintegral_tsum fun j ↦ (hF_cont j).measurable.eNorm.aemeasurable]
    filter_upwards [ae_lt_top'
      (AEMeasurable.tsum fun j ↦ (hF_cont j).measurable.eNorm.aemeasurable) hlt_top] with x hx
    have hsum_nn : Summable fun j : ℕ ↦ ‖F j x‖₊ :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [eNorm_eq_nnNorm] using hx.ne)
    exact (NNReal.summable_coe.mpr hsum_nn).of_abs
  let g : AddCircle (1 : ℝ) → ℝ := fun x ↦ ∑' j : ℕ, F j x
  have hg_meas : AEStronglyMeasurable g haarAddCircle := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦
      (by fun_prop : Continuous fun x ↦ ∑ j ∈ Finset.range N, F j x).aestronglyMeasurable) ?_
    filter_upwards [hae_sum] with x hx
    exact hx.hasSum.tendsto_sum_nat
  have hg_fin : HasFiniteIntegral g haarAddCircle := by
    have hg_nn : ∀ x : AddCircle (1 : ℝ), 0 ≤ g x := fun x ↦ tsum_nonneg (fun j ↦ hF_nn j x)
    have hlt : ∫⁻ x : AddCircle (1 : ℝ), ‖g x‖ₑ ∂haarAddCircle < ∞ := by
      calc ∫⁻ x : AddCircle (1 : ℝ), ‖g x‖ₑ ∂haarAddCircle
          ≤ ∫⁻ x : AddCircle (1 : ℝ), ∑' j : ℕ, ‖F j x‖ₑ ∂haarAddCircle := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : Summable fun j ↦ F j x
            · have hle : ‖g x‖ₑ ≤ ∑' j : ℕ, ‖F j x‖ₑ := by
                rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn x)]
                simp_rw [Real.eNorm_eq_ofReal_abs, fun j ↦ abs_of_nonneg (hF_nn j x)]
                rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hF_nn j x) hx]
              exact hle
            · simp [g, tsum_eq_zero_of_not_summable hx]
        _ = ∑' j : ℕ, ∫⁻ x : AddCircle (1 : ℝ), ‖F j x‖ₑ ∂haarAddCircle :=
            lintegral_tsum fun j ↦ (hF_cont j).measurable.eNorm.aemeasurable
        _ < ∞ := lt_top_iff_ne_top.mpr hf'_enorm
    exact hlt
  refine ⟨g, ⟨hg_meas, hg_fin⟩, fun n ↦ ?_⟩
  let G : ℕ → AddCircle (1 : ℝ) → ℂ := fun j x ↦
    fourier (T := (1 : ℝ)) (-n) x * (F j x : ℂ)
  have hG_int : ∀ j : ℕ, Integrable (G j) haarAddCircle := fun j ↦
    (((fourier (-n)).continuous.mul (Complex.continuous_ofReal.comp (hF_cont j)))
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hG_norm_sum : Summable fun j : ℕ ↦ ∫ x : AddCircle (1 : ℝ), ‖G j x‖ ∂haarAddCircle := by
    have hnorm : ∀ j x, ‖G j x‖ = ‖F j x‖ := fun j x ↦ by
      simp [G, fourier_apply, Circle.norm_coe]
    simp_rw [hnorm, hF_norm_int]
    exact hw_sum
  have htsum_eq : ∀ x : AddCircle (1 : ℝ),
      (∑' j : ℕ, G j x) = fourier (T := (1 : ℝ)) (-n) x * (g x : ℂ) := fun x ↦ by
    by_cases hx : Summable fun j : ℕ ↦ F j x
    · exact ((Complex.hasSum_ofReal.mpr hx.hasSum).mul_left (fourier (-n) x)).tsum_eq
    · have hnot : ¬ Summable fun j : ℕ ↦ G j x := by
        intro hGsum
        have hFsum : Summable fun j : ℕ ↦ (F j x : ℂ) := by
          have h := hGsum.mul_left (fourier n x)
          refine h.congr fun j ↦ ?_
          change fourier (T := (1 : ℝ)) n x *
            (fourier (T := (1 : ℝ)) (-n) x * (F j x : ℂ)) = (F j x : ℂ)
          rw [← mul_assoc, ← fourier_add, add_neg_cancel, fourier_zero]
          simp
        exact hx (Complex.summable_ofReal.mp hFsum)
      rw [tsum_eq_zero_of_not_summable hnot, show g x = 0 from tsum_eq_zero_of_not_summable hx,
        Complex.ofReal_zero, mul_zero]
  let c : ℕ → ℝ := fun j ↦ w j * max 0 (1 - |(n : ℝ)| / Nseq j)
  have hc_nn : ∀ j : ℕ, 0 ≤ c j := fun j ↦ mul_nonneg (hw_nn j) (le_max_left _ _)
  have hc_le_w : ∀ j : ℕ, c j ≤ w j := fun j ↦ by
    refine mul_le_of_le_one_right (hw_nn j) (max_le zero_le_one ?_)
    have hnn : 0 ≤ |(n : ℝ)| / Nseq j := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hc_sum : Summable c := hw_sum.of_nonneg_of_le hc_nn hc_le_w
  have hG_eval : ∀ j : ℕ,
      ∫ x : AddCircle (1 : ℝ), G j x ∂haarAddCircle = ((c j : ℝ) : ℂ) := fun j ↦ by
    have heq : G j = fun x : AddCircle (1 : ℝ) ↦
        (w j : ℂ) * (fourier (T := (1 : ℝ)) (-n) x •
          circleFejerKernel (T := (1 : ℝ)) (Nseq j) x) :=
      funext fun x ↦ by
        change fourier (T := (1 : ℝ)) (-n) x *
            ((w j * (circleFejerKernel (T := (1 : ℝ)) (Nseq j) x).re : ℝ) : ℂ) =
          (w j : ℂ) *
            (fourier (T := (1 : ℝ)) (-n) x • circleFejerKernel (T := (1 : ℝ)) (Nseq j) x)
        rw [smul_eq_mul, Complex.ofReal_mul, ofReal_re_circleFejerKernel]
        ring
    rw [heq, integral_const_mul]
    change (w j : ℂ) *
      fourierCoeff (circleFejerKernel (T := (1 : ℝ)) (Nseq j)) n = ((c j : ℝ) : ℂ)
    rw [fourierCoeff_circleFejerKernel (hNseq_pos j) n, ← Complex.ofReal_mul]
  have hfc :
      fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ (g x : ℂ)) n = ((∑' j : ℕ, c j : ℝ) : ℂ) := by
    have hint_tsum := (integral_tsum_of_summable_integral_norm hG_int hG_norm_sum).symm
    simp_rw [htsum_eq, hG_eval] at hint_tsum
    have hfc_eq : fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ (g x : ℂ)) n =
        ∫ x : AddCircle (1 : ℝ),
          fourier (T := (1 : ℝ)) (-n) x * (g x : ℂ) ∂haarAddCircle := rfl
    rw [hfc_eq, hint_tsum, (Complex.hasSum_ofReal.mpr hc_sum.hasSum).tsum_eq]
  rw [hfc, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  by_cases hb0 : b n.natAbs = 0
  · exact (ha_le_b n).trans (hb0.symm ▸ tsum_nonneg hc_nn)
  · have hb_pos : 0 < b n.natAbs := lt_of_le_of_ne (hb_nn _) (Ne.symm hb0)
    have hpow_tend : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨j1, hj1⟩ := (hpow_tend.eventually (gt_mem_nhds hb_pos)).exists
    have hn_lt_Mj1 : n.natAbs < M j1 := by
      by_contra! hge
      exact hj1.not_ge (hM_spec j1 n.natAbs hge)
    let j0 : ℕ := Nat.find (p := fun j ↦ n.natAbs < M j) ⟨j1, hn_lt_Mj1⟩
    have hj0_lt : n.natAbs < M j0 :=
      Nat.find_spec (p := fun j ↦ n.natAbs < M j) ⟨j1, hn_lt_Mj1⟩
    have hb_le_half_w : b n.natAbs ≤ w j0 / 2 := by
      cases hj0_eq : j0 with
      | zero =>
        simp only [w, ↓reduceIte]
        linarith [hb_anti (Nat.zero_le n.natAbs)]
      | succ k =>
        have hk_lt : k < j0 := by omega
        have hnot : ¬ n.natAbs < M k := Nat.find_min (p := fun j ↦ n.natAbs < M j)
          ⟨j1, hn_lt_Mj1⟩ hk_lt
        have hMk_le : M k ≤ n.natAbs := not_lt.mp hnot
        have hbm := hM_spec k n.natAbs hMk_le
        dsimp only [w]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
        linarith
    have hhalf_le : 1 / 2 ≤ max 0 (1 - |(n : ℝ)| / Nseq j0) := by
      refine le_max_of_le_right ?_
      have hNpos : (0 : ℝ) < Nseq j0 := Nat.cast_pos.mpr (hNseq_pos j0)
      have hdiv_le : |(n : ℝ)| / Nseq j0 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNpos zero_lt_two, ← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast (show n.natAbs * 2 ≤ 1 * Nseq j0 by dsimp [Nseq]; omega)
      linarith
    have hcj0 : a n ≤ c j0 := by
      calc a n ≤ b n.natAbs := ha_le_b n
        _ ≤ w j0 / 2 := hb_le_half_w
        _ = w j0 * (1 / 2) := by ring
        _ ≤ w j0 * max 0 (1 - |(n : ℝ)| / Nseq j0) :=
            mul_le_mul_of_nonneg_left hhalf_le (hw_nn j0)
    exact hcj0.trans (hc_sum.le_tsum j0 fun j _ ↦ hc_nn j)

/-- **Converse to the Riemann--Lebesgue lemma on `[0, 1]`**: for any nonnegative sequence
`a : ℤ → ℝ` with `a n → 0` as `|n| → ∞` (`Filter.cofinite`), there exists `f ∈ L¹([0, 1])` whose
Fourier coefficients are real and satisfy `a n ≤ ∫ x in 0..1, f x e^{-2 π i n x}` for all
`n : ℤ`. -/
theorem exists_integrableOn_unitInterval_le_fourierCoeff (a : ℤ → ℝ)
    (ha_nonneg : ∀ n : ℤ, 0 ≤ a n)
    (ha_tendsto : Tendsto (fun n : ℤ ↦ a n) cofinite (𝓝 0)) :
    ∃ f : ℝ → ℝ, IntegrableOn f (Set.Icc 0 1) ∧
      ∀ n : ℤ,
        (∫ x in (0 : ℝ)..1,
          (f x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))).im = 0 ∧
        a n ≤ (∫ x in (0 : ℝ)..1,
          (f x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))).re := by
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨g, hg_int, hg_coeff⟩ := exists_integrable_le_fourierCoeff a ha_nonneg ha_tendsto
  let f : ℝ → ℝ := fun x ↦ g (x : AddCircle (1 : ℝ))
  have hf_ioc : IntegrableOn f (Set.Ioc 0 1) := by
    have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rw [zero_add] at hmp
    have hg_vol : Integrable g (volume : Measure (AddCircle (1 : ℝ))) := by
      rwa [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hg_vol).comp_measurePreserving hmp)
  refine ⟨f, hf_ioc.congr_set_ae Ioc_ae_eq_Icc.symm, fun n ↦ ?_⟩
  have hfc_eq :
      fourierCoeff (fun y : AddCircle (1 : ℝ) ↦ (g y : ℂ)) n =
        ∫ x in (0 : ℝ)..1,
          (f x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [f]
    rw [smul_eq_mul, mul_comm, fourier_coe_apply]
    congr 2
    push_cast
    ring
  simpa only [hfc_eq] using hg_coeff n

end Papers.arxiv_2410_17681

end
