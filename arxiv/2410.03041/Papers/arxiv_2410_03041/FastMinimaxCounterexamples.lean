module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.FastMinimaxRate
public import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples for Fast Minimax Rate Discrepancy (`arXiv:2410.03041v4`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
reusable Gaussian tail, box, and hyperplane helpers together with explicit Gaussian
counterexamples and negations for the `log(n / k)` discrepancy in `thm:fast` at `k = n`.

## Main declarations

- **Reusable Gaussian tail & hyperplane helpers**: `gaussianQ_gt_exp_div`,
  `stdGaussian_coord_real_Iic`, `gaussianReal_Icc_pos`,
  `stdGaussian_hyperplane_measureReal_eq_zero`, `localPolyProj_single_weight_pos`,
  `exists_stdGaussian_box_compl_lt`, `stdGaussian_minmaxUpper_eq_zero_measureReal_eq_zero`.
- **Fast rate `log(n / k)` counterexample & negation**: `thm_fast_log_n_div_k_counterexample`,
  `not_thm_fast_log_n_div_k_rpow`.

## Source correspondence

- Section 7 (`slowfast.tex:32–64`, `\label{thm:fast}`) and Appendix G
  (`slowfastproofs.tex:124–178`) of `arXiv:2410.03041v4`.

## Formalization notes

- In `\label{thm:fast}`, the literal `log(n / k)` MSE factor vanishes at `k = n` (the singleton
  partition with `c₁ = 1`). `thm_fast_log_n_div_k_counterexample` and
  `not_thm_fast_log_n_div_k_rpow` formalize this boundary-case discrepancy under standard
  Gaussian noise, while `FastMinimaxRate.lean` proves the sharp bound with `log(2 * n / k)`.
-/

public section

namespace Papers.arxiv_2410_03041

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal BigOperators

/-! ### 1. Gaussian Tail and Hyperplane Helpers -/

section GaussianBoxHelpers

/-- Lower bound `exp(-t^2 / 2) / (3 * (t + 1)) < gaussianQ t` for `t ≥ 0`. -/
lemma gaussianQ_gt_exp_div {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / 2) / (3 * (t + 1)) < gaussianQ t := by
  have hden : 0 < Real.sqrt (t ^ 2 + 4) + t :=
    by linarith [Real.sqrt_pos.mpr (by positivity : 0 < t ^ 2 + 4)]
  have hsqrt_le : Real.sqrt (t ^ 2 + 4) ≤ t + 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hinv : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [← one_div]; exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [Real.pi_lt_four]))
  have hpdf : (1 / 3 : ℝ) * Real.exp (-t ^ 2 / 2) < gaussianPDFReal 0 1 t := by
    rw [gaussianPDFReal_def]; simp only [mul_one, sub_zero, NNReal.coe_one, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right hinv (Real.exp_pos _)
  have hlt1 : Real.exp (-t ^ 2 / 2) / (3 * (t + 1)) <
      (2 * gaussianPDFReal 0 1 t) / (2 * (t + 1)) :=
    (show Real.exp (-t ^ 2 / 2) / (3 * (t + 1)) =
      (2 * ((1 / 3 : ℝ) * Real.exp (-t ^ 2 / 2))) / (2 * (t + 1)) by
        field_simp [(by linarith : 0 < 2 * (t + 1)).ne']).trans_lt (by gcongr)
  exact (hlt1.trans_le (div_le_div_of_nonneg_left
    (mul_nonneg zero_le_two (gaussianPDFReal_nonneg _ _ _)) hden (by linarith))).trans
    (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ t)

/-- Coordinate marginal probability `{x | x i0 ≤ t}` under `stdGaussian` equals `1 - gaussianQ t`.
-/
lemma stdGaussian_coord_real_Iic {n : ℕ} (i0 : Fin n) (t : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | x i0 ≤ t} = 1 - gaussianQ t := by
  have hl := stdGaussian_coord_hasLaw (n := n) i0
  have hmap : ((stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ x i0)) (Set.Iic t) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))) {x | x i0 ≤ t} :=
    Measure.map_apply (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i0).measurable
      measurableSet_Iic
  rw [Measure.real_def, ← hmap, hl.map_eq, ← Measure.real_def, ← Set.compl_Ioi,
    measureReal_compl measurableSet_Ioi, gaussianQ_eq_measureReal_Ioi]; simp

/-- Standard Gaussian assigns strictly positive probability to every non-degenerate `Icc a b`. -/
lemma gaussianReal_Icc_pos (a b : ℝ) (hab : a < b) :
    0 < (gaussianReal 0 1).real (Set.Icc a b) := by
  have hQ : 0 < gaussianQ a - gaussianQ b := sub_pos.mpr (strictAnti_gaussianQ hab)
  rw [gaussianQ_eq_measureReal_Ioi, gaussianQ_eq_measureReal_Ioi, Measure.real_def,
    Measure.real_def, ← ENNReal.toReal_sub_of_le (measure_mono (Set.Ioi_subset_Ioi hab.le))
      (measure_ne_top _ _),
    ← measure_sdiff (Set.Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet
      (measure_ne_top _ _), show Set.Ioi a \ Set.Ioi b = Set.Ioc a b by ext x; simp,
    ← Measure.real_def] at hQ
  exact hQ.trans_le (measureReal_mono Set.Ioc_subset_Icc_self (measure_ne_top _ _))

/-- Any affine hyperplane `{x | ∑ t, w t * x t = α}` with `w i0 ≠ 0` has `stdGaussian`
probability `0`. -/
lemma stdGaussian_hyperplane_measureReal_eq_zero {n : ℕ} (hn : 0 < n)
    {w : Fin n → ℝ} {i0 : Fin n} (hw : w i0 ≠ 0) (α : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x : EuclideanSpace ℝ (Fin n) | ∑ t : Fin n, w t * x t = α} = 0 := by
  rcases n with _ | m
  · exact absurd hn (lt_irrefl 0)
  · let S : Set (Fin (m + 1) → ℝ) := {y | ∑ t : Fin (m + 1), w t * y t = α}
    have hS_meas : MeasurableSet S := (measurableSet_singleton α).preimage
      (Finset.measurable_sum Finset.univ fun t _ ↦ measurable_const.mul (measurable_pi_apply t))
    let H : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      {x : EuclideanSpace ℝ (Fin (m + 1)) | ∑ t : Fin (m + 1), w t * x t = α}
    have hH_meas : MeasurableSet H := (measurableSet_singleton α).preimage
      (Finset.measurable_sum Finset.univ fun t _ ↦
        measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) t).measurable)
    have hpre : (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1))) ⁻¹' H = S :=
      rfl
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i0
    let μ := Measure.pi (fun _ : Fin (m + 1) ↦ gaussianReal 0 1)
    let ν := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) i0
    have hT_meas : MeasurableSet (e.symm ⁻¹' S) := hS_meas.preimage e.symm.measurable
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hslice : ∀ r : Fin m → ℝ,
        (gaussianReal 0 1) ((fun z ↦ (z, r)) ⁻¹' (e.symm ⁻¹' S)) = 0 := fun r ↦ by
      have hsub : (fun z ↦ (z, r)) ⁻¹' (e.symm ⁻¹' S) =
          {(α - ∑ j : Fin m, w (i0.succAbove j) * r j) / w i0} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, S]
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succAbove _ i0]
        simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove]
        constructor
        · intro hz; exact eq_div_of_mul_eq hw (by linarith)
        · intro hz; rw [hz, mul_div_cancel₀ _ hw]; ring
      rw [hsub, measure_singleton]
    have hmeas0 : (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) H = 0 := by
      rw [← map_pi_eq_stdGaussian,
        Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).measurable hH_meas,
        hpre]
      have heq : μ S = ((gaussianReal 0 1).prod ν) (e.symm ⁻¹' S) := by
        rw [← hmp.map_eq, Measure.map_apply e.measurable hT_meas, Set.preimage_preimage]
        congr 1; ext y; simp
      rw [heq, Measure.prod_apply_symm hT_meas]
      simp [hslice]
    rw [Measure.real_def]; change ((stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) H).toReal = 0
    rw [hmeas0, ENNReal.toReal_zero]

/-- The `i0`-th projection weight of `localPolyProj r I (·) i0` is nonzero whenever `i0 ∈ I`. -/
lemma localPolyProj_single_weight_pos {n : ℕ} (r : ℕ) {I : Finset (Fin n)}
    (_hI : I ∈ discreteIntervals n) {i0 : Fin n} (hi0 : i0 ∈ I) :
    ((polyOnInterval n r I).starProjection (EuclideanSpace.single i0 (1 : ℝ))) i0 ≠ 0 := by
  let K := polyOnInterval n r I
  let u := intervalMonomialVec n I 0
  have hu : u ∈ K := by
    dsimp [K]; rw [polyOnInterval_def]
    exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩
  let v := K.starProjection (EuclideanSpace.single i0 (1 : ℝ))
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hinner : inner ℝ v u = 1 := by
      dsimp [v]; rw [← inner_starProjection_eq, Submodule.starProjection_eq_self_iff.mpr hu,
        EuclideanSpace.inner_single_left]
      simp [u, hi0]
    rw [hv0, inner_zero_left] at hinner
    norm_num at hinner
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  rw [norm_sq_starProjection_polyOnInterval_single I i0, localPolyProj_def] at hnorm_pos
  exact hnorm_pos.ne'

/-- For `0 < n` and `0 < p`, there exists `R ≥ 1` such that the complement of the sup-norm box
`{x | ∀ j : Fin n, |x j| ≤ R}` has `stdGaussian` probability strictly less than `p`. -/
lemma exists_stdGaussian_box_compl_lt {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    ∃ R : ℝ, 1 ≤ R ∧
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, |x j| ≤ R}ᶜ < p := by
  let K : ℝ := 2 * (n : ℝ) / p + 1
  have hK1 : 1 < K := by dsimp [K]; linarith [show 0 < 2 * (n : ℝ) / p by positivity]
  have hlogK : 0 < Real.log K := Real.log_pos hK1
  let R : ℝ := max 1 (Real.sqrt (2 * Real.log K))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_nn : 0 ≤ R := by linarith
  have hR_sq : 2 * Real.log K ≤ R ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
  have hexp_le : Real.exp (-R ^ 2 / 2) ≤ K⁻¹ := by
    calc Real.exp (-R ^ 2 / 2) ≤ Real.exp (-Real.log K) := Real.exp_le_exp.mpr (by linarith)
      _ = K⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hsub : {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, |x j| ≤ R}ᶜ ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin n)), {x : EuclideanSpace ℝ (Fin n) | R ≤ |x j|} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨j, hj⟩ := hx
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj.le⟩
  have htail : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, |x j| ≤ R}ᶜ ≤
      2 * (n : ℝ) * Real.exp (-R ^ 2 / 2) := by
    calc (stdGaussian (EuclideanSpace ℝ (Fin n))).real _
        ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real
            (⋃ j ∈ (Finset.univ : Finset (Fin n)), {x | R ≤ |x j|}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ j : Fin n, (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | R ≤ |x j|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j : Fin n, (2 * Real.exp (-R ^ 2 / 2)) :=
          Finset.sum_le_sum fun j _ ↦ by
            simpa using hasSubgaussianMGF_abs_tail (stdGaussian_coord_hasSubgaussianMGF j) hR_nn
      _ = 2 * (n : ℝ) * Real.exp (-R ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlt_p : 2 * (n : ℝ) * Real.exp (-R ^ 2 / 2) < p := by
    calc 2 * (n : ℝ) * Real.exp (-R ^ 2 / 2)
        ≤ 2 * (n : ℝ) * K⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 2 * (n : ℝ) / K := by rw [div_eq_mul_inv]
      _ < p := (div_lt_iff₀ (by linarith)).mpr (by
          dsimp [K]; rw [mul_add, mul_div_cancel₀ _ hp.ne']; linarith)
  exact ⟨R, hR1, htail.trans_lt hlt_p⟩

end GaussianBoxHelpers

/-! ### 2. Counterexample and Negation for `thm:fast` `log(n / k)` Discrepancy -/

section FastRateCounterexamples

private lemma exists_nat_rpow_lt_gaussianQ_sqrt_log {K : ℝ} (hK : 0 < K) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {n : ℕ}, N ≤ n →
      (n : ℝ) ^ (-(K ^ 2 + 1)) < gaussianQ (K * Real.sqrt (Real.log (n : ℝ))) := by
  let M : ℝ := max 1 (12 * (K + 1))
  refine ⟨max 2 (Nat.ceil (Real.exp M)), le_max_left _ _, fun {n} hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let u : ℝ := Real.log (n : ℝ); let t : ℝ := K * Real.sqrt u
  obtain ⟨hu1, h12⟩ : 1 ≤ u ∧ 12 * (K + 1) ≤ u := by
    simpa [M, max_le_iff] using (Real.log_exp M).symm.trans_le (Real.log_le_log (Real.exp_pos M)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)))
  have hu2 : u ^ 2 / 2 ≤ (n : ℝ) := by
    have h := Real.pow_div_factorial_le_exp u (by linarith) 2
    rwa [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num, Real.exp_log hn_pos] at h
  have h3t : 3 * (t + 1) ≤ (n : ℝ) := by
    have hsq : Real.sqrt u ≤ u + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have : t + 1 ≤ 2 * (K + 1) * u := by dsimp [t]; nlinarith
    have : 6 * (K + 1) * u ≤ u ^ 2 / 2 := by nlinarith
    linarith
  have hexp_t : Real.exp (-t ^ 2 / 2) = (n : ℝ) ^ (-(K ^ 2 / 2)) := by
    rw [show -t ^ 2 / 2 = -(K ^ 2 / 2) * u by
      dsimp [t]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring,
      Real.rpow_def_of_pos hn_pos, mul_comm]
  have hpow_le : (n : ℝ) ^ (-(K ^ 2 + 1)) ≤ (n : ℝ) ^ (-(K ^ 2 / 2)) / (n : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      (by nlinarith [sq_nonneg K])
  calc (n : ℝ) ^ (-(K ^ 2 + 1))
      ≤ (n : ℝ) ^ (-(K ^ 2 / 2)) / (n : ℝ) := hpow_le
    _ = Real.exp (-t ^ 2 / 2) / (n : ℝ) := by rw [← hexp_t]
    _ ≤ Real.exp (-t ^ 2 / 2) / (3 * (t + 1)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h3t
    _ < gaussianQ t := gaussianQ_gt_exp_div (by positivity)

/-- Counterexample showing that replacing `log(2 * n / k)` by `log(n / k)` in `thm:fast` fails
at `k = n` (`c₁ = 1`, `σ = 1`, `θstar = 0`) against `1 - n^(-(C_lam^2 + 1))`. -/
theorem thm_fast_log_n_div_k_counterexample (r : ℕ) {C_lam C_mse : ℝ}
    (hClam : 0 < C_lam) (_hCmse : 0 < C_mse) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {n : ℕ}, N ≤ n →
      let part : Finset (Finset (Fin n)) := Finset.univ.image fun i : Fin n ↦ {i}
      IsPiecewisePolyPartition n r part 0 ∧
        (∀ J ∈ part, 1 * (n : ℝ) / (part.card : ℝ) ≤ (J.card : ℝ)) ∧
        let k := part.card
        let lam := C_lam * Real.sqrt ((n : ℝ) * (1 : ℝ) ^ 2 * Real.log (n : ℝ) / (k : ℝ))
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
            {x | ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsMinmaxTrendFilter r lam (0 + x) θhat →
              (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - 0) ^ 2 ≤
                C_mse * (1 : ℝ) ^ 2 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ) *
                  Real.log ((n : ℝ) / (k : ℝ))} <
          1 - (n : ℝ) ^ (-(C_lam ^ 2 + 1)) := by
  obtain ⟨N, hN2, hQ⟩ := exists_nat_rpow_lt_gaussianQ_sqrt_log hClam
  refine ⟨N, hN2, fun {n} hn ↦ ?_⟩
  have hn2 : 2 ≤ n := hN2.trans hn
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  let part : Finset (Finset (Fin n)) := Finset.univ.image fun i : Fin n ↦ {i}
  have hk : part.card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨isPiecewisePolyPartition_singleton n r, fun J hJ ↦ ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    rw [hk, Finset.card_singleton, Nat.cast_one, one_mul, div_self hn_ne]
  · let i0 : Fin n := ⟨0, hn_pos⟩
    let lam : ℝ := C_lam * Real.sqrt ((n : ℝ) * (1 : ℝ) ^ 2 * Real.log (n : ℝ) / (part.card : ℝ))
    have hlam_eq : lam = C_lam * Real.sqrt (Real.log (n : ℝ)) := by
      dsimp [lam]; rw [hk, one_pow, mul_one, mul_div_cancel_left₀ _ hn_ne]
    have hlam_nn : 0 ≤ lam := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
      dsimp [lam]; positivity
    have hsub : {x : EuclideanSpace ℝ (Fin n) | ∀ θhat : EuclideanSpace ℝ (Fin n),
        IsMinmaxTrendFilter r lam (0 + x) θhat → (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - 0) ^ 2 ≤
          C_mse * (1 : ℝ) ^ 2 * ((part.card : ℝ) / (n : ℝ)) *
            Real.log (n : ℝ) * Real.log ((n : ℝ) / (part.card : ℝ))} ⊆ {x | x i0 ≤ lam} := by
      intro x hx; obtain ⟨θhat, hhat⟩ := exists_isMinmaxTrendFilter hlam_nn (r := r) (0 + x)
      have hmse := hx θhat hhat; rw [hk, div_self hn_ne, Real.log_one, mul_zero] at hmse
      have hsum0 : ∑ i : Fin n, (θhat i - 0) ^ 2 ≤ 0 := by
        nlinarith [(by positivity : (0 : ℝ) < 1 / n)]
      have hθ0 : θhat i0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by
        simpa using (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i0)).trans hsum0) (sq_nonneg _))
      have hlo := ((isMinmaxTrendFilter_iff r lam (0 + x) θhat).mp hhat i0).1
      rw [zero_add] at hlo
      have hmin_ge : x i0 - lam ≤ minmaxLower r lam x i0 := by
        refine le_trans ?_ (minmaxInnerMin_le_minmaxLower r lam x
          (mem_intervalsContaining.mpr
            ⟨singleton_mem_discreteIntervals i0, Finset.mem_singleton_self i0⟩))
        rw [minmaxInnerMin_def, dite_eq_left (Finset.mem_singleton_self i0)]
        refine Finset.le_inf' _ _ fun I hI ↦ ?_
        obtain ⟨_, hiI, hsubI⟩ := mem_subintervalsContaining.mp hI
        obtain rfl : I = {i0} := Finset.Subset.antisymm hsubI (Finset.singleton_subset_iff.mpr hiI)
        have hmin : ({i0} : Finset (Fin n)).min' (Finset.singleton_nonempty i0) = i0 :=
          Finset.mem_singleton.mp (Finset.min'_mem _ _)
        have hmax : ({i0} : Finset (Fin n)).max' (Finset.singleton_nonempty i0) = i0 :=
          Finset.mem_singleton.mp (Finset.max'_mem _ _)
        have hcoeff : intervalCoeff ({i0} : Finset (Fin n)) {i0} = -1 / 2 := by
          rw [intervalCoeff_self_eq (Finset.singleton_nonempty i0), hmin, hmax]
          have h0 : i0.val = 0 := rfl
          have hne : (0 : ℕ) ≠ n - 1 := by omega
          simp [h0, hne]
        rw [minmaxIntervalTerm_def, localPolyProj_singleton, hcoeff, Finset.card_singleton,
          Nat.cast_one, div_one]
        linarith
      change x i0 ≤ lam; linarith
    have hgoal_le : (stdGaussian (EuclideanSpace ℝ (Fin n))).real _ ≤
        1 - gaussianQ (C_lam * Real.sqrt (Real.log (n : ℝ))) :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans
        (by rw [stdGaussian_coord_real_Iic, hlam_eq])
    exact hgoal_le.trans_lt (by linarith [hQ hn])

/-- Under `stdGaussian`, `{x | minmaxUpper r lam x i0 = 0}` is contained in a finite union of
proper affine hyperplanes and therefore has probability `0`. -/
lemma stdGaussian_minmaxUpper_eq_zero_measureReal_eq_zero {n : ℕ} (hn : 0 < n)
    (r : ℕ) (lam : ℝ) (i0 : Fin n) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x : EuclideanSpace ℝ (Fin n) | minmaxUpper r lam x i0 = 0} = 0 := by
  let S := intervalsContaining i0
  let H (I J : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∑ t : Fin n,
        ((polyOnInterval n r I).starProjection (EuclideanSpace.single i0 (1 : ℝ))) t * x t =
      -((-1) * (2 * lam) * intervalCoeff I J / (I.card : ℝ))}
  have hsub : {x : EuclideanSpace ℝ (Fin n) | minmaxUpper r lam x i0 = 0} ⊆
      ⋃ J ∈ S, ⋃ I ∈ subintervalsContaining i0 J, H I J := by
    intro x hx
    change minmaxUpper r lam x i0 = 0 at hx
    rw [minmaxUpper_def] at hx
    obtain ⟨J, hJ, hJeq⟩ := Finset.exists_mem_eq_inf' (intervalsContaining_nonempty i0)
      (fun J ↦ minmaxInnerMax r lam x i0 J)
    have hiJ := (mem_intervalsContaining.mp hJ).2
    have hmax0 : minmaxInnerMax r lam x i0 J = 0 := hJeq.symm.trans hx
    rw [minmaxInnerMax_def, dite_eq_left hiJ] at hmax0
    obtain ⟨I, hI, hIeq⟩ := Finset.exists_mem_eq_sup' (subintervalsContaining_nonempty hiJ)
      (fun I ↦ minmaxIntervalTerm r lam (-1) x i0 I J)
    have hterm0 : minmaxIntervalTerm r lam (-1) x i0 I J = 0 := hIeq.symm.trans hmax0
    rw [minmaxIntervalTerm_def, localPolyProj_eq_sum] at hterm0
    refine Set.mem_iUnion₂.mpr ⟨J, hJ, Set.mem_iUnion₂.mpr ⟨I, hI, ?_⟩⟩
    change ∑ t : Fin n,
      ((polyOnInterval n r I).starProjection (EuclideanSpace.single i0 (1 : ℝ))) t * x t =
      -((-1) * (2 * lam) * intervalCoeff I J / (I.card : ℝ))
    linarith
  have hle : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x : EuclideanSpace ℝ (Fin n) | minmaxUpper r lam x i0 = 0} ≤ 0 := by
    calc (stdGaussian (EuclideanSpace ℝ (Fin n))).real _
        ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real
            (⋃ J ∈ S, ⋃ I ∈ subintervalsContaining i0 J, H I J) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ J ∈ S, (stdGaussian (EuclideanSpace ℝ (Fin n))).real
            (⋃ I ∈ subintervalsContaining i0 J, H I J) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ J ∈ S, ∑ I ∈ subintervalsContaining i0 J,
            (stdGaussian (EuclideanSpace ℝ (Fin n))).real (H I J) :=
          Finset.sum_le_sum fun J _ ↦ measureReal_biUnion_finset_le _ _
      _ = ∑ J ∈ S, ∑ _I ∈ subintervalsContaining i0 J, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun I hI ↦ ?_
          obtain ⟨hI_int, hiI, _⟩ := mem_subintervalsContaining.mp hI
          exact stdGaussian_hyperplane_measureReal_eq_zero hn
            (localPolyProj_single_weight_pos r hI_int hiI) _
      _ = 0 := by simp
  exact le_antisymm hle measureReal_nonneg

/-- Negation of the `1 - n^(-c)` MSE statement in `thm:fast` with `log(n / k)`. -/
theorem not_thm_fast_log_n_div_k_rpow (r : ℕ) :
    ¬ ∃ C_lam > 0, ∃ c > (0 : ℝ), ∀ {c₁ : ℝ}, 0 < c₁ → ∃ C_mse > 0,
      ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ → ∀ (θstar : EuclideanSpace ℝ (Fin n))
        {part : Finset (Finset (Fin n))}, IsPiecewisePolyPartition n r part θstar →
        (∀ J ∈ part, c₁ * (n : ℝ) / (part.card : ℝ) ≤ (J.card : ℝ)) →
        let k := part.card
        let lam := C_lam * Real.sqrt ((n : ℝ) * σ ^ 2 * Real.log (n : ℝ) / (k : ℝ))
        ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
          iIndepFun eps P →
          (∀ t s : Fin n, P.map (eps t) = P.map (eps s)) →
          (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
          1 - (n : ℝ) ^ (-c) ≤ P.real {ω | ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsMinmaxTrendFilter r lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
              (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤
                C_mse * σ ^ 2 * ((k : ℝ) / (n : ℝ)) * Real.log (n : ℝ) *
                  Real.log ((n : ℝ) / (k : ℝ))} := by
  rintro ⟨C_lam, hClam, c, hc, hclaim⟩
  obtain ⟨C_mse, _hCmse, hfor⟩ := hclaim (c₁ := 1) one_pos
  let part : Finset (Finset (Fin 2)) := Finset.univ.image fun i : Fin 2 ↦ {i}
  have hk : part.card = 2 := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  have hmin : ∀ J ∈ part, 1 * (2 : ℝ) / (part.card : ℝ) ≤ (J.card : ℝ) := fun J hJ ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ; simp [hk]
  let lam : ℝ := C_lam * Real.sqrt ((2 : ℝ) * (1 : ℝ) ^ 2 * Real.log (2 : ℝ) / (part.card : ℝ))
  have hlam_nn : 0 ≤ lam := by
    have : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp [lam]; positivity
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ θhat : EuclideanSpace ℝ (Fin 2),
    IsMinmaxTrendFilter r lam (0 + x) θhat →
    (1 / (2 : ℝ)) * ∑ i : Fin 2, (θhat i - (0 : EuclideanSpace ℝ (Fin 2)) i) ^ 2 ≤
      C_mse * (1 : ℝ) ^ 2 * ((part.card : ℝ) / (2 : ℝ)) * Real.log (2 : ℝ) *
        Real.log ((2 : ℝ) / (part.card : ℝ))}
  have hN : 1 - (2 : ℝ) ^ (-c) ≤ (stdGaussian (EuclideanSpace ℝ (Fin 2))).real S := by
    simpa [S, lam, Nat.cast_ofNat] using hfor (n := 2) le_rfl zero_le_one
      0 (isPiecewisePolyPartition_singleton 2 r) hmin (stdGaussian_coord_iIndepFun 2)
      (fun t s ↦ (stdGaussian_coord_hasLaw t).map_eq.trans (stdGaussian_coord_hasLaw s).map_eq.symm)
      stdGaussian_coord_hasSubgaussianMGF
  let i0 : Fin 2 := ⟨0, by omega⟩
  have hsub : S ⊆ {x : EuclideanSpace ℝ (Fin 2) | minmaxUpper r lam x i0 = 0} := by
    intro x hx
    let θhat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (minmaxUpper r lam x)
    have hhat : IsMinmaxTrendFilter r lam (0 + x) θhat := by
      rw [zero_add]; exact isMinmaxTrendFilter_minmaxUpper hlam_nn x
    have hmse := hx θhat hhat
    have hk_real : (part.card : ℝ) = 2 := by exact_mod_cast hk
    rw [hk_real, div_self (by norm_num), Real.log_one, mul_zero] at hmse
    have hsum0 : ∑ i : Fin 2, (θhat i - (0 : EuclideanSpace ℝ (Fin 2)) i) ^ 2 ≤ 0 := by
      nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm (by
      simpa using (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i0)).trans hsum0) (sq_nonneg _))
  have hP0 : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real S ≤ 0 :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans_eq
      (stdGaussian_minmaxUpper_eq_zero_measureReal_eq_zero (by omega) r lam i0)
  have hpos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-c) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith))
  linarith

end FastRateCounterexamples

end Papers.arxiv_2410_03041

end
