module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.GapInfinityTwoWay
public import Papers.arxiv_2408_08494.LpLowerBoundCore

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_08494.GaussianMixtureTVD

/-!
# `ℓ_p` Sparse Recovery Measurement Lower Bound & Witnesses (`arXiv:2408.08494`, §4.2)

Formalizes **Lemma 4.10** (`lem_bit_lb_to_measurement_lb`, `[pw11]` Lemma 5.2,
`main.tex:775–777`), **Theorem 4.11** (`thm_lp_sparse_recovery_measurement_lb`,
`main.tex:781–783`), and unconditional non-degenerate joint-hypothesis witnesses for
Theorems 4.7, 4.9, 4.11 and Corollary 4.8 of Li–Lin–Woodruff (`arXiv:2408.08494`).

## Main results

- `Papers.arxiv_2408_08494.lem_bit_lb_to_measurement_lb` (Lemma 4.10 / `[pw11]` Lemma 5.2)
- `Papers.arxiv_2408_08494.thm_lp_sparse_recovery_measurement_lb` (Theorem 4.11)
- `Papers.arxiv_2408_08494.thm_gap_infinity_lb_witness`
- `Papers.arxiv_2408_08494.cor_multi_gap_infinity_lb_witness`
- `Papers.arxiv_2408_08494.thm_lp_sparse_recovery_bit_lb_witness`
- `Papers.arxiv_2408_08494.thm_lp_sparse_recovery_measurement_lb_witness`
-/

open Cslib Cslib.Communication Cslib.Streaming Cslib.Probability Cslib.Probability.PMF
open MeasureTheory ProbabilityTheory Real Matrix TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2408_08494

/-! ### Lemma 4.10 (`[pw11]` Lemma 5.2): Linear Measurements to One-Way Bit Protocol -/

/-- **Lemma 4.10 (`[pw11]` Lemma 5.2, `arXiv:2408.08494`, `main.tex:775–777`)**:
Any `m`-measurement (`m < n`) randomized linear `ℓ_p` sparse recovery scheme (`p > 2`) with
per-vector failure probability at most `δ₀` yields, for every distribution `ν` supported on
`M`-bounded integer vector pairs `(a, b)` and every accuracy tolerance `τ > 0`, a deterministic
`b`-bit one-way protocol with
`b ≤ m * (log₂(32 * n⁵ * M² / τ + 2 * n * M + 4) + 1)`
whose output `xhat` is `k`-sparse and satisfies
`‖(a - b) - xhat‖_p ≤ (1 + c)^{1/p} * (‖(a - b)_{-k}‖_p + τ) + τ`
with `ν`-distributional failure probability at most `δ₀ + 1 / n`. -/
theorem lem_bit_lb_to_measurement_lb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n k : ℕ} (hn : 2 ≤ n) (hmn : m < n) {p c δ₀ τ : ℝ}
    (hp : 2 < p) (hc : 0 ≤ c) (hδ₀ : 0 ≤ δ₀) (hτ : 0 < τ)
    (Φ : Ω → Matrix (Fin m) (Fin n) ℝ) (hΦ : Measurable Φ)
    (Dec : Ω → (Fin m → ℝ) → (Fin n → ℝ)) (hDec : Measurable (Function.uncurry Dec))
    (hrec : ∀ x : Fin n → ℝ,
      μ.real {ω | ¬ LpSparseRecoveryRel n k p c x (Dec ω (Φ ω *ᵥ x))} ≤ δ₀)
    {M : ℕ} (hM : 1 ≤ M)
    (ν : PMF ((Fin n → ℤ) × (Fin n → ℤ)))
    (hν : ∀ ab ∈ ν.support, (∀ j, |ab.1 j| ≤ (M : ℤ)) ∧ (∀ j, |ab.2 j| ≤ (M : ℤ))) :
    ∃ (b : ℕ) (P : OneWayProtocol b (Fin n → ℤ) (Fin n → ℤ) (Fin n → ℝ)),
      (b : ℝ) ≤ (m : ℝ) *
        (Real.logb 2 (32 * (n : ℝ) ^ 5 * (M : ℝ) ^ 2 / τ + 2 * (n : ℝ) * (M : ℝ) + 4) + 1) ∧
      (ν.toOuterMeasure {ab |
        let x : Fin n → ℝ := fun j ↦ (ab.1 j : ℝ) - (ab.2 j : ℝ)
        let xhat := P.run ab.1 ab.2
        ¬ (IsKSparse k xhat ∧
           lpNorm p (x - xhat) ≤ (1 + c) ^ (1 / p) * (lpNorm p (tailVec k x) + τ) + τ)}).toReal ≤
        δ₀ + 1 / (n : ℝ) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let σ : ℝ := τ / (2 * (n : ℝ))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let η : ℝ := σ / (8 * (n : ℝ) ^ 3 * (M : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  let γn : Measure (EuclideanSpace ℝ (Fin n)) :=
    multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let box1 : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let suppBox : Finset ((Fin n → ℤ) × (Fin n → ℤ)) := box1.product box1
  have hsupp_sub : ∀ ab ∈ ν.support, ab ∈ suppBox := fun ab hab ↦ by
    rcases hν ab hab with ⟨h1, h2⟩
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_,
      Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    · exact Finset.mem_Icc.mpr (abs_le.mp (h1 j))
    · exact Finset.mem_Icc.mpr (abs_le.mp (h2 j))
  have hν_sum_one : ∑ ab ∈ suppBox, ν ab = 1 := by
    have htsum := ν.tsum_coe
    rw [tsum_eq_sum (s := suppBox) fun ab hab ↦ by
      by_contra hne; exact hab (hsupp_sub ab (by simpa [PMF.mem_support_iff] using hne))] at htsum
    exact htsum
  have hν_toReal_sum : ∑ ab ∈ suppBox, (ν ab).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), hν_sum_one, ENNReal.toReal_one]
  let diffVec : (Fin n → ℤ) × (Fin n → ℤ) → Fin n → ℝ :=
    fun ab j ↦ (ab.1 j : ℝ) - (ab.2 j : ℝ)
  let Bad₁ : (Fin n → ℝ) → Set (Ω × EuclideanSpace ℝ (Fin n)) := fun x ↦
    {q | ¬ LpSparseRecoveryRel n k p c (x + fun j ↦ q.2 j)
      (Dec q.1 (Φ q.1 *ᵥ (x + fun j ↦ q.2 j)))}
  have hBad₁_meas : ∀ x : Fin n → ℝ, MeasurableSet (Bad₁ x) := fun x ↦ by
    have hy : Measurable (fun q : Ω × EuclideanSpace ℝ (Fin n) ↦ x + fun j ↦ q.2 j) :=
      measurable_const.add (Measurable.of_eval fun j ↦
        (EuclideanSpace.proj j).continuous.measurable.comp measurable_snd)
    have hmul : Measurable (fun q : Ω × EuclideanSpace ℝ (Fin n) ↦
        Φ q.1 *ᵥ (x + fun j ↦ q.2 j)) :=
      Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hΦ.comp measurable_fst))).mul
          ((measurable_pi_apply j).comp hy)
    have hxhat : Measurable (fun q : Ω × EuclideanSpace ℝ (Fin n) ↦
        Dec q.1 (Φ q.1 *ᵥ (x + fun j ↦ q.2 j))) :=
      hDec.comp (measurable_fst.prodMk hmul)
    have hsp : MeasurableSet {q : Ω × EuclideanSpace ℝ (Fin n) | IsKSparse k
        (Dec q.1 (Φ q.1 *ᵥ (x + fun j ↦ q.2 j)))} := hxhat measurableSet_isKSparse
    have hlp1 : Measurable (fun q : Ω × EuclideanSpace ℝ (Fin n) ↦
        lpNormPow p ((x + fun j ↦ q.2 j) - Dec q.1 (Φ q.1 *ᵥ (x + fun j ↦ q.2 j)))) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        (continuous_abs.measurable.comp ((measurable_pi_apply j).comp (hy.sub hxhat))).pow_const p
    have hlp2 : Measurable (fun q : Ω × EuclideanSpace ℝ (Fin n) ↦
        (1 + c) * lpNormPow p (tailVec k (x + fun j ↦ q.2 j))) :=
      measurable_const.mul ((measurable_lpNormPow_tailVec hp0).comp hy)
    exact (hsp.inter (measurableSet_le hlp1 hlp2)).compl
  have hsec_left : ∀ (ab : (Fin n → ℤ) × (Fin n → ℤ)) (ω : Ω),
      MeasurableSet {w : EuclideanSpace ℝ (Fin n) | (ω, w) ∈ Bad₁ (diffVec ab)} :=
    fun ab ω ↦ (measurable_const.prodMk measurable_id) (hBad₁_meas (diffVec ab))
  have hsec_right : ∀ (ab : (Fin n → ℤ) × (Fin n → ℤ)) (w : EuclideanSpace ℝ (Fin n)),
      MeasurableSet {ω : Ω | (ω, w) ∈ Bad₁ (diffVec ab)} :=
    fun ab w ↦ (measurable_id.prodMk measurable_const) (hBad₁_meas (diffVec ab))
  have hterm_meas : ∀ ab : (Fin n → ℤ) × (Fin n → ℤ),
      Measurable (fun ω ↦ γn.real {w : EuclideanSpace ℝ (Fin n) | (ω, w) ∈ Bad₁ (diffVec ab)}) :=
    fun ab ↦ by
      have hm : Measurable (fun ω ↦ (∫⁻ w, (Bad₁ (diffVec ab)).indicator
          (1 : Ω × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (ω, w) ∂γn).toReal) :=
        (Measurable.lintegral_prod_right' (ν := γn)
          ((measurable_const.indicator (hBad₁_meas (diffVec ab))) :
            Measurable fun q : Ω × EuclideanSpace ℝ (Fin n) ↦
              (Bad₁ (diffVec ab)).indicator
                (1 : Ω × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) q)).ennreal_toReal
      have heq : (fun ω ↦ (∫⁻ w, (Bad₁ (diffVec ab)).indicator
            (1 : Ω × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (ω, w) ∂γn).toReal) =
          fun ω ↦ γn.real {w : EuclideanSpace ℝ (Fin n) | (ω, w) ∈ Bad₁ (diffVec ab)} := by
        funext ω; dsimp [Measure.real]; congr 1
        have hsec : ∀ w, (Bad₁ (diffVec ab)).indicator
            (1 : Ω × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (ω, w) =
            {w | (ω, w) ∈ Bad₁ (diffVec ab)}.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) w :=
          fun w ↦ by by_cases h : (ω, w) ∈ Bad₁ (diffVec ab) <;> simp [h]
        simp_rw [hsec]
        exact lintegral_indicator_one (hsec_left ab ω)
      rwa [heq] at hm
  have hγn_le1 : ∀ S : Set (EuclideanSpace ℝ (Fin n)), γn.real S ≤ 1 := fun S ↦
    (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
  let Fω : Ω → ℝ := fun ω ↦
    ∑ ab ∈ suppBox, (ν ab).toReal *
      γn.real {w : EuclideanSpace ℝ (Fin n) | (ω, w) ∈ Bad₁ (diffVec ab)}
  have hFω_meas : Measurable Fω :=
    Finset.measurable_sum suppBox fun ab _ ↦ measurable_const.mul (hterm_meas ab)
  have hFω_int : Integrable Fω μ := by
    refine Integrable.of_bound hFω_meas.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      measureReal_nonneg)]
    calc Fω ω ≤ ∑ ab ∈ suppBox, (ν ab).toReal * 1 := Finset.sum_le_sum fun ab _ ↦
          mul_le_mul_of_nonneg_left (hγn_le1 _) ENNReal.toReal_nonneg
      _ = 1 := by simp [hν_toReal_sum]
  have hFω_exp : ∫ ω, Fω ω ∂μ ≤ δ₀ := by
    have hint_ab : ∀ ab : (Fin n → ℤ) × (Fin n → ℤ),
        Integrable (fun ω ↦ γn.real {w | (ω, w) ∈ Bad₁ (diffVec ab)}) μ := fun ab ↦
      Integrable.of_bound (hterm_meas ab).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact hγn_le1 _)
    rw [integral_finsetSum suppBox fun ab _ ↦ (hint_ab ab).const_mul _]
    calc ∑ ab ∈ suppBox, ∫ ω, (ν ab).toReal *
          γn.real {w | (ω, w) ∈ Bad₁ (diffVec ab)} ∂μ
        = ∑ ab ∈ suppBox, (ν ab).toReal *
            ∫ ω, γn.real {w | (ω, w) ∈ Bad₁ (diffVec ab)} ∂μ :=
          Finset.sum_congr rfl fun ab _ ↦ integral_const_mul _ _
      _ ≤ ∑ ab ∈ suppBox, (ν ab).toReal * δ₀ := Finset.sum_le_sum fun ab _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hton : ∫⁻ ω, γn {w | (ω, w) ∈ Bad₁ (diffVec ab)} ∂μ ≤ ENNReal.ofReal δ₀ := by
            have h1 : ∀ ω, γn {w | (ω, w) ∈ Bad₁ (diffVec ab)} =
                ∫⁻ w, (Bad₁ (diffVec ab)).indicator
                  (1 : Ω × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (ω, w) ∂γn :=
              fun ω ↦ by
                have hsec : ∀ w, (Bad₁ (diffVec ab)).indicator
                    (1 : Ω × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (ω, w) =
                    {w | (ω, w) ∈ Bad₁ (diffVec ab)}.indicator
                      (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) w :=
                  fun w ↦ by by_cases h : (ω, w) ∈ Bad₁ (diffVec ab) <;> simp [h]
                simp_rw [hsec]
                exact (lintegral_indicator_one (hsec_left ab ω)).symm
            simp_rw [h1]
            have hind_meas : AEMeasurable ((Bad₁ (diffVec ab)).indicator
                (1 : Ω × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)) (μ.prod γn) :=
              ((measurable_const : Measurable (1 : Ω × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)).indicator
                (hBad₁_meas (diffVec ab))).aemeasurable
            rw [← lintegral_prod _ hind_meas, lintegral_prod_symm _ hind_meas]
            calc ∫⁻ w, ∫⁻ ω, (Bad₁ (diffVec ab)).indicator
                  (1 : Ω × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (ω, w) ∂μ ∂γn
                ≤ ∫⁻ _w, ENNReal.ofReal δ₀ ∂γn := lintegral_mono fun w ↦ by
                  have hsec : ∀ ω, (Bad₁ (diffVec ab)).indicator
                      (1 : Ω × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (ω, w) =
                      {ω | (ω, w) ∈ Bad₁ (diffVec ab)}.indicator (1 : Ω → ℝ≥0∞) ω :=
                    fun ω ↦ by by_cases h : (ω, w) ∈ Bad₁ (diffVec ab) <;> simp [h]
                  simp_rw [hsec]
                  rw [lintegral_indicator_one (hsec_right ab w)]
                  have hle := hrec (diffVec ab + fun j ↦ w j)
                  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
                  exact ENNReal.ofReal_le_ofReal hle
              _ = ENNReal.ofReal δ₀ := by simp
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ measureReal_nonneg)
            (hint_ab ab).aestronglyMeasurable]
          have heq_l : ∫⁻ ω, ENNReal.ofReal (γn.real {w | (ω, w) ∈ Bad₁ (diffVec ab)}) ∂μ =
              ∫⁻ ω, γn {w | (ω, w) ∈ Bad₁ (diffVec ab)} ∂μ :=
            lintegral_congr fun ω ↦ ENNReal.ofReal_toReal (measure_ne_top γn _)
          rw [heq_l]
          calc (∫⁻ ω, γn {w | (ω, w) ∈ Bad₁ (diffVec ab)} ∂μ).toReal
              ≤ (ENNReal.ofReal δ₀).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hton
            _ = δ₀ := ENNReal.toReal_ofReal hδ₀
      _ = δ₀ := by rw [← Finset.sum_mul, hν_toReal_sum, one_mul]
  obtain ⟨ω₀, hω₀⟩ := exists_le_integral_of_integrable hFω_int hFω_exp
  obtain ⟨r, hr, R, U, hRU, hUUT, hUentry⟩ := exists_orthonormal_factorization (Φ ω₀)
  let Z : Matrix (Fin r) (Fin n) ℤ := Matrix.of fun i j ↦ ⌊U i j / η⌋
  let U' : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun i j ↦ η * (Z i j : ℝ)
  have hUdiff : ∀ i j, |U' i j - U i j| ≤ η := fun i j ↦ by
    dsimp [U', Z]
    have h1 : (⌊U i j / η⌋ : ℝ) ≤ U i j / η := Int.floor_le _
    have h2 : U i j / η < (⌊U i j / η⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    have hmul1 : η * (⌊U i j / η⌋ : ℝ) ≤ U i j := by
      have := mul_le_mul_of_nonneg_left h1 hη.le
      rwa [mul_div_cancel₀ _ hη.ne'] at this
    have hmul2 : U i j < η * ((⌊U i j / η⌋ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left h2 hη
      rwa [mul_div_cancel₀ _ hη.ne'] at this
    constructor <;> linarith
  let Dec' : EuclideanSpace ℝ (Fin r) → Fin n → ℝ := fun y ↦ Dec ω₀ (R *ᵥ fun i ↦ y i)
  have hDec'_meas : Measurable Dec' := by
    have hlin : Measurable (fun y : EuclideanSpace ℝ (Fin r) ↦ R *ᵥ fun i ↦ y i) :=
      Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (EuclideanSpace.proj j).continuous.measurable
    exact (hDec.comp (measurable_const.prodMk measurable_id)).comp hlin
  let BadY : (Fin n → ℝ) → Set (EuclideanSpace ℝ (Fin r)) := fun x ↦
    {y | ¬ (IsKSparse k (Dec' y) ∧
      lpNorm p (x - Dec' y) ≤ (1 + c) ^ (1 / p) * (lpNorm p (tailVec k x) + τ) + τ)}
  have hBadY_meas : ∀ x : Fin n → ℝ, MeasurableSet (BadY x) := fun x ↦ by
    have hsp : MeasurableSet {y : EuclideanSpace ℝ (Fin r) | IsKSparse k (Dec' y)} :=
      hDec'_meas measurableSet_isKSparse
    have hlp : Measurable (fun y : EuclideanSpace ℝ (Fin r) ↦ lpNorm p (x - Dec' y)) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (continuous_abs.measurable.comp
          ((measurable_pi_apply j).comp (measurable_const.sub hDec'_meas))).pow_const p).pow_const
        (1 / p)
    exact (hsp.inter (measurableSet_le hlp measurable_const)).compl
  let γr : Measure (EuclideanSpace ℝ (Fin r)) :=
    multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ))
  have hnoise_tail : γn.real {w : EuclideanSpace ℝ (Fin n) | τ < lpNorm p (fun j ↦ w j)} ≤
      1 / (4 * (n : ℝ)) := by
    have h := multivariateGaussian_lpNorm_tail_le (n := n) hp.le hσ hτ
    refine h.trans (le_of_eq ?_)
    dsimp [σ]; field_simp [hn_pos.ne', hτ.ne']; ring
  have hshift_ab : ∀ ab ∈ suppBox,
      γr.real {g : EuclideanSpace ℝ (Fin r) |
          g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈ BadY (diffVec ab)} ≤
        γn.real {w : EuclideanSpace ℝ (Fin n) | (ω₀, w) ∈ Bad₁ (diffVec ab)} +
          1 / (2 * (n : ℝ)) := by
    intro ab hab
    let x := diffVec ab
    let xL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hx_bdd : ∀ j : Fin n, |x j| ≤ 2 * (M : ℝ) := fun j ↦ by
      rcases Finset.mem_product.mp hab with ⟨h1, h2⟩
      have ha1 := abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h1 j))
      have hb1 := abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h2 j))
      have haR : |(ab.1 j : ℝ)| ≤ (M : ℝ) := by exact_mod_cast ha1
      have hbR : |(ab.2 j : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hb1
      calc |x j| = |(ab.1 j : ℝ) - (ab.2 j : ℝ)| := rfl
        _ ≤ |(ab.1 j : ℝ)| + |(ab.2 j : ℝ)| := abs_sub _ _
        _ ≤ 2 * (M : ℝ) := by linarith
    have hdiff_norm : ‖U'.toEuclideanLin xL - U.toEuclideanLin xL‖ / σ ≤ 1 / (4 * (n : ℝ)) := by
      have hcoord : ∀ i : Fin r,
          |(U'.toEuclideanLin xL - U.toEuclideanLin xL) i| ≤ 2 * (n : ℝ) * (M : ℝ) * η := by
        intro i
        have hrew : (U'.toEuclideanLin xL - U.toEuclideanLin xL) i =
            ∑ j : Fin n, (U' i j - U i j) * x j := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            sub_mul, Finset.sum_sub_distrib, xL]
        rw [hrew]
        calc |∑ j : Fin n, (U' i j - U i j) * x j|
            ≤ ∑ j : Fin n, |(U' i j - U i j) * x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, η * (2 * (M : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hUdiff i j) (hx_bdd j) (abs_nonneg _) hη.le
          _ = 2 * (n : ℝ) * (M : ℝ) * η := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hsq : ‖U'.toEuclideanLin xL - U.toEuclideanLin xL‖ ^ 2 ≤
          (2 * (n : ℝ) ^ 2 * (M : ℝ) * η) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin r, ‖(U'.toEuclideanLin xL - U.toEuclideanLin xL) i‖ ^ 2
            ≤ ∑ _i : Fin r, (2 * (n : ℝ) * (M : ℝ) * η) ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
          _ = (r : ℝ) * (2 * (n : ℝ) * (M : ℝ) * η) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ 2 * (2 * (n : ℝ) * (M : ℝ) * η) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hrn : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hr.trans hmn.le)
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
              nlinarith
          _ = (2 * (n : ℝ) ^ 2 * (M : ℝ) * η) ^ 2 := by ring
      have hnorm_le : ‖U'.toEuclideanLin xL - U.toEuclideanLin xL‖ ≤
          2 * (n : ℝ) ^ 2 * (M : ℝ) * η := by
        nlinarith [norm_nonneg (U'.toEuclideanLin xL - U.toEuclideanLin xL),
          show 0 ≤ 2 * (n : ℝ) ^ 2 * (M : ℝ) * η by positivity]
      calc ‖U'.toEuclideanLin xL - U.toEuclideanLin xL‖ / σ
          ≤ (2 * (n : ℝ) ^ 2 * (M : ℝ) * η) / σ := div_le_div_of_nonneg_right hnorm_le hσ.le
        _ = 1 / (4 * (n : ℝ)) := by dsimp [η]; field_simp [hn_pos.ne', hM_pos.ne', hσ.ne']; ring
    have hdiff_le_σ : ‖U'.toEuclideanLin xL - U.toEuclideanLin xL‖ ≤ σ := by
      have h14 : 1 / (4 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
      simpa using (div_le_iff₀ hσ).mp (hdiff_norm.trans h14)
    have hmap_r : γr.map (fun g ↦ g + U'.toEuclideanLin xL) =
        multivariateGaussian (U'.toEuclideanLin xL) (σ ^ 2 • 1) := by
      have h := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin r))
        (Matrix.PosSemidef.one.smul (sq_nonneg σ)) (1 : Matrix (Fin r) (Fin r) ℝ)
        (U'.toEuclideanLin xL)
      simpa [γr] using h
    have hmap_n : γn.map (fun w ↦ U.toEuclideanLin w + U.toEuclideanLin xL) =
        multivariateGaussian (U.toEuclideanLin xL) (σ ^ 2 • 1) := by
      have h := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Matrix.PosSemidef.one.smul (sq_nonneg σ)) U (U.toEuclideanLin xL)
      simpa [γn, hUUT] using h
    have htv_step :
        γr.real {g | g + U'.toEuclideanLin xL ∈ BadY x} -
          γn.real {w | U.toEuclideanLin w + U.toEuclideanLin xL ∈ BadY x} ≤
          1 / (4 * (n : ℝ)) := by
      have h1 : γr.real {g | g + U'.toEuclideanLin xL ∈ BadY x} =
          (multivariateGaussian (U'.toEuclideanLin xL) (σ ^ 2 • 1)).real (BadY x) := by
        rw [← hmap_r, Measure.real, Measure.real, Measure.map_apply (by fun_prop) (hBadY_meas x)]
        rfl
      have h2 : γn.real {w | U.toEuclideanLin w + U.toEuclideanLin xL ∈ BadY x} =
          (multivariateGaussian (U.toEuclideanLin xL) (σ ^ 2 • 1)).real (BadY x) := by
        rw [← hmap_n, Measure.real, Measure.real, Measure.map_apply (by fun_prop) (hBadY_meas x)]
        rfl
      rw [h1, h2]
      exact (le_abs_self _).trans ((abs_measureReal_sub_le_tvDistance (hBadY_meas x)).trans
        ((tvDistance_multivariateGaussian_shift_le _ _ hσ hdiff_le_σ).trans hdiff_norm))
    have hsub_w :
        {w : EuclideanSpace ℝ (Fin n) | U.toEuclideanLin w + U.toEuclideanLin xL ∈ BadY x} ⊆
        {w | (ω₀, w) ∈ Bad₁ x} ∪ {w | τ < lpNorm p (fun j ↦ w j)} := by
      intro w hw
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨hgood1, hgood2⟩
      simp only [Set.mem_ofPred_eq, Bad₁, not_not] at hgood1
      simp only [Set.mem_ofPred_eq, not_lt] at hgood2
      apply hw
      have hRUw : R *ᵥ (fun i ↦ (U.toEuclideanLin w + U.toEuclideanLin xL) i) =
          Φ ω₀ *ᵥ (x + fun j ↦ w j) := by
        rw [← hRU, ← Matrix.mulVec_mulVec]
        congr 1; funext i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Finset.sum_add_distrib, mul_add, add_comm, xL]
      have hxhat_eq : Dec' (U.toEuclideanLin w + U.toEuclideanLin xL) =
          Dec ω₀ (Φ ω₀ *ᵥ (x + fun j ↦ w j)) := congrArg (Dec ω₀) hRUw
      rw [hxhat_eq]
      refine ⟨hgood1.1, ?_⟩
      let wv : Fin n → ℝ := fun j ↦ w j
      let xhat := Dec ω₀ (Φ ω₀ *ᵥ (x + wv))
      have htail_le : lpNorm p (tailVec k (x + wv)) ≤ lpNorm p (tailVec k x) + τ := by
        let I := topKSet k x
        have hI_sp : IsKSparse k (restrictFinset x I) :=
          isKSparse_restrictFinset x ((topKSet_spec k x).1.le.trans (Nat.min_le_left k n))
        have h1 : lpNormPow p (tailVec k (x + wv)) ≤
            lpNormPow p ((x - restrictFinset x I) + wv) := by
          have hopt := lpNormPow_tailVec_le_of_isKSparse hp0 (x + wv) (restrictFinset x I) hI_sp
          have heq : (x + wv) - restrictFinset x I = (x - restrictFinset x I) + wv := by
            funext j; simp; ring
          rwa [heq] at hopt
        have h2 : lpNorm p (tailVec k (x + wv)) ≤ lpNorm p ((x - restrictFinset x I) + wv) :=
          Real.rpow_le_rpow (lpNormPow_nonneg p _) h1 (by positivity)
        have htail_eq : lpNorm p (x - restrictFinset x I) = lpNorm p (tailVec k x) := by
          rw [lpNorm_eq_rpow, lpNorm_eq_rpow,
            lpNormPow_sub_restrict_eq_tailVec hp0 (topKSet_spec k x)]
        have h3 : lpNorm p ((x - restrictFinset x I) + wv) ≤ lpNorm p (tailVec k x) + τ := by
          have hadd := lpNorm_add_le hp1 (x - restrictFinset x I) wv
          rw [htail_eq] at hadd
          have hwv : lpNorm p wv ≤ τ := hgood2
          linarith
        exact h2.trans h3
      have hrec_norm : lpNorm p ((x + wv) - xhat) ≤
          (1 + c) ^ (1 / p) * lpNorm p (tailVec k (x + wv)) := by
        calc lpNorm p ((x + wv) - xhat)
            ≤ ((1 + c) * lpNormPow p (tailVec k (x + wv))) ^ (1 / p) :=
              Real.rpow_le_rpow (lpNormPow_nonneg p _) hgood1.2 (by positivity)
          _ = (1 + c) ^ (1 / p) * lpNorm p (tailVec k (x + wv)) :=
              Real.mul_rpow (by linarith) (lpNormPow_nonneg p _)
      have htri : lpNorm p (x - xhat) ≤ lpNorm p ((x + wv) - xhat) + lpNorm p wv := by
        have heq : x - xhat = ((x + wv) - xhat) + (-wv) := by funext j; simp; ring
        rw [heq]; exact (lpNorm_add_le hp1 _ _).trans (by rw [lpNorm_neg])
      calc lpNorm p (x - xhat)
          ≤ (1 + c) ^ (1 / p) * lpNorm p (tailVec k (x + wv)) + τ := by linarith
        _ ≤ (1 + c) ^ (1 / p) * (lpNorm p (tailVec k x) + τ) + τ := by gcongr
    have hunion : γn.real {w | U.toEuclideanLin w + U.toEuclideanLin xL ∈ BadY x} ≤
        γn.real {w | (ω₀, w) ∈ Bad₁ x} + 1 / (4 * (n : ℝ)) := by
      calc γn.real {w | U.toEuclideanLin w + U.toEuclideanLin xL ∈ BadY x}
          ≤ γn.real ({w | (ω₀, w) ∈ Bad₁ x} ∪ {w | τ < lpNorm p (fun j ↦ w j)}) :=
            measureReal_mono hsub_w
        _ ≤ γn.real {w | (ω₀, w) ∈ Bad₁ x} +
              γn.real {w | τ < lpNorm p (fun j ↦ w j)} := measureReal_union_le _ _
        _ ≤ γn.real {w | (ω₀, w) ∈ Bad₁ x} + 1 / (4 * (n : ℝ)) := by linarith [hnoise_tail]
    have h42 : 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    linarith
  let Gg : EuclideanSpace ℝ (Fin r) → ℝ := fun g ↦
    ∑ ab ∈ suppBox, (ν ab).toReal *
      {g : EuclideanSpace ℝ (Fin r) |
        g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈ BadY (diffVec ab)}.indicator
        (1 : EuclideanSpace ℝ (Fin r) → ℝ) g
  have hG_meas : ∀ ab ∈ suppBox,
      MeasurableSet {g : EuclideanSpace ℝ (Fin r) |
        g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈ BadY (diffVec ab)} :=
    fun ab _ ↦ (measurable_id.add measurable_const) (hBadY_meas (diffVec ab))
  have hGg_int : Integrable Gg γr := by
    refine integrable_finsetSum suppBox fun ab hab ↦ ?_
    exact ((integrable_const (1 : ℝ)).indicator (hG_meas ab hab)).const_mul _
  have hGg_exp : ∫ g, Gg g ∂γr ≤ δ₀ + 1 / (n : ℝ) := by
    have hint_g : ∀ ab ∈ suppBox,
        Integrable (fun g : EuclideanSpace ℝ (Fin r) ↦ (ν ab).toReal *
          {g | g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈ BadY (diffVec ab)}.indicator
            (1 : EuclideanSpace ℝ (Fin r) → ℝ) g) γr := fun ab hab ↦
      ((integrable_const (1 : ℝ)).indicator (hG_meas ab hab)).const_mul _
    change ∫ g, ∑ ab ∈ suppBox, (ν ab).toReal *
        {g | g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈ BadY (diffVec ab)}.indicator
          (1 : EuclideanSpace ℝ (Fin r) → ℝ) g ∂γr ≤ _
    rw [integral_finsetSum suppBox hint_g]
    have hterm : ∀ ab ∈ suppBox,
        ∫ g, (ν ab).toReal *
          {g | g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈
            BadY (diffVec ab)}.indicator (1 : EuclideanSpace ℝ (Fin r) → ℝ) g ∂γr =
        (ν ab).toReal * γr.real {g | g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈
          BadY (diffVec ab)} := fun ab hab ↦ by
      rw [integral_const_mul, integral_indicator_one (hG_meas ab hab)]
    calc ∑ ab ∈ suppBox, ∫ g, (ν ab).toReal *
            {g | g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈
              BadY (diffVec ab)}.indicator (1 : EuclideanSpace ℝ (Fin r) → ℝ) g ∂γr
        = ∑ ab ∈ suppBox, (ν ab).toReal *
            γr.real {g | g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈
              BadY (diffVec ab)} :=
          Finset.sum_congr rfl hterm
      _ ≤ ∑ ab ∈ suppBox, (ν ab).toReal *
            (γn.real {w | (ω₀, w) ∈ Bad₁ (diffVec ab)} + 1 / (2 * (n : ℝ))) :=
          Finset.sum_le_sum fun ab hab ↦
            mul_le_mul_of_nonneg_left (hshift_ab ab hab) ENNReal.toReal_nonneg
      _ = Fω ω₀ + 1 / (2 * (n : ℝ)) := by
          dsimp [Fω]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hν_toReal_sum, one_mul]
      _ ≤ δ₀ + 1 / (n : ℝ) := by
          have : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
          linarith
  obtain ⟨g₀, hg₀⟩ := exists_le_integral_of_integrable hGg_int hGg_exp
  let K : ℕ := ⌈(n : ℝ) * (M : ℝ) * (1 / η + 1)⌉₊
  let bPer : ℕ := Nat.clog 2 (2 * K + 1)
  let b : ℕ := m * bPer
  have hcard_le : Fintype.card (Fin r → Fin (2 * K + 1)) ≤ Fintype.card (BitString b) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    calc (2 * K + 1) ^ r
        ≤ (2 * K + 1) ^ m := Nat.pow_le_pow_right (by omega) hr
      _ ≤ (2 ^ bPer) ^ m := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) m
      _ = 2 ^ b := by rw [← pow_mul, mul_comm]
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let toBox : (Fin n → ℤ) → (Fin r → Fin (2 * K + 1)) := fun a i ↦
    let v : ℤ := (Z *ᵥ a) i + (K : ℤ)
    if hv : 0 ≤ v ∧ v < (2 * K + 1 : ℤ) then ⟨v.toNat, by omega⟩ else ⟨0, by omega⟩
  let fromBox : (Fin r → Fin (2 * K + 1)) → (Fin r → ℤ) := fun w i ↦ (w i : ℤ) - (K : ℤ)
  have hZa_bdd : ∀ a : Fin n → ℤ, (∀ j, |a j| ≤ (M : ℤ)) →
      ∀ i : Fin r, |(Z *ᵥ a) i| ≤ (K : ℤ) := by
    intro a ha i
    have hZentry : ∀ j : Fin n, |(Z i j : ℝ)| ≤ 1 / η + 1 := fun j ↦ by
      dsimp [Z]
      have h1 : (⌊U i j / η⌋ : ℝ) ≤ U i j / η := Int.floor_le _
      have h2 : U i j / η - 1 < (⌊U i j / η⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one (U i j / η)]
      have hU1 : |U i j / η| ≤ 1 / η := by
        rw [abs_div, abs_of_pos hη]; exact div_le_div_of_nonneg_right (hUentry i j) hη.le
      rw [abs_le] at hU1 ⊢; constructor <;> linarith
    have hR : |((Z *ᵥ a) i : ℝ)| ≤ (K : ℝ) := by
      calc |((Z *ᵥ a) i : ℝ)|
          = |∑ j : Fin n, (Z i j : ℝ) * (a j : ℝ)| := by
            simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ j : Fin n, |(Z i j : ℝ) * (a j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, (1 / η + 1) * (M : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hZentry j) (by exact_mod_cast ha j) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * (M : ℝ) * (1 / η + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (K : ℝ) := Nat.le_ceil _
    exact_mod_cast hR
  have hroundtrip : ∀ a : Fin n → ℤ, (∀ j, |a j| ≤ (M : ℤ)) →
      fromBox (Function.invFun enc (enc (toBox a))) = Z *ᵥ a := by
    intro a ha
    rw [Function.leftInverse_invFun enc.injective]
    funext i; dsimp [fromBox, toBox]
    have hK := abs_le.mp (hZa_bdd a ha i)
    have hv : 0 ≤ (Z *ᵥ a) i + (K : ℤ) ∧ (Z *ᵥ a) i + (K : ℤ) < (2 * K + 1 : ℤ) := by omega
    simp only [hv, and_self, ↓reduceDIte]; omega
  let P : OneWayProtocol b (Fin n → ℤ) (Fin n → ℤ) (Fin n → ℝ) :=
    { msg := fun a ↦ enc (toBox a)
      dec := fun msg bvec ↦
        let zA : Fin r → ℤ := fromBox (Function.invFun enc msg)
        let y : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun i ↦
          g₀ i + η * ((zA i : ℝ) - ((Z *ᵥ bvec) i : ℝ))
        Dec' y }
  refine ⟨b, P, ?_, ?_⟩
  · have hK_le : (2 * K + 1 : ℝ) ≤
        32 * (n : ℝ) ^ 5 * (M : ℝ) ^ 2 / τ + 2 * (n : ℝ) * (M : ℝ) + 4 := by
      have hK_lt : (K : ℝ) < (n : ℝ) * (M : ℝ) * (1 / η + 1) + 1 :=
        Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) * (M : ℝ) * (1 / η + 1) by positivity)
      have h1η : 1 / η = 16 * (n : ℝ) ^ 4 * (M : ℝ) / τ := by
        dsimp [η, σ]; field_simp [hn_pos.ne', hM_pos.ne', hτ.ne']; ring
      have hprod : (n : ℝ) * (M : ℝ) * (1 / η + 1) =
          16 * (n : ℝ) ^ 5 * (M : ℝ) ^ 2 / τ + (n : ℝ) * (M : ℝ) := by
        rw [h1η]; ring
      rw [hprod] at hK_lt
      have h2x : 2 * (16 * (n : ℝ) ^ 5 * (M : ℝ) ^ 2 / τ) =
          32 * (n : ℝ) ^ 5 * (M : ℝ) ^ 2 / τ := by ring
      linarith
    have hbPer_le : (bPer : ℝ) ≤
        Real.logb 2 (32 * (n : ℝ) ^ 5 * (M : ℝ) ^ 2 / τ + 2 * (n : ℝ) * (M : ℝ) + 4) + 1 := by
      by_cases hbp0 : bPer = 0
      · rw [hbp0, Nat.cast_zero]
        have harg : (1 : ℝ) ≤
            32 * (n : ℝ) ^ 5 * (M : ℝ) ^ 2 / τ + 2 * (n : ℝ) * (M : ℝ) + 4 := by
          have : (0 : ℝ) ≤ 32 * (n : ℝ) ^ 5 * (M : ℝ) ^ 2 / τ + 2 * (n : ℝ) * (M : ℝ) := by
            positivity
          linarith
        linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) harg]
      · have hlt : 2 ^ (bPer - 1) < 2 * K + 1 := by
          by_contra hge; push Not at hge
          have hle : bPer ≤ bPer - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
          omega
        have hltR : (2 : ℝ) ^ (bPer - 1 : ℕ) < (2 * K + 1 : ℝ) := by exact_mod_cast hlt
        have hlog_lt : ((bPer - 1 : ℕ) : ℝ) < Real.logb 2 (2 * K + 1 : ℝ) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
          exact hltR
        have hlog_mono : Real.logb 2 (2 * K + 1 : ℝ) ≤
            Real.logb 2 (32 * (n : ℝ) ^ 5 * (M : ℝ) ^ 2 / τ + 2 * (n : ℝ) * (M : ℝ) + 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hK_le
        have hcast : ((bPer - 1 : ℕ) : ℝ) = (bPer : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hbp0), Nat.cast_one]
        linarith
    rw [show (b : ℝ) = (m : ℝ) * (bPer : ℝ) by exact_mod_cast rfl]
    exact mul_le_mul_of_nonneg_left hbPer_le (Nat.cast_nonneg m)
  · let E : Set ((Fin n → ℤ) × (Fin n → ℤ)) := {ab |
      let x : Fin n → ℝ := fun j ↦ (ab.1 j : ℝ) - (ab.2 j : ℝ)
      let xhat := P.run ab.1 ab.2
      ¬ (IsKSparse k xhat ∧
         lpNorm p (x - xhat) ≤ (1 + c) ^ (1 / p) * (lpNorm p (tailVec k x) + τ) + τ)}
    have hE_eq : (ν.toOuterMeasure E).toReal =
        ∑ ab ∈ suppBox, (ν ab).toReal * E.indicator (fun _ ↦ (1 : ℝ)) ab := by
      rw [PMF.toOuterMeasure_apply,
        tsum_eq_sum (s := suppBox) fun ab hab ↦ by
          by_cases h : ab ∈ E
          · simp only [Set.indicator_of_mem h]
            by_contra hne
            exact hab (hsupp_sub ab (by simpa [PMF.mem_support_iff] using hne))
          · simp [h],
        ENNReal.toReal_sum (fun ab _ ↦ by
          by_cases h : ab ∈ E
          · simpa [h] using PMF.apply_ne_top ν ab
          · simp [h])]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      by_cases h : ab ∈ E <;> simp [h]
    rw [hE_eq]
    refine le_trans ?_ hg₀
    refine Finset.sum_le_sum fun ab hab ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rcases Finset.mem_product.mp hab with ⟨ha1, hb1⟩
    have haM : ∀ j, |ab.1 j| ≤ (M : ℤ) := fun j ↦
      abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha1 j))
    have hPrun : P.run ab.1 ab.2 =
        Dec' (g₀ + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab))) := by
      rw [OneWayProtocol.run_eq]; dsimp only [P]
      rw [hroundtrip ab.1 haM]
      congr 1; ext i
      simp [U', Matrix.mulVec, dotProduct, diffVec, mul_sub, Finset.mul_sum,
        Finset.sum_sub_distrib, mul_assoc]
    have hiff : ab ∈ E ↔
        g₀ + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈ BadY (diffVec ab) := by
      simp [E, BadY, hPrun, diffVec]
    by_cases h : ab ∈ E
    · have hmem : g₀ ∈ {g : EuclideanSpace ℝ (Fin r) |
          g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈ BadY (diffVec ab)} := hiff.mp h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hmem]; rfl
    · have hnot : g₀ ∉ {g : EuclideanSpace ℝ (Fin r) |
          g + U'.toEuclideanLin (WithLp.toLp 2 (diffVec ab)) ∈ BadY (diffVec ab)} := mt hiff.mpr h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hnot]

/-! ### Theorem 4.11: Linear Measurement Lower Bound for `ℓ_p` Sparse Recovery -/

/-- **Theorem 4.11 (`arXiv:2408.08494`, `main.tex:781–783`)**:
Any `m`-measurement randomized linear `ℓ_p` sparse recovery scheme (`p > 2`, `c ≥ 0`) achieving
per-vector failure probability `δ₀` with `δ := δ₀ + 1 / n < 1 / 3` requires
`m ≥ Ω_{p,c,δ₀}(k^{2/p} n^{1 - 2/p} / log n)` measurements. -/
theorem thm_lp_sparse_recovery_measurement_lb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n k : ℕ} {p c δ₀ : ℝ}
    (hp : 2 < p) (hc : 0 ≤ c) (hδ₀ : 0 ≤ δ₀) (hδ : δ₀ + 1 / (n : ℝ) < 1 / 3)
    (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (Φ : Ω → Matrix (Fin m) (Fin n) ℝ) (hΦ : Measurable Φ)
    (Dec : Ω → (Fin m → ℝ) → (Fin n → ℝ)) (hDec : Measurable (Function.uncurry Dec))
    (hrec : ∀ x : Fin n → ℝ,
      μ.real {ω | ¬ LpSparseRecoveryRel n k p c x (Dec ω (Φ ω *ᵥ x))} ≤ δ₀) :
    let δ := δ₀ + 1 / (n : ℝ)
    ((1 - 3 * δ) ^ 3 /
        (204800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p) *
          (8 * Real.logb 2 (n : ℝ) + Real.logb 2 (1 + c) + 25))) *
      ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)) ≤ (m : ℝ) := by
  classical
  intro δ
  have hn2 : 2 ≤ n := by omega
  have hp0 : 0 < p := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hlogc_nn : 0 ≤ Real.logb 2 (1 + c) := Real.logb_nonneg (by norm_num) (by linarith)
  have h4c_ge1 : (1 : ℝ) ≤ 4 * (1 + c) := by linarith
  have h4c2p_ge1 : (1 : ℝ) ≤ (4 * (1 + c)) ^ (2 / p) := Real.one_le_rpow h4c_ge1 (by positivity)
  have hdenom_pos : 0 < 8 * Real.logb 2 (n : ℝ) + Real.logb 2 (1 + c) + 25 := by linarith
  by_cases hmn : m < n
  · let q : ℕ := n / k
    have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hq1 : 1 ≤ q := by omega
    have hq_le : k * q ≤ n := Nat.mul_div_le n k
    have hnkq : n ≤ 2 * (k * q) := by
      have hlt : n < k * (q + 1) := by
        have h1 := Nat.lt_div_mul_add (a := n) (b := k) (by omega)
        dsimp [q]; nlinarith
      nlinarith
    let S₀ : ℝ := 8 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p)
    have hnk_ge2 : (2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; exact_mod_cast hkn
    have hinner_ge1 : (1 : ℝ) ≤ 4 * (1 + c) * ((n : ℝ) / (k : ℝ)) := by nlinarith
    have hS₀_ge8 : 8 ≤ S₀ := by
      have h1 : (1 : ℝ) ≤ (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p) :=
        Real.one_le_rpow hinner_ge1 (by positivity)
      dsimp [S₀]; linarith
    let s : ℕ := ⌈S₀⌉₊
    have hs8 : 8 ≤ s := by
      have h : (8 : ℝ) ≤ (s : ℝ) := hS₀_ge8.trans (Nat.le_ceil S₀)
      exact_mod_cast h
    have hs4 : 4 ≤ s := by omega
    have hs2 : 2 ≤ s := by omega
    have hs1 : 1 ≤ s := by omega
    have hs_le : (s : ℝ) ≤ (9 / 8 : ℝ) * S₀ := by
      have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S₀); linarith
    have hδ_pos : 0 ≤ δ := by dsimp [δ]; positivity
    have hη_pos : 0 < 2 * (1 - δ) * (3 / 4 : ℝ) - 1 := by linarith
    let η_gap : ℝ := 2 * (1 - δ) * (3 / 4 : ℝ) - 1
    let α : ℝ := η_gap / 2
    have hα0 : 0 ≤ α := by dsimp [α, η_gap]; linarith
    have hα1 : α ≤ 1 := by dsimp [α, η_gap]; linarith
    let νBox : PMF ((Fin k → Fin q → Fin (s + 1)) × (Fin k → Fin q → Fin (s + 1))) :=
      (PMF.pi fun _ : Fin k ↦ owSingleJoint hq1 hs1 α hα0 hα1).map
        fun q' ↦ ((fun r ↦ (q' r).2), (fun r ↦ owBobVec s (q' r).1))
    let embedPair : ((Fin k → Fin q → Fin (s + 1)) × (Fin k → Fin q → Fin (s + 1))) →
        ((Fin n → ℤ) × (Fin n → ℤ)) :=
      fun xy ↦ (concatBlocks (n := n) (multiBoxToInt xy.1),
        concatBlocks (n := n) (multiBoxToInt xy.2))
    let νVec : PMF ((Fin n → ℤ) × (Fin n → ℤ)) := νBox.map embedPair
    have hνVec_supp : ∀ ab ∈ νVec.support,
        (∀ j, |ab.1 j| ≤ (s : ℤ)) ∧ (∀ j, |ab.2 j| ≤ (s : ℤ)) := by
      intro ab hab
      rw [PMF.mem_support_map_iff] at hab; obtain ⟨xy, _, rfl⟩ := hab
      refine ⟨concatBlocks_abs_le _ fun r j ↦ ?_,
        concatBlocks_abs_le _ fun r j ↦ ?_⟩
      · rw [multiBoxToInt_apply]
        have h := boxToInt_mem_boxDomain (xy.1 r) j; rw [abs_le]; constructor <;> omega
      · rw [multiBoxToInt_apply]
        have h := boxToInt_mem_boxDomain (xy.2 r) j; rw [abs_le]; constructor <;> omega
    obtain ⟨b, P, hb_le, herr_P⟩ := lem_bit_lb_to_measurement_lb hn2 hmn hp hc hδ₀
      (τ := 1 / 100) (by norm_num) Φ hΦ Dec hDec hrec hs1 νVec hνVec_supp
    let PBox : OneWayProtocol b (Fin k → Fin q → Fin (s + 1)) (Fin k → Fin q → Fin (s + 1))
        (Fin k → Bool) :=
      { msg := fun a ↦ P.msg (concatBlocks (n := n) (multiBoxToInt a))
        dec := fun msg bvec ↦
          decodeGapInfFromRecovery k q s hq_le
            (P.dec msg (concatBlocks (n := n) (multiBoxToInt bvec))) }
    have hdist_PBox :
        (νBox.toOuterMeasure {xy | ¬ MultiGapInfinityUniqueRel k q s (3 / 4)
          (multiBoxToInt xy.1) (multiBoxToInt xy.2) (PBox.run xy.1 xy.2)}).toReal ≤ δ := by
      refine le_trans ?_ herr_P
      dsimp only [νVec]
      rw [PMF.toOuterMeasure_map_apply (p := νBox) (f := embedPair)]
      refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [← (νBox.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)]
          exact νBox.toOuterMeasure.mono (Set.subset_univ _)))
        (PMF.toOuterMeasure_mono νBox fun xy ⟨hxy, _⟩ ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hxy ⊢
      intro ⟨_, hnorm⟩; apply hxy; intro hvalid
      let x : Fin n → ℝ := fun j ↦
        (concatBlocks (n := n) (multiBoxToInt xy.1) j : ℝ) -
          (concatBlocks (n := n) (multiBoxToInt xy.2) j : ℝ)
      let xhat := P.run (concatBlocks (n := n) (multiBoxToInt xy.1))
        (concatBlocks (n := n) (multiBoxToInt xy.2))
      have htail_n : lpNormPow p (tailVec k x) ≤ (n : ℝ) :=
        lpNormPow_tailVec_concatBlocks_le (n := n) hp0 _ _ hvalid
      have htail_norm : lpNorm p (tailVec k x) ≤ (n : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow (lpNormPow_nonneg p _) htail_n (by positivity)
      have hn1p : (1 : ℝ) ≤ (n : ℝ) ^ (1 / p) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
      have h1c_ge1 : (1 : ℝ) ≤ (1 + c) ^ (1 / p) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have hnorm_2 : lpNorm p (x - xhat) ≤ 2 * (1 + c) ^ (1 / p) * (n : ℝ) ^ (1 / p) := by
        have h1 : lpNorm p (x - xhat) ≤
            (1 + c) ^ (1 / p) * ((n : ℝ) ^ (1 / p) + 1 / 100) + 1 / 100 :=
          hnorm.trans (by gcongr)
        nlinarith
      have hrec_B : lpNormPow p (x - xhat) ≤ (2 : ℝ) ^ p * (1 + c) * (n : ℝ) := by
        rw [← lpNorm_rpow hp0.ne']
        calc lpNorm p (x - xhat) ^ p
            ≤ (2 * (1 + c) ^ (1 / p) * (n : ℝ) ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow (lpNorm_nonneg p _) hnorm_2 hp0.le
          _ = (2 : ℝ) ^ p * ((1 + c) ^ (1 / p)) ^ p * ((n : ℝ) ^ (1 / p)) ^ p := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]
          _ = (2 : ℝ) ^ p * (1 + c) * (n : ℝ) := by
              rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul hn_pos.le,
                one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
      have h4B : 4 * ((2 : ℝ) ^ p * (1 + c) * (n : ℝ)) ≤ (k : ℝ) * ((s : ℝ) / 4) ^ p := by
        have hs_ge : S₀ / 4 ≤ (s : ℝ) / 4 := by linarith [Nat.le_ceil S₀]
        have hpow : (S₀ / 4) ^ p ≤ ((s : ℝ) / 4) ^ p :=
          Real.rpow_le_rpow (by dsimp [S₀]; positivity) hs_ge hp0.le
        have hS₀_pow : (S₀ / 4) ^ p = (2 : ℝ) ^ p * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) := by
          dsimp [S₀]
          rw [show 8 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p) / 4 =
              2 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p) by ring,
            Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
        rw [hS₀_pow] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow hk_pos.le
        have hsimp : (k : ℝ) * ((2 : ℝ) ^ p * (4 * (1 + c) * ((n : ℝ) / (k : ℝ)))) =
            4 * ((2 : ℝ) ^ p * (1 + c) * (n : ℝ)) := by
          field_simp [hk_pos.ne']
        linarith
      exact multiGapInfinityUniqueRel_decode_of_lpNormPow_le hk hs4 hq_le hp0 h4B _ _ xhat
        hrec_B hvalid
    have hlb_b := det_multi_gap_infinity_oneWay_lb hk hq1 hs2 (γ := 3 / 4) (δ := δ)
      (by norm_num) (by norm_num) hδ_pos hη_pos PBox hdist_PBox
    have hs_sq_le : (s : ℝ) ^ 2 ≤
        81 * (4 * (1 + c)) ^ (2 / p) * ((n : ℝ) / (k : ℝ)) ^ (2 / p) := by
      have h1 : (s : ℝ) ≤ 9 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p) := by
        dsimp [S₀] at hs_le; linarith
      calc (s : ℝ) ^ 2
          ≤ (9 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg s) h1 2
        _ = 81 * ((4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p)) ^ (2 : ℝ) := by
            rw [mul_pow, Real.rpow_two]; norm_num
        _ = 81 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (2 / p) := by
            rw [← Real.rpow_mul (by positivity)]; congr 2; ring
        _ = 81 * (4 * (1 + c)) ^ (2 / p) * ((n : ℝ) / (k : ℝ)) ^ (2 / p) := by
            rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    have hs_sq_coarse : (s : ℝ) ^ 2 ≤ 324 * (1 + c) * (n : ℝ) := by
      have hnk_le : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) :=
        div_le_self hn_pos.le (by exact_mod_cast hk)
      have hbase_ge1 : (1 : ℝ) ≤ 4 * (1 + c) * (n : ℝ) := by nlinarith
      have h2p_le1 : 2 / p ≤ 1 := (div_le_one hp0).mpr hp.le
      calc (s : ℝ) ^ 2
          ≤ 81 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (2 / p) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]; exact hs_sq_le
        _ ≤ 81 * (4 * (1 + c) * (n : ℝ)) ^ (2 / p) := by gcongr
        _ ≤ 81 * (4 * (1 + c) * (n : ℝ)) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase_ge1 h2p_le1)
              (by norm_num)
        _ = 324 * (1 + c) * (n : ℝ) := by rw [Real.rpow_one]; ring
    have hlog_ub :
        Real.logb 2 (32 * (n : ℝ) ^ 5 * (s : ℝ) ^ 2 / (1 / 100 : ℝ) +
          2 * (n : ℝ) * (s : ℝ) + 4) + 1 ≤
          8 * Real.logb 2 (n : ℝ) + Real.logb 2 (1 + c) + 25 := by
      have harg_le : 32 * (n : ℝ) ^ 5 * (s : ℝ) ^ 2 / (1 / 100 : ℝ) +
          2 * (n : ℝ) * (s : ℝ) + 4 ≤ (2 : ℝ) ^ (24 : ℕ) * (1 + c) * (n : ℝ) ^ (8 : ℕ) := by
        have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hs_le_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
        have hn_le_n5 : (n : ℝ) ≤ (n : ℝ) ^ 5 := by
          simpa using pow_le_pow_right₀ hn1R (show 1 ≤ 5 by decide)
        have hn5_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hn1R
        have hs2_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ hs1R
        have hns : (n : ℝ) * (s : ℝ) ≤ (n : ℝ) ^ 5 * (s : ℝ) ^ 2 :=
          mul_le_mul hn_le_n5 hs_le_sq (by positivity) (by positivity)
        have h1ns : (1 : ℝ) ≤ (n : ℝ) ^ 5 * (s : ℝ) ^ 2 :=
          one_le_mul_of_one_le_of_one_le hn5_ge1 hs2_ge1
        have h1 : 32 * (n : ℝ) ^ 5 * (s : ℝ) ^ 2 / (1 / 100 : ℝ) + 2 * (n : ℝ) * (s : ℝ) + 4 ≤
            3206 * (n : ℝ) ^ 5 * (s : ℝ) ^ 2 := by linarith
        have hpow6 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ hn1R (by decide)
        have hnum : (1038744 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) := by norm_num
        calc 32 * (n : ℝ) ^ 5 * (s : ℝ) ^ 2 / (1 / 100 : ℝ) + 2 * (n : ℝ) * (s : ℝ) + 4
            ≤ 3206 * (n : ℝ) ^ 5 * (s : ℝ) ^ 2 := h1
          _ ≤ 3206 * (n : ℝ) ^ 5 * (324 * (1 + c) * (n : ℝ)) := by gcongr
          _ = 1038744 * (1 + c) * (n : ℝ) ^ 6 := by ring
          _ ≤ (2 : ℝ) ^ (24 : ℕ) * (1 + c) * (n : ℝ) ^ (8 : ℕ) := by gcongr
      have harg_pos : 0 < 32 * (n : ℝ) ^ 5 * (s : ℝ) ^ 2 / (1 / 100 : ℝ) +
          2 * (n : ℝ) * (s : ℝ) + 4 := by
        have hnn : (0 : ℝ) ≤ 32 * (n : ℝ) ^ 5 * (s : ℝ) ^ 2 / (1 / 100 : ℝ) +
            2 * (n : ℝ) * (s : ℝ) := by positivity
        linarith only [hnn]
      have hlog_step := Real.logb_le_logb_of_le (b := 2) (by norm_num) harg_pos harg_le
      have hlog_rhs : Real.logb 2 ((2 : ℝ) ^ (24 : ℕ) * (1 + c) * (n : ℝ) ^ (8 : ℕ)) =
          24 + Real.logb 2 (1 + c) + 8 * Real.logb 2 (n : ℝ) := by
        have h1c_ne : (1 + c : ℝ) ≠ 0 := by linarith
        have h2p_ne : ((2 : ℝ) ^ (24 : ℕ)) ≠ 0 := by positivity
        have hnp_ne : ((n : ℝ) ^ (8 : ℕ)) ≠ 0 := by positivity
        rw [Real.logb_mul (mul_ne_zero h2p_ne h1c_ne) hnp_ne,
          Real.logb_mul h2p_ne h1c_ne,
          Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        push_cast; ring
      rw [hlog_rhs] at hlog_step
      linarith only [hlog_step]
    have hb_ub : (b : ℝ) ≤ (m : ℝ) * (8 * Real.logb 2 (n : ℝ) + Real.logb 2 (1 + c) + 25) :=
      hb_le.trans (mul_le_mul_of_nonneg_left hlog_ub (Nat.cast_nonneg m))
    have hkq_ge : (n : ℝ) / 2 ≤ ((k * q : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((k * q : ℕ) : ℝ) := by exact_mod_cast hnkq
      linarith
    have h4c_pos : (0 : ℝ) < 4 * (1 + c) := by linarith
    have hfrac_ge :
        (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) / (800 * (4 * (1 + c)) ^ (2 / p)) ≤
          ((k * q : ℕ) : ℝ) / (s : ℝ) ^ 2 := by
      have hdiv_rpow : ((n : ℝ) / (k : ℝ)) ^ (2 / p) = (n : ℝ) ^ (2 / p) / (k : ℝ) ^ (2 / p) :=
        Real.div_rpow hn_pos.le hk_pos.le (2 / p)
      have hnpow : (n : ℝ) ^ (1 - 2 / p) * (n : ℝ) ^ (2 / p) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) * (s : ℝ) ^ 2
          ≤ (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
              (81 * (4 * (1 + c)) ^ (2 / p) * ((n : ℝ) / (k : ℝ)) ^ (2 / p)) :=
            mul_le_mul_of_nonneg_left hs_sq_le (by positivity)
        _ = 81 * (4 * (1 + c)) ^ (2 / p) * (n : ℝ) := by
            rw [hdiv_rpow]
            have hk2p : (k : ℝ) ^ (2 / p) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
            calc (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
                  (81 * (4 * (1 + c)) ^ (2 / p) * ((n : ℝ) ^ (2 / p) / (k : ℝ) ^ (2 / p)))
                = 81 * (4 * (1 + c)) ^ (2 / p) *
                    ((n : ℝ) ^ (1 - 2 / p) * (n : ℝ) ^ (2 / p)) *
                    ((k : ℝ) ^ (2 / p) / (k : ℝ) ^ (2 / p)) := by ring
              _ = 81 * (4 * (1 + c)) ^ (2 / p) * (n : ℝ) := by
                  rw [hnpow, div_self hk2p, mul_one]
        _ ≤ ((k * q : ℕ) : ℝ) * (800 * (4 * (1 + c)) ^ (2 / p)) := by
            nlinarith only [hkq_ge, hn_pos, Real.rpow_pos_of_pos h4c_pos (2 / p)]
    have heta : 2 * (1 - δ) * (3 / 4 : ℝ) - 1 = (1 - 3 * δ) / 2 := by ring
    rw [heta] at hlb_b
    have hpre_nn : 0 ≤ ((1 - 3 * δ) / 2) ^ 3 / (32 * Real.log 2) := by
      have : 0 ≤ (1 - 3 * δ) / 2 := by linarith only [hδ]
      positivity
    have hb_ge :
        ((1 - 3 * δ) ^ 3 / (204800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p))) *
          ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)) ≤ (b : ℝ) := by
      calc ((1 - 3 * δ) ^ 3 / (204800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p))) *
            ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p))
          = (((1 - 3 * δ) / 2) ^ 3 / (32 * Real.log 2)) *
              ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) /
                (800 * (4 * (1 + c)) ^ (2 / p))) := by
            have h4c2p : (4 * (1 + c)) ^ (2 / p) ≠ 0 := (Real.rpow_pos_of_pos h4c_pos _).ne'
            field_simp [hlog_pos.ne', h4c2p]; ring
        _ ≤ (((1 - 3 * δ) / 2) ^ 3 / (32 * Real.log 2)) * (((k * q : ℕ) : ℝ) / (s : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hfrac_ge hpre_nn
        _ ≤ (b : ℝ) := hlb_b
    have hcomb := hb_ge.trans hb_ub
    have hrew : ((1 - 3 * δ) ^ 3 /
          (204800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p) *
            (8 * Real.logb 2 (n : ℝ) + Real.logb 2 (1 + c) + 25))) *
          ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)) =
        (((1 - 3 * δ) ^ 3 / (204800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p))) *
          ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p))) /
          (8 * Real.logb 2 (n : ℝ) + Real.logb 2 (1 + c) + 25) := by
      rw [div_mul_eq_div_div, div_mul_eq_mul_div]
    rw [hrew]
    exact (div_le_iff₀ hdenom_pos).mpr hcomb
  · have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (not_lt.mp hmn)
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
    have hprod_le : (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) ≤ (n : ℝ) := by
      calc (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)
          ≤ (n : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) := by gcongr
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    have hpref_le1 :
        (1 - 3 * δ) ^ 3 /
          (204800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p) *
            (8 * Real.logb 2 (n : ℝ) + Real.logb 2 (1 + c) + 25)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hnum_le1 : (1 - 3 * δ) ^ 3 ≤ 1 := by
        have h1 : 0 ≤ 1 - 3 * δ := by linarith only [hδ]
        have h2 : 1 - 3 * δ ≤ 1 := by
          have hpos : 0 < 1 / (n : ℝ) := div_pos zero_lt_one hn_pos
          dsimp [δ]; linarith only [hδ₀, hpos]
        have hsq : (1 - 3 * δ) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
        nlinarith only [h1, h2, hsq]
      have hden_ge1 : (1 : ℝ) ≤ 204800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p) *
          (8 * Real.logb 2 (n : ℝ) + Real.logb 2 (1 + c) + 25) := by
        have h1 : (1 : ℝ) ≤ 204800 * Real.log 2 := by linarith only [hlog_ge]
        have h2 : (1 : ℝ) ≤ 204800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p) :=
          one_le_mul_of_one_le_of_one_le h1 h4c2p_ge1
        have h3 : (1 : ℝ) ≤ 8 * Real.logb 2 (n : ℝ) + Real.logb 2 (1 + c) + 25 := by
          linarith only [hlogn_nn, hlogc_nn]
        exact one_le_mul_of_one_le_of_one_le h2 h3
      exact hnum_le1.trans hden_ge1
    calc ((1 - 3 * δ) ^ 3 /
            (204800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p) *
              (8 * Real.logb 2 (n : ℝ) + Real.logb 2 (1 + c) + 25))) *
          ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p))
        ≤ 1 * (n : ℝ) := mul_le_mul hpref_le1 hprod_le (by positivity) zero_le_one
      _ ≤ (m : ℝ) := by linarith

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses (§4.2) -/

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 4.7**
(`thm_gap_infinity_lb` and `thm_gap_infinity_lb_nine_tenths`) at `n = 4, s = 2, d = 9`. -/
theorem thm_gap_infinity_lb_witness :
    ∃ (pCoin : PublicCoin (Fin 4 → ℤ) (Fin 4 → ℤ) Bool),
      pCoin.Solves (1 / 10) (GapInfinityRel 2) (boxDomain 4 2) (boxDomain 4 2) ∧
      pCoin.Solves (1 / 10) (GapInfinityUniqueRel 2) (boxDomain 4 2) (boxDomain 4 2) ∧
      pCoin.depth ≤ 9 := by
  classical
  have hcard : Fintype.card (Fin 4 → Fin 3) ≤ Fintype.card (BitString 8) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let clamp : (Fin 4 → ℤ) → (Fin 4 → Fin 3) := fun a j ↦
    if h : 0 ≤ a j ∧ a j ≤ 2 then ⟨(a j).toNat, by omega⟩ else ⟨0, by omega⟩
  let p : Protocol (Fin 4 → ℤ) (Fin 4 → ℤ) Bool :=
    Protocol.aliceSend 8 (fun a ↦ e (clamp a)) fun msg ↦
      Protocol.bob (fun b ↦
        let a' := Function.invFun e msg
        decide (∃ j : Fin 4, (2 : ℤ) ≤ |(a' j : ℤ) - b j|))
        (Protocol.output false) (Protocol.output true)
  have hrun_p : ∀ a ∈ boxDomain 4 2, ∀ b : Fin 4 → ℤ,
      p.run a b = decide (∃ j : Fin 4, (2 : ℤ) ≤ |a j - b j|) := fun a ha b ↦ by
    have h1 : p.run a b =
        decide (∃ j : Fin 4, (2 : ℤ) ≤ |(Function.invFun e (e (clamp a)) j : ℤ) - b j|) := by
      dsimp [p]
      rw [Protocol.run_aliceSend, Protocol.run_bob]
      cases decide (∃ j : Fin 4, (2 : ℤ) ≤ |(Function.invFun e (e (clamp a)) j : ℤ) - b j|) <;> rfl
    rw [h1, Function.leftInverse_invFun e.injective]
    have hclamp : ∀ j : Fin 4, ((clamp a j : Fin 3) : ℤ) = a j := fun j ↦ by
      rcases ha j with ⟨h0, h2⟩
      have h2' : a j ≤ 2 := by exact_mod_cast h2
      dsimp [clamp]; simp only [h0, h2', and_self, ↓reduceDIte]; omega
    simp_rw [hclamp]
  refine ⟨PMF.pure p, ?_, ?_, ?_⟩
  · intro a ha b _
    have hrel : GapInfinityRel 2 a b (p.run a b) := by
      rw [hrun_p a ha b]; refine ⟨fun h0 ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · rw [decide_eq_false_iff_not]; push Not; intro j; have := h0 j; omega
      · exact decide_eq_true ⟨j, hj⟩
    unfold PublicCoin.errorProb Probability.PMF.errorProb
    simp [PMF.toOuterMeasure_pure_apply, hrel]
  · intro a ha b _
    have hrel : GapInfinityUniqueRel 2 a b (p.run a b) := by
      rw [hrun_p a ha b]; refine ⟨fun h0 ↦ ?_, fun ⟨j, hj, _⟩ ↦ ?_⟩
      · rw [decide_eq_false_iff_not]; push Not; intro j; have := h0 j; omega
      · exact decide_eq_true ⟨j, hj⟩
    unfold PublicCoin.errorProb Probability.PMF.errorProb
    simp [PMF.toOuterMeasure_pure_apply, hrel]
  · rw [PublicCoin.depth_le_iff]; intro p' hp'
    rw [PMF.mem_support_pure_iff] at hp'; subst hp'
    have hdep : p.depth ≤ 9 := by
      dsimp [p]; exact Protocol.depth_aliceSend_le (d := 1) fun _ ↦ by simp [Protocol.depth]
    exact_mod_cast hdep

/-- Unconditional non-degenerate joint-hypothesis witness for **Corollary 4.8**
(`cor_multi_gap_infinity_lb`) at `t = 2, n = 4, s = 2, γ = 1, δ = 1 / 10, d = 18`. -/
theorem cor_multi_gap_infinity_lb_witness :
    ∃ (pCoin : PublicCoin (Fin 2 → Fin 4 → ℤ) (Fin 2 → Fin 4 → ℤ) (Fin 2 → Bool)),
      pCoin.Solves (1 / 10) (MultiGapInfinityUniqueRel 2 4 2 1)
        (multiBoxDomain 2 4 2) (multiBoxDomain 2 4 2) ∧
      pCoin.depth ≤ 18 := by
  classical
  have hcard : Fintype.card (Fin 2 → Fin 4 → Fin 3) ≤ Fintype.card (BitString 16) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let clamp : (Fin 2 → Fin 4 → ℤ) → (Fin 2 → Fin 4 → Fin 3) := fun a r j ↦
    if h : 0 ≤ a r j ∧ a r j ≤ 2 then ⟨(a r j).toNat, by omega⟩ else ⟨0, by omega⟩
  let p : Protocol (Fin 2 → Fin 4 → ℤ) (Fin 2 → Fin 4 → ℤ) (Fin 2 → Bool) :=
    Protocol.aliceSend 16 (fun a ↦ e (clamp a)) fun msg ↦
      Protocol.bobSend 2 (fun b r ↦
        let a' := Function.invFun e msg
        decide (∃ j : Fin 4, (2 : ℤ) ≤ |(a' r j : ℤ) - b r j|))
        Protocol.output
  refine ⟨PMF.pure p, ?_, ?_⟩
  · intro a ha b _
    have hrun : p.run a b = fun r ↦ decide (∃ j : Fin 4, (2 : ℤ) ≤ |a r j - b r j|) := by
      dsimp [p]
      rw [Protocol.run_aliceSend, Protocol.run_bobSend, Protocol.run_output,
        Function.leftInverse_invFun e.injective]
      funext r
      have hclamp : ∀ j : Fin 4, ((clamp a r j : Fin 3) : ℤ) = a r j := fun j ↦ by
        rcases ha r j with ⟨h0, h2⟩
        have h2' : a r j ≤ 2 := by exact_mod_cast h2
        dsimp [clamp]; simp only [h0, h2', and_self, ↓reduceDIte]; omega
      simp_rw [hclamp]
    have hrel : MultiGapInfinityUniqueRel 2 4 2 1 a b (p.run a b) := by
      intro _; rw [hrun]
      have hall : (Finset.univ.filter fun r : Fin 2 ↦
          GapInfinityUniqueRel 2 (a r) (b r)
            (decide (∃ j : Fin 4, (2 : ℤ) ≤ |a r j - b r j|))) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨fun h0 ↦ ?_, fun ⟨j, hj, _⟩ ↦ decide_eq_true ⟨j, hj⟩⟩
        rw [decide_eq_false_iff_not]; push Not; intro j; have := h0 j; omega
      simp [hall]
    unfold PublicCoin.errorProb Probability.PMF.errorProb
    simp [PMF.toOuterMeasure_pure_apply, hrel]
  · rw [PublicCoin.depth_le_iff]; intro p' hp'
    rw [PMF.mem_support_pure_iff] at hp'; subst hp'
    have hdep : p.depth ≤ 18 := by
      dsimp [p]
      exact Protocol.depth_aliceSend_le (d := 2) fun _ ↦
        Protocol.depth_bobSend_le (d := 0) fun _ ↦ by simp [Protocol.depth]
    exact_mod_cast hdep

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 4.9**
(`thm_lp_sparse_recovery_bit_lb`) at `p = 3, n = 4, k = 2, c = 1 / 10, δ = 1 / 10`. -/
theorem thm_lp_sparse_recovery_bit_lb_witness :
    let M : ℕ := ⌈4 * (4 * (1 + (1 / 10 : ℝ)) * ((4 : ℝ) / (2 : ℝ))) ^ (1 / (3 : ℝ))⌉₊
    ∃ (b : ℕ) (μ : Cslib.Streaming.Randomized (Fin 4 → ℤ) (Fin 4 × ℤ) (Fin 4 → ℝ)),
      μ.Solves (1 / 10) (fun s xhat ↦
        BoundedStream M s → LpSparseRecoveryRel 4 2 3 (1 / 10) (streamVec s) xhat) (2 * 4) ∧
      μ.SpaceLE 4 b := by
  classical
  intro M
  let L : ℤ := 8 * (M : ℤ)
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-L) L
  let b : ℕ := Nat.clog 2 box.card
  let A : Cslib.Streaming.Algorithm (Fin 4 → ℤ) (Fin 4 × ℤ) (Fin 4 → ℝ) :=
    { init := 0
      update := fun q u ↦
        let q' := Function.update q u.1 (q u.1 + u.2)
        if q' ∈ box then q' else q
      output := fun q ↦
        let x : Fin 4 → ℝ := fun i ↦ (q i : ℝ)
        restrictFinset x (topKSet 2 x) }
  have hreach : A.reachable 4 ⊆ (box : Set (Fin 4 → ℤ)) := by
    rintro _ ⟨s, _, rfl⟩
    have hinv : ∀ (q : Fin 4 → ℤ) (t : List (Fin 4 × ℤ)), q ∈ box → A.stateFrom q t ∈ box := by
      intro q t hq
      induction t generalizing q with
      | nil => exact hq
      | cons u t ih =>
        dsimp [Algorithm.stateFrom, A]
        split_ifs with hmem
        · exact ih _ hmem
        · exact ih _ hq
    exact Finset.mem_coe.mpr (hinv 0 s (Fintype.mem_piFinset.mpr fun _ ↦
      Finset.mem_Icc.mpr (by dsimp [L]; omega)))
  have htrack : ∀ (s : List (Fin 4 × ℤ)), s.length ≤ 8 → BoundedStream M s →
      ∀ i : Fin 4, ((A.state s i : ℤ) : ℝ) = streamVec s i := by
    have haux : ∀ (t : List (Fin 4 × ℤ)) (q : Fin 4 → ℤ),
        (∀ i, |q i| + (t.length : ℤ) * (M : ℤ) ≤ L) → BoundedStream M t →
        ∀ i, ((A.stateFrom q t i : ℤ) : ℝ) = (q i : ℝ) + streamVec t i := by
      intro t
      induction t with
      | nil => intro q _ _ i; simp [Algorithm.stateFrom, streamVec_apply]
      | cons u t ih =>
        intro q hq hbdd i
        have huM : |u.2| ≤ (M : ℤ) := hbdd u (List.mem_cons_self ..)
        have hq'_mem : Function.update q u.1 (q u.1 + u.2) ∈ box := by
          refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (abs_le.mp ?_)
          have hj := hq j; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hj
          by_cases hju : j = u.1
          · subst hju; simp only [Function.update_self]
            have htri := abs_add_le (q u.1) u.2
            have htM : (0 : ℤ) ≤ (t.length : ℤ) * (M : ℤ) := by positivity
            linarith
          · simp only [Function.update_of_ne hju]
            have : (0 : ℤ) ≤ ((t.length : ℤ) + 1) * (M : ℤ) := by positivity
            linarith
        have hstep : A.update q u = Function.update q u.1 (q u.1 + u.2) := by
          dsimp [A]; simp [hq'_mem]
        rw [Algorithm.stateFrom_cons, hstep,
          ih _ (fun j ↦ ?_) (fun v hv ↦ hbdd v (List.mem_cons_of_mem _ hv)) i]
        · simp only [streamVec_apply, List.map_cons, List.sum_cons]
          by_cases hiu : u.1 = i
          · subst hiu; simp only [Function.update_self, ↓reduceIte, Int.cast_add]; ring
          · simp only [Function.update_of_ne (Ne.symm hiu), hiu, ↓reduceIte, zero_add]
        · have hj := hq j; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hj
          by_cases hju : j = u.1
          · subst hju; simp only [Function.update_self]
            have htri := abs_add_le (q u.1) u.2; linarith
          · simp only [Function.update_of_ne hju]; linarith [abs_nonneg u.2]
    intro s hlen hbdd i
    have h0 := haux s 0 (fun _ ↦ by
      simp only [Pi.zero_apply, abs_zero, zero_add, L]
      have : (s.length : ℤ) ≤ 8 := by exact_mod_cast hlen
      nlinarith [Nat.cast_nonneg (α := ℤ) M]) hbdd i
    simpa [Algorithm.state] using h0
  refine ⟨b, PMF.pure A, ?_, ?_⟩
  · refine (Cslib.Streaming.Randomized.solves_pure A fun s hlen hbdd ↦ ?_).mono
      (by norm_num) le_rfl
    have heq : (fun i : Fin 4 ↦ (A.state s i : ℝ)) = streamVec s := funext (htrack s hlen hbdd)
    have hrun : A.run s = restrictFinset (streamVec s) (topKSet 2 (streamVec s)) := by
      dsimp [Algorithm.run, A]; rw [heq]
    rw [hrun]
    refine ⟨isKSparse_restrictFinset _ ((topKSet_spec 2 _).1.le.trans (Nat.min_le_left 2 4)), ?_⟩
    rw [lpNormPow_sub_restrict_eq_tailVec (by norm_num) (topKSet_spec 2 (streamVec s))]
    linarith [lpNormPow_nonneg (3 : ℝ) (tailVec 2 (streamVec s))]
  · exact Cslib.Streaming.Randomized.spaceLE_pure
      (Cslib.Streaming.Algorithm.spaceLE_of_subset_finset hreach (Nat.le_pow_clog (by norm_num) _))

/-- Deterministic tie-breaking top-`k` sparse approximation (measurable in `y : Fin n → ℝ`). -/
private noncomputable def measurableBestKSparse {n : ℕ} (k : ℕ) (y : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact fun i ↦ if (Finset.univ.filter fun j : Fin n ↦
    |y i| < |y j| ∨ (|y j| = |y i| ∧ j < i)).card < k then y i else 0

private lemma measurable_measurableBestKSparse {n : ℕ} (k : ℕ) :
    Measurable (measurableBestKSparse (n := n) k) := by
  classical
  refine Measurable.of_eval fun i ↦ ?_
  have hS : MeasurableSet {y : Fin n → ℝ | (Finset.univ.filter fun j : Fin n ↦
      |y i| < |y j| ∨ (|y j| = |y i| ∧ j < i)).card < k} := by
    have heq : {y : Fin n → ℝ | (Finset.univ.filter fun j : Fin n ↦
        |y i| < |y j| ∨ (|y j| = |y i| ∧ j < i)).card < k} =
        ⋃ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card < k),
          (⋂ j ∈ S, {y | |y i| < |y j| ∨ (|y j| = |y i| ∧ j < i)}) ∩
          (⋂ j ∈ Sᶜ, {y | ¬ (|y i| < |y j| ∨ (|y j| = |y i| ∧ j < i))}) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
      constructor
      · intro hy
        refine ⟨Finset.univ.filter fun j ↦ |y i| < |y j| ∨ (|y j| = |y i| ∧ j < i), hy,
          fun j hj ↦ (Finset.mem_filter.mp hj).2, fun j hj ↦ ?_⟩
        intro h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · rintro ⟨S, hS, h1, h2⟩
        have hsub : (Finset.univ.filter fun j ↦
            |y i| < |y j| ∨ (|y j| = |y i| ∧ j < i)) = S := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hj ↦ by_contra fun hn ↦ h2 j hn hj, h1 j⟩
        rwa [hsub]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun S _ ↦ MeasurableSet.inter ?_ ?_
    · refine Finset.measurableSet_biInter _ fun j _ ↦ ?_
      have h1 : MeasurableSet {y : Fin n → ℝ | |y i| < |y j|} :=
        measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply i))
          (continuous_abs.measurable.comp (measurable_pi_apply j))
      have h2 : MeasurableSet {y : Fin n → ℝ | |y j| = |y i| ∧ j < i} :=
        (measurableSet_eq_fun (continuous_abs.measurable.comp (measurable_pi_apply j))
          (continuous_abs.measurable.comp (measurable_pi_apply i))).inter
          (MeasurableSet.const _)
      exact h1.union h2
    · refine Finset.measurableSet_biInter _ fun j _ ↦ ?_
      have h1 : MeasurableSet {y : Fin n → ℝ | |y i| < |y j|} :=
        measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply i))
          (continuous_abs.measurable.comp (measurable_pi_apply j))
      have h2 : MeasurableSet {y : Fin n → ℝ | |y j| = |y i| ∧ j < i} :=
        (measurableSet_eq_fun (continuous_abs.measurable.comp (measurable_pi_apply j))
          (continuous_abs.measurable.comp (measurable_pi_apply i))).inter
          (MeasurableSet.const _)
      exact (h1.union h2).compl
  exact Measurable.ite hS (measurable_pi_apply i) measurable_const

private lemma measurableBestKSparse_spec {n : ℕ} (k : ℕ) {p : ℝ} (hp : 0 < p) (y : Fin n → ℝ) :
    IsKSparse k (measurableBestKSparse k y) ∧
    lpNormPow p (y - measurableBestKSparse k y) = lpNormPow p (tailVec k y) := by
  classical
  let ltRel : Fin n → Fin n → Prop := fun j i ↦ |y i| < |y j| ∨ (|y j| = |y i| ∧ j < i)
  have hirr : ∀ i, ¬ ltRel i i := fun i h ↦ by rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have htrans : ∀ a b c, ltRel a b → ltRel b c → ltRel a c := fun a b c h1 h2 ↦ by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩
  have htrich : ∀ a b : Fin n, a ≠ b → ltRel a b ∨ ltRel b a := fun a b hne ↦ by
    rcases lt_trichotomy |y a| |y b| with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Or.inr ⟨h, hlt⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hgt⟩)
    · exact Or.inl (Or.inl h)
  let rankOf : Fin n → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin n ↦ ltRel j i).card
  have hrank_lt : ∀ a b, ltRel a b → rankOf a < rankOf b := fun a b hab ↦ by
    refine Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans j a b (Finset.mem_filter.mp hj).2 hab⟩
    · have ha : a ∈ Finset.univ.filter fun j : Fin n ↦ ltRel j b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      rw [← heq] at ha; exact hirr a (Finset.mem_filter.mp ha).2
  have hrank_inj : Function.Injective rankOf := fun a b heq ↦ by
    by_contra hne
    rcases htrich a b hne with h | h
    · exact (ne_of_lt (hrank_lt a b h)) heq
    · exact (ne_of_gt (hrank_lt b a h)) heq
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ rankOf i < k
  have hI_top : IsTopKSet k y I := by
    refine ⟨?_, fun i hi j hj ↦ ?_⟩
    · have himg : (Finset.univ.image rankOf) = Finset.range n := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr; rw [Finset.mem_image] at hr; obtain ⟨i, _, rfl⟩ := hr
          rw [Finset.mem_range]
          have hsub : (Finset.univ.filter fun j : Fin n ↦ ltRel j i) ⊂ Finset.univ :=
            Finset.ssubset_univ_iff.mpr fun h ↦ by
              have hi_mem : i ∈ Finset.univ.filter fun j : Fin n ↦ ltRel j i := by
                rw [h]; exact Finset.mem_univ i
              exact hirr i (Finset.mem_filter.mp hi_mem).2
          simpa using Finset.card_lt_card hsub
        · rw [Finset.card_range, Finset.card_image_of_injective _ hrank_inj, Finset.card_univ,
            Fintype.card_fin]
      have hI_img : I.image rankOf = Finset.range (min k n) := by
        ext r; simp only [Finset.mem_image, I, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, lt_min_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          refine ⟨hi, ?_⟩
          have : rankOf i ∈ Finset.range n :=
            himg ▸ Finset.mem_image_of_mem rankOf (Finset.mem_univ i)
          exact Finset.mem_range.mp this
        · rintro ⟨hrk, hrn⟩
          have : r ∈ Finset.univ.image rankOf := himg.symm ▸ Finset.mem_range.mpr hrn
          rw [Finset.mem_image] at this; obtain ⟨i, _, rfl⟩ := this
          exact ⟨i, hrk, rfl⟩
      rw [← Finset.card_image_of_injective I hrank_inj, hI_img, Finset.card_range]
    · have hi' : rankOf i < k := (Finset.mem_filter.mp hi).2
      have hj' : k ≤ rankOf j := not_lt.mp (by simpa [I] using hj)
      have hne : i ≠ j := fun h ↦ by subst h; omega
      rcases htrich i j hne with h | h
      · rcases h with h | ⟨e, _⟩
        · exact h.le
        · exact e.ge
      · exact absurd (hrank_lt j i h) (by omega)
  have heq : measurableBestKSparse k y = restrictFinset y I := by
    funext i; rw [restrictFinset_apply]; dsimp only [measurableBestKSparse, I, rankOf, ltRel]
    by_cases h : (Finset.univ.filter fun j : Fin n ↦
        |y i| < |y j| ∨ (|y j| = |y i| ∧ j < i)).card < k <;> simp [h]
  rw [heq]
  exact ⟨isKSparse_restrictFinset y (hI_top.1.le.trans (Nat.min_le_left k n)),
    lpNormPow_sub_restrict_eq_tailVec hp hI_top⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 4.11**
(`thm_lp_sparse_recovery_measurement_lb`) at `p = 3, n = 4, k = 2, m = 4, c = 1 / 10, δ₀ = 1 / 20`
(so `δ₀ + 1 / n = 3 / 10 < 1 / 3`). -/
theorem thm_lp_sparse_recovery_measurement_lb_witness :
    ∃ (Φ : Unit → Matrix (Fin 4) (Fin 4) ℝ) (Dec : Unit → (Fin 4 → ℝ) → (Fin 4 → ℝ)),
      Measurable Φ ∧ Measurable (Function.uncurry Dec) ∧
      ∀ x : Fin 4 → ℝ,
        (Measure.dirac ()).real {ω | ¬ LpSparseRecoveryRel 4 2 3 (1 / 10) x
          (Dec ω (Φ ω *ᵥ x))} ≤ (1 / 20 : ℝ) := by
  refine ⟨fun _ ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ), fun _ y ↦ measurableBestKSparse 2 y,
    measurable_const, (measurable_measurableBestKSparse 2).comp measurable_snd, fun x ↦ ?_⟩
  have hspec := measurableBestKSparse_spec (n := 4) 2 (p := 3) (by norm_num) x
  have hrel : LpSparseRecoveryRel 4 2 3 (1 / 10) x (measurableBestKSparse 2 x) := by
    refine ⟨hspec.1, ?_⟩
    rw [hspec.2]
    linarith [lpNormPow_nonneg (3 : ℝ) (tailVec 2 x)]
  have hempty : {ω : Unit | ¬ LpSparseRecoveryRel 4 2 3 (1 / 10) x
      (measurableBestKSparse 2 ((1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ x))} = ∅ := by
    ext ⟨⟩; simpa using hrel
  rw [hempty]; simp

end Papers.arxiv_2408_08494
end
