module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Brennecke, Adrien Schertzer, "On
   the Replica Symmetry of a Variant of the Sherrington-Kirkpatrick Spin Glass",
   arXiv:2412.04336, https://arxiv.org/abs/2412.04336, DOI: https://doi.org/10.1214/25-ecp697.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2412_04336.Defs

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Magnetization-Slice Concentration, Claim 1, Restricted RS Convergence, and High-Temperature Bound

Concentration, slice-restriction, and high-temperature results for Christian Brennecke and Adrien
Schertzer, *On the Replica Symmetry of a Variant of the Sherrington-Kirkpatrick Spin Glass*
(`main.tex`, lines 126–135 and 151–207).

## Main declarations

- `Papers.arxiv_2412_04336.nonempty_bolthausenMagSlice_of_le`,
  `Papers.arxiv_2412_04336.eventually_nonempty_bolthausenMagSlice`.
- `Papers.arxiv_2412_04336.bolthausenBaseMeasure_compl_bolthausenMagSlice_le`,
  `Papers.arxiv_2412_04336.sum_compl_bolthausenMagSlice_spinWeight_le`.
- `Papers.arxiv_2412_04336.measureReal_abs_log_bolthausenPartition_sub_integral_ge_le`,
  `Papers.arxiv_2412_04336.measureReal_abs_log_bolthausenRestrictedPartition_sub_integral_ge_le`.
- `Papers.arxiv_2412_04336.measureReal_abs_log_bolthausenPartition_sub_restricted_ge_le`,
  `Papers.arxiv_2412_04336.tendsto_measureReal_abs_log_bolthausenPartition_sub_restricted`,
  `Papers.arxiv_2412_04336.tendsto_bolthausenRestrictedFreeEnergy_of_mem_highTempSet`,
  `Papers.arxiv_2412_04336.ae_tendsto_log_bolthausenRestrictedPartition_of_mem_highTempSet`.
- `Papers.arxiv_2412_04336.tendsto_annealed_and_second_moment_freeEnergy_of_sq_lt`,
  `Papers.arxiv_2412_04336.mem_bolthausenHighTempSet_of_sq_lt`.

## Source correspondence

In `main.tex` (`arXiv:2412.04336`):
- Lines 126–135: `tendsto_annealed_and_second_moment_freeEnergy_of_sq_lt`,
  `mem_bolthausenHighTempSet_of_sq_lt`.
- Lines 151–181: `nonempty_bolthausenMagSlice_of_le`,
  `eventually_nonempty_bolthausenMagSlice`,
  `measureReal_abs_log_bolthausenPartition_sub_restricted_ge_le`.
- Lines 182–201:
  `measureReal_abs_log_bolthausenPartition_sub_integral_ge_le`,
  `bolthausenBaseMeasure_compl_bolthausenMagSlice_le`,
  `sum_compl_bolthausenMagSlice_spinWeight_le`,
  `tendsto_measureReal_abs_log_bolthausenPartition_sub_restricted`.
- Lines 203–207:
  `measureReal_abs_log_bolthausenRestrictedPartition_sub_integral_ge_le`,
  `tendsto_bolthausenRestrictedFreeEnergy_of_mem_highTempSet`,
  `ae_tendsto_log_bolthausenRestrictedPartition_of_mem_highTempSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_04336

private lemma tendsto_const_mul_exp_neg_mul_div_nat (A a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ A * Real.exp (-(N : ℝ) * a / b)) atTop (𝓝 0) := by
  have harg : Tendsto (fun N : ℕ ↦ -(N : ℝ) * a / b) atTop atBot :=
    Filter.tendsto_atBot.mpr fun M ↦ by
      filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos ha hb)).eventually
        (eventually_ge_atTop (-M))] with N hN
      linarith [show -(N : ℝ) * a / b = -((N : ℝ) * (a / b)) by ring]
  simpa using (Real.tendsto_exp_atBot.comp harg).const_mul A

/-! ### Nonemptiness of magnetization slices -/

private lemma card_filter_lt_fin {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.1 < k).card = k :=
  (Finset.card_bij (s := Finset.range k) (t := Finset.univ.filter fun i : Fin N ↦ i.1 < k)
    (fun a ha ↦ (⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hk⟩ : Fin N))
    (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, rfl⟩)).symm.trans
    (Finset.card_range k)

/-- For $m \in (-1, 1)$, $\varepsilon > 0$, and $N \varepsilon \ge 2$, the magnetization slice
$S_{N,m,\varepsilon}$ is nonempty. -/
theorem nonempty_bolthausenMagSlice_of_le {N : ℕ} {m ε : ℝ} (hm : m ∈ Set.Ioo (-1) 1)
    (hε : 0 < ε) (hN : 2 ≤ (N : ℝ) * ε) : (bolthausenMagSlice N m ε).Nonempty := by
  have hNpos : (0 : ℝ) < N := by by_contra! hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hε.le]
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set k : ℕ := ⌊(N : ℝ) * ((1 + m) / 2)⌋₊
  have hk_le : (k : ℝ) ≤ (N : ℝ) * ((1 + m) / 2) :=
    Nat.floor_le (mul_nonneg hNpos.le (by linarith [hm.1]))
  have hk_lt : (N : ℝ) * ((1 + m) / 2) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_le_N : k ≤ N := by
    exact_mod_cast hk_le.trans (mul_le_of_le_one_right hNpos.le (by linarith [hm.2]))
  let σ : Fin N → Bool := fun i ↦ decide (i.1 < k)
  have hsum : (∑ i : Fin N, isingSpin (σ i)) = 2 * (k : ℝ) - (N : ℝ) := by
    have hpt (i : Fin N) : isingSpin (σ i) = 2 * (if i.1 < k then (1 : ℝ) else 0) - 1 := by
      dsimp [σ]; by_cases h : i.1 < k <;> simp [h]; norm_num
    simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, card_filter_lt_fin hk_le_N]; ring
  have hNmag : (N : ℝ) * bolthausenSampleMag σ = -(N : ℝ) + 2 * (k : ℝ) := by
    rw [bolthausenSampleMag_def, hsum]; field_simp [hNne]; ring
  refine ⟨σ, mem_bolthausenMagSlice_iff.mpr ⟨?_, ?_⟩⟩
  · have h2N : 2 / (N : ℝ) ≤ ε := (div_le_iff₀ hNpos).mpr (by linarith)
    have h1 : (N : ℝ) * (m - 2 / (N : ℝ)) = (N : ℝ) * m - 2 := by field_simp [hNne]
    linarith [(mul_le_mul_iff_right₀ hNpos).mp (by linarith :
      (N : ℝ) * (m - 2 / (N : ℝ)) ≤ (N : ℝ) * bolthausenSampleMag σ)]
  · exact (mul_le_mul_iff_right₀ hNpos).mp (by linarith [mul_pos hNpos hε])

/-- For $m \in (-1, 1)$ and $\varepsilon > 0$, the magnetization slice $S_{N,m,\varepsilon}$ is
eventually nonempty as $N \to \infty$. -/
theorem eventually_nonempty_bolthausenMagSlice {m ε : ℝ} (hm : m ∈ Set.Ioo (-1) 1)
    (hε : 0 < ε) : ∀ᶠ N in atTop, (bolthausenMagSlice N m ε).Nonempty := by
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hε).eventually
    (eventually_ge_atTop (2 : ℝ))] with N hN
  exact nonempty_bolthausenMagSlice_of_le hm hε hN

/-! ### Base-measure magnetization tail bound -/

/-- Hoeffding tail bound $p_m(S_{N,m,\varepsilon}^\complement) \le 2 \exp(-N \varepsilon^2 / 2)$
for the product Bernoulli base measure `bolthausenBaseMeasure N m hm`. -/
theorem bolthausenBaseMeasure_compl_bolthausenMagSlice_le {m : ℝ} (hm : m ∈ Set.Icc (-1) 1)
    (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (bolthausenBaseMeasure N m hm).real (bolthausenMagSlice N m ε : Set (Fin N → Bool))ᶜ ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / 2) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
    linarith [(measureReal_mono (μ := bolthausenBaseMeasure 0 m hm)
      (s₁ := (bolthausenMagSlice 0 m ε : Set (Fin 0 → Bool))ᶜ)
      (Set.subset_univ _)).trans_eq probReal_univ]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let p : unitInterval := ⟨(1 + m) / 2, by constructor <;> linarith [hm.1, hm.2]⟩
  let μ : Measure (Fin N → Bool) := bolthausenBaseMeasure N m hm
  let X : Fin N → (Fin N → Bool) → ℝ := fun i σ ↦ isingSpin (σ i) - m
  have hmeas_spin (i : Fin N) : Measurable (fun σ : Fin N → Bool ↦ isingSpin (σ i)) :=
    (measurable_of_countable isingSpin).comp (measurable_pi_apply i)
  have hX_int (i : Fin N) : (∫ σ, X i σ ∂μ) = 0 := by
    have hspin : (∫ σ, isingSpin (σ i) ∂μ) = m := by
      have hdecomp : (fun σ : Fin N → Bool ↦ isingSpin (σ i)) =
          fun σ ↦ {σ : Fin N → Bool | σ i = true}.indicator (fun _ ↦ (1 : ℝ)) σ -
            {σ : Fin N → Bool | σ i = false}.indicator (fun _ ↦ (1 : ℝ)) σ := by
        ext σ; cases h : σ i <;> simp [h]
      have hmeas_eq (b : Bool) : MeasurableSet {σ : Fin N → Bool | σ i = b} :=
        measurableSet_eq_fun (measurable_pi_apply i) measurable_const
      rw [hdecomp, integral_sub ((integrable_const (1 : ℝ)).indicator (hmeas_eq true))
        ((integrable_const (1 : ℝ)).indicator (hmeas_eq false)),
        integral_indicator (hmeas_eq true), integral_indicator (hmeas_eq false)]
      simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ, μ,
        bolthausenBaseMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true,
        bernoulliProdMeasure_real_eval_false]
      ring
    rw [integral_sub (Integrable.of_bound (hmeas_spin i).aestronglyMeasurable 1
      (.of_forall fun σ ↦ by simp [Real.norm_eq_abs, abs_isingSpin])) (integrable_const m)]
    simp [integral_const, probReal_univ, hspin]
  have hX_subG (i : Fin N) : HasSubgaussianMGF (X i) 1 μ := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ) (a := -1 - m) (b := 1 - m)
      ((hmeas_spin i).sub measurable_const).aemeasurable
      (.of_forall fun σ ↦ by dsimp [X]; cases σ i <;> simp) (hX_int i)
    have hc : (‖(1 - m) - (-1 - m)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext; simp [show (1 - m) - (-1 - m) = (2 : ℝ) by ring]
    rwa [hc] at h
  have hsum : HasSubgaussianMGF (fun σ ↦ ∑ i : Fin N, X i σ) (N : ℝ≥0) μ := by
    have hindep : iIndepFun X μ :=
      (iIndepFun_eval_bernoulliProdMeasure (fun _ : Fin N ↦ p)).comp
        (fun _ b ↦ isingSpin b - m) fun _ ↦ measurable_of_countable _
    simpa using HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hindep fun i _ ↦ hX_subG i
  have hsum_eq (σ : Fin N → Bool) : ∑ i : Fin N, X i σ = (N : ℝ) * (bolthausenSampleMag σ - m) := by
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, bolthausenSampleMag_def]; field_simp [hNne]
  have hsub : (bolthausenMagSlice N m ε : Set (Fin N → Bool))ᶜ ⊆
      {σ | (N : ℝ) * ε ≤ ∑ i : Fin N, X i σ} ∪ {σ | (N : ℝ) * ε ≤ -(∑ i : Fin N, X i σ)} := by
    intro σ hσ; rw [Set.mem_compl_iff, Finset.mem_coe, mem_bolthausenMagSlice_iff, Set.mem_Icc,
      not_and_or, not_le, not_le] at hσ
    rcases hσ with hlt | hgt
    · exact Or.inr (by rw [Set.mem_ofPred_eq, hsum_eq]; nlinarith)
    · exact Or.inl (by rw [Set.mem_ofPred_eq, hsum_eq]; nlinarith)
  have hexp : -((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ≥0) : ℝ)) = -(N : ℝ) * ε ^ 2 / 2 := by
    simp only [NNReal.coe_natCast]; field_simp [hNne]
  calc μ.real (bolthausenMagSlice N m ε : Set (Fin N → Bool))ᶜ
      ≤ μ.real ({σ | (N : ℝ) * ε ≤ ∑ i : Fin N, X i σ} ∪
          {σ | (N : ℝ) * ε ≤ -(∑ i : Fin N, X i σ)}) := measureReal_mono hsub
    _ ≤ μ.real {σ | (N : ℝ) * ε ≤ ∑ i : Fin N, X i σ} +
          μ.real {σ | (N : ℝ) * ε ≤ -(∑ i : Fin N, X i σ)} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(N : ℝ) * ε ^ 2 / 2) := by
          have hNε : 0 ≤ (N : ℝ) * ε := mul_nonneg hNpos.le hε
          have := add_le_add (hsum.measure_ge_le hNε) (hsum.neg.measure_ge_le hNε)
          simp only [Pi.neg_apply] at this; rw [hexp] at this; linarith

/-- Spin-weight sum form of the magnetization-slice tail bound
$\sum_{\sigma \in S_{N,m,\varepsilon}^\complement} p_m(\sigma) \le 2 \exp(-N \varepsilon^2 / 2)$.
-/
theorem sum_compl_bolthausenMagSlice_spinWeight_le {m : ℝ} (hm : m ∈ Set.Icc (-1) 1)
    (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ σ ∈ (bolthausenMagSlice N m ε)ᶜ, bolthausenSpinWeight N m σ ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / 2) := by
  have h := bolthausenBaseMeasure_compl_bolthausenMagSlice_le hm N hε
  rwa [← Finset.coe_compl, bolthausenBaseMeasure_real_apply_finset] at h

/-! ### Gaussian Lipschitz concentration -/

private noncomputable def slicePartition {N : ℕ} (S : Finset (Fin N → Bool)) (β m : ℝ)
    (g : Fin N × Fin N → ℝ) : ℝ :=
  ∑ σ ∈ S, bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian β m g σ)

private lemma slicePartition_pos {N : ℕ} {S : Finset (Fin N → Bool)} (hS : S.Nonempty)
    {m : ℝ} (hm : m ∈ Set.Ioo (-1) 1) (β : ℝ) (g : Fin N × Fin N → ℝ) :
    0 < slicePartition S β m g :=
  Finset.sum_pos (fun σ _ ↦ mul_pos (bolthausenSpinWeight_pos hm σ) (Real.exp_pos _)) hS

private lemma lipschitzWith_scaled_log_slicePartition {N : ℕ} {S : Finset (Fin N → Bool)}
    (hS : S.Nonempty) {m : ℝ} (hm : m ∈ Set.Ioo (-1) 1) (hN : N ≠ 0) (β : ℝ) :
    LipschitzWith ⟨2 * Real.sqrt 2 * |β| / Real.sqrt (N : ℝ), by positivity⟩
      (fun z : EuclideanSpace ℝ (Fin N × Fin N) ↦
        (N : ℝ)⁻¹ * Real.log (slicePartition S β m
          (fun p ↦ (Real.sqrt (N : ℝ))⁻¹ * z.ofLp p))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  let c : ℝ := (|β| / Real.sqrt 2) * (Real.sqrt (N : ℝ))⁻¹ * 4
  let H (u : EuclideanSpace ℝ (Fin N × Fin N)) (σ : Fin N → Bool) : ℝ :=
    bolthausenHamiltonian β m (fun p ↦ (Real.sqrt (N : ℝ))⁻¹ * u.ofLp p) σ
  let f (u : EuclideanSpace ℝ (Fin N × Fin N)) : ℝ :=
    slicePartition S β m (fun p ↦ (Real.sqrt (N : ℝ))⁻¹ * u.ofLp p)
  have hham (u v : EuclideanSpace ℝ (Fin N × Fin N)) (σ : Fin N → Bool) :
      H u σ - H v σ ≤ c * ((N : ℝ) * ‖u - v‖) := by
    have hdiff : H u σ - H v σ = ∑ p : Fin N × Fin N, ((β / Real.sqrt 2) * (Real.sqrt (N : ℝ))⁻¹ *
        ((isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m))) * (u.ofLp p - v.ofLp p) := by
      simp only [H, bolthausenHamiltonian_def, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hspin (b : Bool) : |isingSpin b - m| ≤ 2 := by
      rw [abs_le]; cases b <;> simp <;> constructor <;> linarith [hm.1, hm.2]
    have hsum_abs : (∑ p : Fin N × Fin N, |u.ofLp p - v.ofLp p|) ≤ (N : ℝ) * ‖u - v‖ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
        (fun _ ↦ (1 : ℝ)) (fun p ↦ |u.ofLp p - v.ofLp p|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, sq_abs] at hcs
      have hsq : (∑ p : Fin N × Fin N, |u.ofLp p - v.ofLp p|) ^ 2 ≤ ((N : ℝ) * ‖u - v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; linarith
      nlinarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ abs_nonneg (u.ofLp p - v.ofLp p),
        mul_nonneg hNpos.le (norm_nonneg (u - v))]
    rw [hdiff]
    calc ∑ p : Fin N × Fin N, ((β / Real.sqrt 2) * (Real.sqrt (N : ℝ))⁻¹ *
            ((isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m))) * (u.ofLp p - v.ofLp p)
        ≤ ∑ p : Fin N × Fin N, c * |u.ofLp p - v.ofLp p| := by
          refine Finset.sum_le_sum fun p _ ↦ (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2),
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          have h4 : |(isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m)| ≤ 4 := by
            rw [abs_mul]; nlinarith [hspin (σ p.1), hspin (σ p.2),
              abs_nonneg (isingSpin (σ p.1) - m), abs_nonneg (isingSpin (σ p.2) - m)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h4 (by positivity)) (abs_nonneg _)
      _ = c * ∑ p : Fin N × Fin N, |u.ofLp p - v.ofLp p| := (Finset.mul_sum _ _ _).symm
      _ ≤ c * ((N : ℝ) * ‖u - v‖) := mul_le_mul_of_nonneg_left hsum_abs (by dsimp [c]; positivity)
  have hlog_le (u v : EuclideanSpace ℝ (Fin N × Fin N)) :
      Real.log (f u) - Real.log (f v) ≤ c * ((N : ℝ) * ‖u - v‖) := by
    have hZ_le : f u ≤ Real.exp (c * ((N : ℝ) * ‖u - v‖)) * f v := by
      simp only [f, slicePartition, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      have hexp : Real.exp (H u σ) ≤ Real.exp (c * ((N : ℝ) * ‖u - v‖)) * Real.exp (H v σ) := by
        rw [← Real.exp_add, Real.exp_le_exp]; linarith [hham u v σ]
      nlinarith [bolthausenSpinWeight_nonneg ⟨hm.1.le, hm.2.le⟩ σ]
    have h1 := Real.log_le_log (slicePartition_pos hS hm β _) hZ_le
    rw [Real.log_mul (Real.exp_ne_zero _) (slicePartition_pos hS hm β _).ne', Real.log_exp] at h1
    linarith
  have habs_log : |Real.log (f z₁) - Real.log (f z₂)| ≤ c * ((N : ℝ) * ‖z₁ - z₂‖) := by
    rw [abs_le]
    exact ⟨by have := hlog_le z₂ z₁; rw [norm_sub_rev] at this; linarith, hlog_le z₁ z₂⟩
  change |(N : ℝ)⁻¹ * Real.log (f z₁) - (N : ℝ)⁻¹ * Real.log (f z₂)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
  have hconst : (N : ℝ)⁻¹ * (c * ((N : ℝ) * ‖z₁ - z₂‖)) =
      (2 * Real.sqrt 2 * |β| / Real.sqrt (N : ℝ)) * ‖z₁ - z₂‖ := by
    dsimp [c]; have h4 : (4 : ℝ) = 2 * Real.sqrt 2 * Real.sqrt 2 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num); linarith
    rw [h4]; field_simp [hNne, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  exact (mul_le_mul_of_nonneg_left habs_log (inv_nonneg.mpr hNpos.le)).trans_eq hconst

private lemma measureReal_abs_log_slicePartition_sub_integral_ge_le
    {N : ℕ} {S : Finset (Fin N → Bool)} (hS : S.Nonempty) {m : ℝ} (hm : m ∈ Set.Ioo (-1) 1)
    (hN : N ≠ 0) {β : ℝ} (hβ : β ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (bolthausenCouplingMeasure N).real {g | t ≤ |(N : ℝ)⁻¹ * Real.log (slicePartition S β m g) -
      ∫ g', (N : ℝ)⁻¹ * Real.log (slicePartition S β m g') ∂bolthausenCouplingMeasure N|} ≤
      2 * Real.exp (-(N : ℝ) * t ^ 2 / (16 * β ^ 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hmp := measurePreserving_scale_skCouplingMeasure hN
  have hpart_cont : Continuous (slicePartition S β m) := by
    change Continuous fun g ↦ slicePartition S β m g
    simp_rw [slicePartition, bolthausenHamiltonian_def]; fun_prop
  have hf_cont : Continuous fun g ↦ (N : ℝ)⁻¹ * Real.log (slicePartition S β m g) :=
    continuous_const.mul (hpart_cont.log fun g ↦ (slicePartition_pos hS hm β g).ne')
  have hset_meas : MeasurableSet {g | t ≤ |(N : ℝ)⁻¹ * Real.log (slicePartition S β m g) -
      ∫ g', (N : ℝ)⁻¹ * Real.log (slicePartition S β m g') ∂bolthausenCouplingMeasure N|} :=
    measurableSet_le measurable_const ((hf_cont.sub continuous_const).norm.measurable)
  have hconc :=
    ProbabilityTheory.measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith
      (f := fun z : Fin N × Fin N → ℝ ↦
        (N : ℝ)⁻¹ * Real.log (slicePartition S β m (fun p ↦ (Real.sqrt (N : ℝ))⁻¹ * z p)))
      (lipschitzWith_scaled_log_slicePartition hS hm hN β) ht
  have hexp : -t ^ 2 / (2 * (2 * Real.sqrt 2 * |β| / Real.sqrt (N : ℝ)) ^ 2) =
      -(N : ℝ) * t ^ 2 / (16 * β ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt hNpos.le, sq_abs]; field_simp [hNne, hβ]; norm_num
  have hint_eq :
      (∫ g', (N : ℝ)⁻¹ * Real.log (slicePartition S β m g') ∂bolthausenCouplingMeasure N) =
        ∫ z, (N : ℝ)⁻¹ * Real.log (slicePartition S β m (fun p ↦ (Real.sqrt (N : ℝ))⁻¹ * z p))
          ∂skCouplingMeasure N := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf_cont.aestronglyMeasurable]
  rw [← hmp.measureReal_preimage hset_meas.nullMeasurableSet, hint_eq, skCouplingMeasure_def]
  refine hconc.trans_eq ?_
  change 2 * Real.exp (-t ^ 2 / (2 * (2 * Real.sqrt 2 * |β| / Real.sqrt (N : ℝ)) ^ 2)) = _
  rw [hexp]

/-- Two-sided Gaussian Lipschitz concentration for the full log-partition function
$\frac{1}{N} \log Z_{N,\beta,m}$ under `bolthausenCouplingMeasure N`. -/
theorem measureReal_abs_log_bolthausenPartition_sub_integral_ge_le {m : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : β ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (bolthausenCouplingMeasure N).real {g | t ≤
      |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) -
        ∫ g', (N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g') ∂bolthausenCouplingMeasure N|} ≤
      2 * Real.exp (-(N : ℝ) * t ^ 2 / (16 * β ^ 2)) := by
  rw [show bolthausenPartition N β m = slicePartition Finset.univ β m from
    funext (bolthausenPartition_eq_sum N β m)]
  exact measureReal_abs_log_slicePartition_sub_integral_ge_le Finset.univ_nonempty hm hN hβ ht

/-- Two-sided Gaussian Lipschitz concentration for the restricted log-partition function
$\frac{1}{N} \log Z_{N,\beta,m}^{\le \varepsilon}$ under `bolthausenCouplingMeasure N`. -/
theorem measureReal_abs_log_bolthausenRestrictedPartition_sub_integral_ge_le {m : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : β ≠ 0) {ε : ℝ}
    (hS : (bolthausenMagSlice N m ε).Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    (bolthausenCouplingMeasure N).real {g | t ≤
      |(N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε g) -
        bolthausenRestrictedFreeEnergy N β m ε|} ≤
      2 * Real.exp (-(N : ℝ) * t ^ 2 / (16 * β ^ 2)) := by
  rw [bolthausenRestrictedFreeEnergy_def, show bolthausenRestrictedPartition N β m ε =
    slicePartition (bolthausenMagSlice N m ε) β m from
    funext (bolthausenRestrictedPartition_eq_sum N β m ε)]
  exact measureReal_abs_log_slicePartition_sub_integral_ge_le hS hm hN hβ ht

/-! ### Finite-N slice bound, Claim 1, and Restricted RS Convergence -/

private lemma measureReal_ge_le_inv_mul_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ)
    {c : ℝ} (hc : 0 < c) (hs : MeasurableSet {x | c ≤ f x}) :
    μ.real {x | c ≤ f x} ≤ c⁻¹ * ∫ x, f x ∂μ := by
  have h1 : ∫ x, {x | c ≤ f x}.indicator (fun _ ↦ c) x ∂μ ≤ ∫ x, f x ∂μ :=
    integral_mono ((integrable_const c).indicator hs) hf fun x ↦ by
      by_cases hx : x ∈ {x | c ≤ f x}; · rw [Set.indicator_of_mem hx]; exact hx
      · simp [hx, hf0 x]
  have h2 : c * μ.real {x | c ≤ f x} ≤ ∫ x, f x ∂μ := by
    simpa [integral_indicator hs, smul_eq_mul, mul_comm] using h1
  calc μ.real {x | c ≤ f x} = c⁻¹ * (c * μ.real {x | c ≤ f x}) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * ∫ x, f x ∂μ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le)

/-- Finite-$N$ deviation probability upper bound comparing the full and slice-restricted
log-partition functions $\frac{1}{N} \log Z_{N,\beta,m}$ and
$\frac{1}{N} \log Z_{N,\beta,m}^{\le \varepsilon}$ for a nonempty slice $S_{N,m,\varepsilon}$. -/
theorem measureReal_abs_log_bolthausenPartition_sub_restricted_ge_le {m : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) (β : ℝ) {ε δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} (hN : N ≠ 0) (hS : (bolthausenMagSlice N m ε).Nonempty)
    (hNδ : 2 * Real.exp (-δ * (N : ℝ)) ≤ Real.exp (-δ * (N : ℝ) / 2)) :
    (bolthausenCouplingMeasure N).real {g | δ ≤
      |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) -
        (N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε g)|} ≤
      (bolthausenCouplingMeasure N).real {g | δ / 2 ≤
        |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g)|} +
      (Real.exp (δ * (N : ℝ)) / (1 - Real.exp (-δ * (N : ℝ)))) *
        ∑ σ ∈ (bolthausenMagSlice N m ε)ᶜ, bolthausenSpinWeight N m σ := by
  have hm' : m ∈ Set.Icc (-1) 1 := ⟨hm.1.le, hm.2.le⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let μ := bolthausenCouplingMeasure N; let Z := bolthausenPartition N β m
  let Z_le := bolthausenRestrictedPartition N β m ε; let Z_gt := bolthausenComplPartition N β m ε
  have hZ_split (g : Fin N × Fin N → ℝ) : Z g = Z_le g + Z_gt g :=
    bolthausenPartition_eq_add_compl N β m ε g
  have hZ_pos (g : Fin N × Fin N → ℝ) : 0 < Z g := bolthausenPartition_pos hm' N β g
  have hZle_pos (g : Fin N × Fin N → ℝ) : 0 < Z_le g := bolthausenRestrictedPartition_pos hm hS β g
  have hZgt_nonneg (g : Fin N × Fin N → ℝ) : 0 ≤ Z_gt g := bolthausenComplPartition_nonneg hm' β ε g
  have hexp_mul : Real.exp (δ * (N : ℝ)) * Real.exp (-δ * (N : ℝ)) = 1 := by
    rw [← Real.exp_add, show δ * (N : ℝ) + -δ * (N : ℝ) = 0 by ring, Real.exp_zero]
  have h1_sub_pos : 0 < 1 - Real.exp (-δ * (N : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos hδ hNpos]))
  have hevent_sub :
      {g | δ ≤ |(N : ℝ)⁻¹ * Real.log (Z g) - (N : ℝ)⁻¹ * Real.log (Z_le g)|} ⊆
        {g | δ / 2 ≤ |(N : ℝ)⁻¹ * Real.log (Z g)|} ∪
          ({g | Real.exp (-δ * (N : ℝ)) ≤ Z_gt g} ∪
            {g | 1 - Real.exp (-δ * (N : ℝ)) ≤ Z_gt g}) := by
    intro g hg; rw [Set.mem_ofPred_eq] at hg
    have hlog_nonneg : 0 ≤ (N : ℝ)⁻¹ * Real.log (Z g) - (N : ℝ)⁻¹ * Real.log (Z_le g) := by
      rw [← mul_sub]; exact mul_nonneg (inv_nonneg.mpr hNpos.le)
        (sub_nonneg.mpr (Real.log_le_log (hZle_pos g) (by linarith [hZ_split g, hZgt_nonneg g])))
    rw [abs_of_nonneg hlog_nonneg, ← mul_sub, ← Real.log_div (hZ_pos g).ne' (hZle_pos g).ne'] at hg
    have hexp_ge : Real.exp (δ * (N : ℝ)) ≤ Z g / Z_le g := by
      have hmul : δ * (N : ℝ) ≤ Real.log (Z g / Z_le g) := by
        calc δ * (N : ℝ) ≤ ((N : ℝ)⁻¹ * Real.log (Z g / Z_le g)) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hg hNpos.le
          _ = Real.log (Z g / Z_le g) := by field_simp [hNne]
      exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (div_pos (hZ_pos g) (hZle_pos g)))
    have hratio : (Real.exp (δ * (N : ℝ)) - 1) * Z_le g ≤ Z_gt g := by
      rw [hZ_split g, add_div, div_self (hZle_pos g).ne'] at hexp_ge
      exact ((mul_le_mul_iff_left₀ (hZle_pos g)).mpr (by linarith)).trans_eq
        (div_mul_cancel₀ _ (hZle_pos g).ne')
    by_cases hZle_small : Z_le g ≤ Real.exp (-δ * (N : ℝ))
    · by_cases hZgt_small : Z_gt g ≤ Real.exp (-δ * (N : ℝ))
      · refine Or.inl ?_; rw [Set.mem_ofPred_eq]
        have hlog_le : Real.log (Z g) ≤ -δ * (N : ℝ) / 2 :=
          (Real.log_le_log (hZ_pos g) (by linarith [hZ_split g])).trans_eq (Real.log_exp _)
        have hdiv_le : (N : ℝ)⁻¹ * Real.log (Z g) ≤ -δ / 2 := by
          calc (N : ℝ)⁻¹ * Real.log (Z g) ≤ (N : ℝ)⁻¹ * (-δ * (N : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hNpos.le)
            _ = -δ / 2 := by field_simp [hNne]
        exact (by linarith : δ / 2 ≤ -((N : ℝ)⁻¹ * Real.log (Z g))).trans (neg_le_abs _)
      · exact Or.inr (Or.inl (le_of_not_ge hZgt_small))
    · refine Or.inr (Or.inr ?_); rw [Set.mem_ofPred_eq]
      have hgt_exp : Real.exp (-δ * (N : ℝ)) < Z_le g := lt_of_not_ge hZle_small
      have hsub_pos : 0 < Real.exp (δ * (N : ℝ)) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hδ hNpos))
      have hprod : 1 - Real.exp (-δ * (N : ℝ)) =
          (Real.exp (δ * (N : ℝ)) - 1) * Real.exp (-δ * (N : ℝ)) := by linarith [hexp_mul]
      nlinarith
  have hZgt_cont : Continuous Z_gt := by
    change Continuous fun g ↦ bolthausenComplPartition N β m ε g
    simp_rw [bolthausenComplPartition_eq_sum, bolthausenHamiltonian_def]; fun_prop
  have hm1 := (measureReal_ge_le_inv_mul_integral hZgt_nonneg
    (integrable_bolthausenComplPartition N β m ε) (Real.exp_pos (-δ * (N : ℝ)))
    (measurableSet_le measurable_const hZgt_cont.measurable)).trans_eq
    (by rw [integral_bolthausenComplPartition hN β m ε, ← Real.exp_neg,
      show -(-δ * (N : ℝ)) = δ * (N : ℝ) by ring])
  have hm2 := (measureReal_ge_le_inv_mul_integral hZgt_nonneg
    (integrable_bolthausenComplPartition N β m ε) h1_sub_pos
    (measurableSet_le measurable_const hZgt_cont.measurable)).trans_eq
    (by rw [integral_bolthausenComplPartition hN β m ε])
  have hcoeff : Real.exp (δ * (N : ℝ)) + (1 - Real.exp (-δ * (N : ℝ)))⁻¹ =
      Real.exp (δ * (N : ℝ)) / (1 - Real.exp (-δ * (N : ℝ))) := by
    have h1 : (1 - Real.exp (-δ * (N : ℝ))) ≠ 0 := h1_sub_pos.ne'
    rw [div_eq_mul_inv, eq_mul_inv_iff_mul_eq₀ h1, add_mul, inv_mul_cancel₀ h1]
    linarith [hexp_mul, show Real.exp (δ * (N : ℝ)) * (1 - Real.exp (-δ * (N : ℝ))) =
      Real.exp (δ * (N : ℝ)) - Real.exp (δ * (N : ℝ)) * Real.exp (-δ * (N : ℝ)) by ring]
  calc μ.real {g | δ ≤ |(N : ℝ)⁻¹ * Real.log (Z g) - (N : ℝ)⁻¹ * Real.log (Z_le g)|}
      ≤ μ.real ({g | δ / 2 ≤ |(N : ℝ)⁻¹ * Real.log (Z g)|} ∪
          ({g | Real.exp (-δ * (N : ℝ)) ≤ Z_gt g} ∪
            {g | 1 - Real.exp (-δ * (N : ℝ)) ≤ Z_gt g})) := measureReal_mono hevent_sub
    _ ≤ μ.real {g | δ / 2 ≤ |(N : ℝ)⁻¹ * Real.log (Z g)|} +
          (μ.real {g | Real.exp (-δ * (N : ℝ)) ≤ Z_gt g} +
            μ.real {g | 1 - Real.exp (-δ * (N : ℝ)) ≤ Z_gt g}) :=
        (measureReal_union_le (μ := μ) _ _).trans
          (add_le_add_right (measureReal_union_le (μ := μ) _ _) _)
    _ ≤ μ.real {g | δ / 2 ≤ |(N : ℝ)⁻¹ * Real.log (Z g)|} +
          (Real.exp (δ * (N : ℝ)) / (1 - Real.exp (-δ * (N : ℝ)))) *
            ∑ σ ∈ (bolthausenMagSlice N m ε)ᶜ, bolthausenSpinWeight N m σ := by
        rw [← hcoeff, add_mul]; linarith

/-- Convergence in probability of the slice-restriction error: for every $m \in (-1, 1)$,
$\beta \in \mathrm{HT}_m$, and $\varepsilon > 0$,
$\frac{1}{N} \log Z_{N,\beta,m} - \frac{1}{N} \log Z_{N,\beta,m}^{\le \varepsilon} \to 0$
in probability as $N \to \infty$. -/
theorem tendsto_measureReal_abs_log_bolthausenPartition_sub_restricted {m : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) {β : ℝ} (hβ : β ∈ bolthausenHighTempSet m)
    {ε δ' : ℝ} (hε : 0 < ε) (hδ' : 0 < δ') :
    Tendsto (fun N : ℕ ↦ (bolthausenCouplingMeasure N).real {g | δ' ≤
      |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) -
        (N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε g)|}) atTop (𝓝 0) := by
  have hm' : m ∈ Set.Icc (-1) 1 := ⟨hm.1.le, hm.2.le⟩
  let δ : ℝ := min (δ' / 2) (ε ^ 2 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  let a : ℝ := if β = 0 then 1 else (δ / 4) ^ 2 / (16 * β ^ 2)
  have ha : 0 < a := by dsimp [a]; split_ifs <;> positivity
  have hlim : Tendsto (fun N : ℕ ↦
      2 * Real.exp (-((N : ℝ) * a)) + 4 * Real.exp (-((N : ℝ) * (ε ^ 2 / 4)))) atTop (𝓝 0) := by
    simpa [neg_mul] using
      (tendsto_const_mul_exp_neg_mul_div_nat 2 a 1 ha zero_lt_one).add
        (tendsto_const_mul_exp_neg_mul_div_nat 4 (ε ^ 2 / 4) 1 (by positivity) zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ne_atTop 0, eventually_nonempty_bolthausenMagSlice hm hε,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually (eventually_ge_atTop (4 : ℝ)),
    hβ.2.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < δ / 4))] with N hN hS hN4 hFE_N
  rw [Real.dist_eq, sub_zero] at hFE_N
  have hNδ : 2 * Real.exp (-δ * (N : ℝ)) ≤ Real.exp (-δ * (N : ℝ) / 2) := by
    have hexp2 : (2 : ℝ) ≤ Real.exp (δ * (N : ℝ) / 2) := by
      linarith [Real.add_one_le_exp (δ * (N : ℝ) / 2)]
    have hprod : Real.exp (δ * (N : ℝ) / 2) * Real.exp (-δ * (N : ℝ)) =
        Real.exp (-δ * (N : ℝ) / 2) := by
      rw [← Real.exp_add, show δ * (N : ℝ) / 2 + -δ * (N : ℝ) = -δ * (N : ℝ) / 2 by ring]
    nlinarith [Real.exp_pos (-δ * (N : ℝ))]
  have hdenom : (1 / 2 : ℝ) ≤ 1 - Real.exp (-δ * (N : ℝ)) := by
    have hexp4 : (2 : ℝ) ≤ Real.exp (δ * (N : ℝ)) := by linarith [Real.add_one_le_exp (δ * (N : ℝ))]
    have hmul : Real.exp (δ * (N : ℝ)) * Real.exp (-δ * (N : ℝ)) = 1 := by
      rw [← Real.exp_add, show δ * (N : ℝ) + -δ * (N : ℝ) = 0 by ring, Real.exp_zero]
    nlinarith [Real.exp_pos (-δ * (N : ℝ))]
  have hterm1 : (bolthausenCouplingMeasure N).real {g | δ / 2 ≤
      |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g)|} ≤ 2 * Real.exp (-((N : ℝ) * a)) := by
    by_cases hβ0 : β = 0
    · have hempty : {g | δ / 2 ≤ |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g)|} = ∅ := by
        ext g; simp [hβ0]; linarith
      rw [hempty, measureReal_empty]; positivity
    · have ha_eq : -((N : ℝ) * a) = -(N : ℝ) * (δ / 4) ^ 2 / (16 * β ^ 2) := by
        simp only [a, hβ0, ↓reduceIte]; ring
      have hsub_set : {g | δ / 2 ≤ |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g)|} ⊆
          {g | δ / 4 ≤ |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) -
            ∫ g', (N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g')
              ∂bolthausenCouplingMeasure N|} := by
        intro g hg; rw [Set.mem_ofPred_eq] at hg ⊢
        have htri := abs_add_le ((N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) -
            ∫ g', (N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g') ∂bolthausenCouplingMeasure N)
          (∫ g', (N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g') ∂bolthausenCouplingMeasure N)
        rw [sub_add_cancel] at htri; linarith
      rw [ha_eq]; exact (measureReal_mono hsub_set).trans
        (measureReal_abs_log_bolthausenPartition_sub_integral_ge_le hm hN hβ0 (by positivity))
  have hterm2 : (Real.exp (δ * (N : ℝ)) / (1 - Real.exp (-δ * (N : ℝ)))) *
      ∑ σ ∈ (bolthausenMagSlice N m ε)ᶜ, bolthausenSpinWeight N m σ ≤
        4 * Real.exp (-((N : ℝ) * (ε ^ 2 / 4))) := by
    have hdiv : Real.exp (δ * (N : ℝ)) / (1 - Real.exp (-δ * (N : ℝ))) ≤
        2 * Real.exp (δ * (N : ℝ)) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_pos (δ * (N : ℝ))]
    calc (Real.exp (δ * (N : ℝ)) / (1 - Real.exp (-δ * (N : ℝ)))) *
            ∑ σ ∈ (bolthausenMagSlice N m ε)ᶜ, bolthausenSpinWeight N m σ
        ≤ (2 * Real.exp (δ * (N : ℝ))) * (2 * Real.exp (-(N : ℝ) * ε ^ 2 / 2)) :=
          mul_le_mul hdiv (sum_compl_bolthausenMagSlice_spinWeight_le hm' N hε.le)
            (Finset.sum_nonneg fun σ _ ↦ bolthausenSpinWeight_nonneg hm' σ) (by positivity)
      _ = 4 * Real.exp ((δ - ε ^ 2 / 2) * (N : ℝ)) := by
          rw [show (2 * Real.exp (δ * (N : ℝ))) * (2 * Real.exp (-(N : ℝ) * ε ^ 2 / 2)) =
            4 * (Real.exp (δ * (N : ℝ)) * Real.exp (-(N : ℝ) * ε ^ 2 / 2)) by ring,
            ← Real.exp_add]; congr 2; ring
      _ ≤ 4 * Real.exp (-((N : ℝ) * (ε ^ 2 / 4))) := by
          gcongr; nlinarith [min_le_right (δ' / 2) (ε ^ 2 / 4), Nat.cast_nonneg (α := ℝ) N]
  have hδ_le_δ' : δ ≤ δ' := (min_le_left (δ' / 2) (ε ^ 2 / 4)).trans (by linarith)
  exact (measureReal_mono fun _ hg ↦ hδ_le_δ'.trans hg).trans
    ((measureReal_abs_log_bolthausenPartition_sub_restricted_ge_le hm β hδ hN hS hNδ).trans
      (add_le_add hterm1 hterm2))

/-- Restricted replica-symmetric expectation limit: for every $m \in (-1, 1)$,
$\beta \in \mathrm{HT}_m$, and $\varepsilon > 0$,
$\lim_{N \to \infty} F_{N,\beta,m}^{\le \varepsilon} = 0$. -/
theorem tendsto_bolthausenRestrictedFreeEnergy_of_mem_highTempSet {m : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) {β : ℝ} (hβ : β ∈ bolthausenHighTempSet m)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ bolthausenRestrictedFreeEnergy N β m ε) atTop (𝓝 0) := by
  let F : ℕ → ℝ := fun N ↦
    ∫ g, (N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) ∂bolthausenCouplingMeasure N
  have hdiff : Tendsto (fun N : ℕ ↦ bolthausenRestrictedFreeEnergy N β m ε - F N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    let t : ℝ := η / 3; have ht : 0 < t := by positivity
    have hconc1 : ∀ᶠ N in atTop, (bolthausenCouplingMeasure N).real {g | t ≤
        |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) - F N|} ≤ 1 / 4 := by
      by_cases hβ0 : β = 0
      · filter_upwards [eventually_ne_atTop 0] with N _
        have hempty : {g | t ≤ |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) - F N|} = ∅ := by
          ext g; simp [F, hβ0]; linarith
        rw [hempty, measureReal_empty]; norm_num
      · filter_upwards [eventually_ne_atTop 0,
          (tendsto_const_mul_exp_neg_mul_div_nat 2 (t ^ 2) (16 * β ^ 2)
            (by positivity) (by positivity)).eventually
            (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with N hN hle
        exact (measureReal_abs_log_bolthausenPartition_sub_integral_ge_le hm hN hβ0 ht.le).trans hle
    have hconc2 : ∀ᶠ N in atTop, (bolthausenCouplingMeasure N).real {g | t ≤
        |(N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε g) -
          bolthausenRestrictedFreeEnergy N β m ε|} ≤ 1 / 4 := by
      by_cases hβ0 : β = 0
      · filter_upwards [eventually_ne_atTop 0] with N _
        have hempty : {g | t ≤ |(N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε g) -
            bolthausenRestrictedFreeEnergy N β m ε|} = ∅ := by
          ext g
          simp [hβ0, bolthausenRestrictedFreeEnergy_def, bolthausenRestrictedPartition_eq_sum]
          linarith
        rw [hempty, measureReal_empty]; norm_num
      · filter_upwards [eventually_ne_atTop 0, eventually_nonempty_bolthausenMagSlice hm hε,
          (tendsto_const_mul_exp_neg_mul_div_nat 2 (t ^ 2) (16 * β ^ 2)
            (by positivity) (by positivity)).eventually
            (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with N hN hS hle
        exact (measureReal_abs_log_bolthausenRestrictedPartition_sub_integral_ge_le hm hN hβ0 hS
          ht.le).trans hle
    have hclaim1 :=
      (tendsto_measureReal_abs_log_bolthausenPartition_sub_restricted hm hβ hε ht).eventually
        (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hconc1.and (hconc2.and hclaim1))
    refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨h1, h2, h3⟩ := hN₀ N hN
    let μ := bolthausenCouplingMeasure N
    let A₁ := {g | t ≤ |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) - F N|}
    let A₂ := {g | t ≤ |(N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε g) -
      bolthausenRestrictedFreeEnergy N β m ε|}
    let A₃ := {g | t ≤ |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) -
      (N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε g)|}
    have huniv : μ.real (A₁ ∪ (A₂ ∪ A₃)) < μ.real Set.univ := by
      have hle := (measureReal_union_le (μ := μ) A₁ (A₂ ∪ A₃)).trans
        (add_le_add_right (measureReal_union_le (μ := μ) A₂ A₃) _)
      linarith [show μ.real Set.univ = 1 from probReal_univ]
    have hex : ∃ g, g ∉ A₁ ∪ (A₂ ∪ A₃) := by
      by_contra! hall
      linarith [measureReal_mono (μ := μ) (show Set.univ ⊆ A₁ ∪ (A₂ ∪ A₃) from fun g _ ↦ hall g)]
    obtain ⟨g, hg⟩ := hex
    simp only [Set.mem_union, not_or, A₁, A₂, A₃, Set.mem_ofPred_eq, not_le] at hg
    have habs1 := abs_lt.mp hg.1; have habs2 := abs_lt.mp hg.2.1; have habs3 := abs_lt.mp hg.2.2
    dsimp [t] at habs1 habs2 habs3; rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith
  simpa [F] using hdiff.add hβ.2

/-- Restricted replica-symmetric almost-sure limit: for every $m \in (-1, 1)$,
$\beta \in \mathrm{HT}_m$, and $\varepsilon > 0$,
$\lim_{N \to \infty} \frac{1}{N} \log Z_{N,\beta,m}^{\le \varepsilon}(g^{(N)}) = 0$
almost surely under the product disorder law $\bigotimes_{N=0}^\infty \mathbb{P}_N$. -/
theorem ae_tendsto_log_bolthausenRestrictedPartition_of_mem_highTempSet {m : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) {β : ℝ} (hβ : β ∈ bolthausenHighTempSet m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂Measure.infinitePi bolthausenCouplingMeasure,
      Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε (ω N))) atTop (𝓝 0) := by
  let P := Measure.infinitePi bolthausenCouplingMeasure
  let X : ℕ → (∀ N : ℕ, Fin N × Fin N → ℝ) → ℝ := fun N ω ↦
    (N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε (ω N))
  let F : ℕ → ℝ := fun N ↦ bolthausenRestrictedFreeEnergy N β m ε
  have hF : Tendsto F atTop (𝓝 0) :=
    tendsto_bolthausenRestrictedFreeEnergy_of_mem_highTempSet hm hβ hε
  have hae_k (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, |X N ω - F N| < 1 / ((k : ℝ) + 1) := by
    let t : ℝ := 1 / ((k : ℝ) + 1); have ht : 0 < t := by positivity
    let B : (N : ℕ) → Set (Fin N × Fin N → ℝ) := fun N ↦
      {g | t ≤ |(N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N β m ε g) - F N|}
    let E : ℕ → Set (∀ N : ℕ, Fin N × Fin N → ℝ) := fun N ↦ (fun ω ↦ ω N) ⁻¹' B N
    have hB_meas (N : ℕ) : MeasurableSet (B N) := by
      by_cases hS : (bolthausenMagSlice N m ε).Nonempty
      · exact measurableSet_le measurable_const
          (((continuous_const.mul ((continuous_bolthausenRestrictedPartition N β m ε).log
            fun g ↦ (bolthausenRestrictedPartition_pos hm hS β g).ne')).sub
            continuous_const).norm.measurable)
      · have hB0 : B N = ∅ := by
          ext g; simp [B, F, Finset.not_nonempty_iff_eq_empty.mp hS,
            bolthausenRestrictedFreeEnergy_def, bolthausenRestrictedPartition_eq_sum]; linarith
        rw [hB0]; exact MeasurableSet.empty
    have hPE (N : ℕ) : P (E N) = ENNReal.ofReal ((bolthausenCouplingMeasure N).real (B N)) := by
      dsimp [P]
      rw [(measurePreserving_eval_infinitePi bolthausenCouplingMeasure N).measure_preimage
          (hB_meas N).nullMeasurableSet,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hsum_ne_top : (∑' N : ℕ, P (E N)) ≠ ∞ := by
      by_cases hβ0 : β = 0
      · have hzero_succ (n : ℕ) : P (E (n + 1)) = 0 := by
          have hempty : B (n + 1) = ∅ := by
            ext g; change (t ≤ |((n + 1 : ℕ) : ℝ)⁻¹ *
              Real.log (bolthausenRestrictedPartition (n + 1) β m ε g) -
              bolthausenRestrictedFreeEnergy (n + 1) β m ε|) ↔ False
            simp [hβ0, bolthausenRestrictedFreeEnergy_def, bolthausenRestrictedPartition_eq_sum]
            linarith
          rw [hPE (n + 1), hempty, measureReal_empty, ENNReal.ofReal_zero]
        have hle_ite (N : ℕ) : P (E N) ≤ if N = 0 then P (E 0) else 0 := by
          rcases N with _ | n <;> simp [hzero_succ]
        exact ne_top_of_le_ne_top (measure_ne_top P (E 0))
          ((tsum_le_tsum hle_ite).trans_eq (tsum_ite_eq 0 _))
      · let r : ℝ := Real.exp (-t ^ 2 / (16 * β ^ 2))
        have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
          have hpos : 0 < t ^ 2 / (16 * β ^ 2) := by positivity
          have hneg : -t ^ 2 / (16 * β ^ 2) = -(t ^ 2 / (16 * β ^ 2)) := by ring
          linarith)
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
          ((eventually_ne_atTop 0).and (eventually_nonempty_bolthausenMagSlice hm hε))
        have hdom (N : ℕ) : (bolthausenCouplingMeasure N).real (B N) ≤
            (if N < N₀ then (bolthausenCouplingMeasure N).real (B N) else 0) + 2 * r ^ N := by
          split_ifs with hlt
          · exact le_add_of_nonneg_right (by positivity)
          · obtain ⟨hN, hS⟩ := hN₀ N (Nat.not_lt.mp hlt); rw [zero_add]
            have hconc := measureReal_abs_log_bolthausenRestrictedPartition_sub_integral_ge_le
              hm hN hβ0 hS ht.le
            have hrpow : Real.exp (-(N : ℝ) * t ^ 2 / (16 * β ^ 2)) = r ^ N := by
              dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
            rwa [hrpow] at hconc
        have hsummable : Summable (fun N : ℕ ↦ (bolthausenCouplingMeasure N).real (B N)) :=
          Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hdom
            ((summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn ↦ by
              simp [Finset.mem_range] at hn; simp [hn]).add
              ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr1).mul_left 2))
        simp_rw [hPE]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsummable]
        exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
    filter_upwards [hω] with N hN
    simp only [E, B, Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hN; exact hN
  filter_upwards [ae_all_iff.mpr hae_k] with ω hω
  have hdiff : Tendsto (fun N : ℕ ↦ X N ω - F N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hω k)
    refine ⟨N₀, fun N hN ↦ ?_⟩; rw [Real.dist_eq, sub_zero]
    exact (hN₀ N hN).trans (by simpa [Nat.cast_add, Nat.cast_one] using hk)
  simpa using hdiff.add hF

/-! ### High-temperature second-moment theorem -/

private lemma integrable_exp_mul_sq_gaussianReal {α : ℝ} (hα : α < 1 / 2) :
    Integrable (fun z : ℝ ↦ Real.exp (α * z ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have heq : (fun z : ℝ ↦ Real.exp (α * z ^ 2) * (gaussianPDF 0 1 z).toReal) =
      fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - α) * z ^ 2) := by
    ext z
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), gaussianPDFReal_def]
    dsimp only; simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq]; exact (integrable_exp_neg_mul_sq (by linarith : 0 < 1 / 2 - α)).const_mul _

private lemma exp_bolthausenHamiltonian_mul_exp {N : ℕ} (β m : ℝ) (g : Fin N × Fin N → ℝ)
    (σ τ : Fin N → Bool) :
    Real.exp (bolthausenHamiltonian β m g σ) * Real.exp (bolthausenHamiltonian β m g τ) =
      Real.exp (∑ p : Fin N × Fin N, ((β / Real.sqrt 2) * ((isingSpin (σ p.1) - m) *
          (isingSpin (σ p.2) - m) + (isingSpin (τ p.1) - m) * (isingSpin (τ p.2) - m))) * g p) *
        Real.exp (-((β ^ 2 / (4 * (N : ℝ))) * ∑ p : Fin N × Fin N,
          ((isingSpin (σ p.1) - m) ^ 2 * (isingSpin (σ p.2) - m) ^ 2 +
            (isingSpin (τ p.1) - m) ^ 2 * (isingSpin (τ p.2) - m) ^ 2))) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [bolthausenHamiltonian_def]
  rw [sub_add_sub_comm, ← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib]
  have h1 : (∑ x : Fin N × Fin N, ((β / Real.sqrt 2) * g x * (isingSpin (σ x.1) - m) *
      (isingSpin (σ x.2) - m) + (β / Real.sqrt 2) * g x * (isingSpin (τ x.1) - m) *
      (isingSpin (τ x.2) - m))) = ∑ p : Fin N × Fin N, ((β / Real.sqrt 2) *
      ((isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m) +
        (isingSpin (τ p.1) - m) * (isingSpin (τ p.2) - m))) * g p :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma integrable_exp_bolthausenHamiltonian_mul_exp (N : ℕ) (β m : ℝ)
    (σ τ : Fin N → Bool) :
    Integrable (fun g ↦ Real.exp (bolthausenHamiltonian β m g σ) *
      Real.exp (bolthausenHamiltonian β m g τ)) (bolthausenCouplingMeasure N) := by
  simp_rw [exp_bolthausenHamiltonian_mul_exp]
  exact (integrable_exp_sum_bolthausenCouplingMeasure N _).mul_const _

private lemma bolthausenPartition_sq_eq (N : ℕ) (β m : ℝ) (g : Fin N × Fin N → ℝ) :
    (bolthausenPartition N β m g) ^ 2 = ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
      (bolthausenSpinWeight N m σ * bolthausenSpinWeight N m τ) *
        (Real.exp (bolthausenHamiltonian β m g σ) * Real.exp (bolthausenHamiltonian β m g τ)) := by
  rw [sq, bolthausenPartition_eq_sum, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring

private lemma integrable_bolthausenPartition (N : ℕ) (β m : ℝ) :
    Integrable (bolthausenPartition N β m) (bolthausenCouplingMeasure N) := by
  change Integrable (fun g ↦ bolthausenPartition N β m g) (bolthausenCouplingMeasure N)
  simp_rw [bolthausenPartition_eq_sum]; refine integrable_finsetSum _ fun σ _ ↦ ?_
  have heq (g : Fin N × Fin N → ℝ) : Real.exp (bolthausenHamiltonian β m g σ) =
      Real.exp (∑ p : Fin N × Fin N,
        ((β / Real.sqrt 2) * (isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m)) * g p) *
        Real.exp (-((β ^ 2 / (4 * (N : ℝ))) *
          ∑ p : Fin N × Fin N, (isingSpin (σ p.1) - m) ^ 2 * (isingSpin (σ p.2) - m) ^ 2)) := by
    rw [bolthausenHamiltonian_def, sub_eq_add_neg, Real.exp_add]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [heq]; exact ((integrable_exp_sum_bolthausenCouplingMeasure N _).mul_const _).const_mul _

private lemma single_site_centered_overlap_mgf_le {m : ℝ} (hm : m ∈ Set.Icc (-1) 1) (t : ℝ) :
    (∑ a : Bool, ∑ b : Bool, ((1 + m * isingSpin a) / 2) * ((1 + m * isingSpin b) / 2) *
      Real.exp (t * ((isingSpin a - m) * (isingSpin b - m)))) ≤ Real.exp (16 * t ^ 2 / 2) := by
  let W : (Fin 1 → Bool) × (Fin 1 → Bool) → ℝ := fun p ↦
    (isingSpin (p.1 0) - m) * (isingSpin (p.2 0) - m)
  have huniv1 : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by
    ext τ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h : τ 0
    · right; ext i; rw [Fin.eq_zero i]; exact h
    · left; ext i; rw [Fin.eq_zero i]; exact h
  have hne1 : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦
    Bool.noConfusion (congrFun h 0)
  have hW_int :
      (∫ p, W p ∂((bolthausenBaseMeasure 1 m hm).prod (bolthausenBaseMeasure 1 m hm))) = 0 := by
    rw [integral_prod _ (Integrable.of_finite)]
    have hinner (σ : Fin 1 → Bool) :
        (∫ τ, (isingSpin (σ 0) - m) * (isingSpin (τ 0) - m) ∂bolthausenBaseMeasure 1 m hm) = 0 := by
      rw [integral_const_mul, integral_bolthausenBaseMeasure, huniv1, Finset.sum_pair hne1]
      have h0 : bolthausenSpinWeight 1 m (fun _ ↦ true) * (isingSpin true - m) +
          bolthausenSpinWeight 1 m (fun _ ↦ false) * (isingSpin false - m) = 0 := by
        simp [bolthausenSpinWeight_def]; ring
      rw [h0, mul_zero]
    simp [W, hinner]
  have hsubG := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -4) (b := 4)
    (μ := (bolthausenBaseMeasure 1 m hm).prod (bolthausenBaseMeasure 1 m hm))
    (Measurable.of_discrete.aemeasurable) (.of_forall fun p ↦ by
      have h1 : |isingSpin (p.1 0) - m| ≤ 2 := by
        rw [abs_le]; cases p.1 0 <;> simp <;> constructor <;> linarith [hm.1, hm.2]
      have h2 : |isingSpin (p.2 0) - m| ≤ 2 := by
        rw [abs_le]; cases p.2 0 <;> simp <;> constructor <;> linarith [hm.1, hm.2]
      have habs : |W p| ≤ 4 := by
        dsimp [W]; rw [abs_mul]
        nlinarith [abs_nonneg (isingSpin (p.1 0) - m), abs_nonneg (isingSpin (p.2 0) - m)]
      exact abs_le.mp habs) hW_int
  have hc : (‖(4 : ℝ) - (-4)‖₊ / 2) ^ 2 = (16 : ℝ≥0) := by
    ext; simp [show (4 : ℝ) - (-4) = 8 by norm_num]; norm_num
  rw [hc] at hsubG; have hmgf := hsubG.mgf_le t
  rw [mgf, integral_prod _ (Integrable.of_finite)] at hmgf
  simp_rw [integral_bolthausenBaseMeasure, huniv1, Finset.sum_pair hne1] at hmgf
  simpa [W, bolthausenSpinWeight_def, Fintype.sum_bool, mul_add, mul_assoc] using hmgf

private lemma integral_bolthausenPartition_sq_le {m β : ℝ} (hm : m ∈ Set.Icc (-1) 1)
    (hβ : 16 * β ^ 2 < 1) {N : ℕ} (hN : N ≠ 0) :
    (∫ g, (bolthausenPartition N β m g) ^ 2 ∂bolthausenCouplingMeasure N) ≤
      ∫ z : ℝ, Real.exp (8 * β ^ 2 * z ^ 2) ∂gaussianReal 0 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let d (σ τ : Fin N → Bool) (i : Fin N) : ℝ := (isingSpin (σ i) - m) * (isingSpin (τ i) - m)
  have hpair (σ τ : Fin N → Bool) :
      (∫ g, Real.exp (bolthausenHamiltonian β m g σ) *
        Real.exp (bolthausenHamiltonian β m g τ) ∂bolthausenCouplingMeasure N) =
      Real.exp ((β ^ 2 / (2 * (N : ℝ))) * (∑ i : Fin N, d σ τ i) ^ 2) := by
    simp_rw [exp_bolthausenHamiltonian_mul_exp]
    rw [integral_mul_const, integral_exp_sum_bolthausenCouplingMeasure hN, ← Real.exp_add]; congr 1
    have hsq_p (p : Fin N × Fin N) :
        ((β / Real.sqrt 2) * ((isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m) +
          (isingSpin (τ p.1) - m) * (isingSpin (τ p.2) - m))) ^ 2 =
        (β ^ 2 / 2) * ((isingSpin (σ p.1) - m) ^ 2 * (isingSpin (σ p.2) - m) ^ 2 +
          (isingSpin (τ p.1) - m) ^ 2 * (isingSpin (τ p.2) - m) ^ 2 +
          2 * d σ τ p.1 * d σ τ p.2) := by
      dsimp [d]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    simp_rw [hsq_p, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h2sum : (∑ p : Fin N × Fin N, 2 * d σ τ p.1 * d σ τ p.2) =
        2 * (∑ i : Fin N, d σ τ i) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [sq, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    rw [h2sum]; ring
  have hsecond : (∫ g, (bolthausenPartition N β m g) ^ 2 ∂bolthausenCouplingMeasure N) =
      ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
        bolthausenSpinWeight N m σ * bolthausenSpinWeight N m τ *
          Real.exp ((β ^ 2 / (2 * (N : ℝ))) * (∑ i : Fin N, d σ τ i) ^ 2) := by
    simp_rw [bolthausenPartition_sq_eq]
    rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
      (integrable_exp_bolthausenHamiltonian_mul_exp N β m σ τ).const_mul _]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_finsetSum _ fun τ _ ↦
      (integrable_exp_bolthausenHamiltonian_mul_exp N β m σ τ).const_mul _]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [integral_const_mul, hpair σ τ]
  let v : ℝ≥0 := ⟨β ^ 2 / (N : ℝ), by positivity⟩
  have hmgf_gau (x : ℝ) : Real.exp ((β ^ 2 / (2 * (N : ℝ))) * x ^ 2) =
      ∫ t : ℝ, Real.exp (t * x) ∂gaussianReal 0 v := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) x
    simp only [mgf, zero_mul, zero_add] at h
    rw [show (∫ t : ℝ, Real.exp (t * x) ∂gaussianReal 0 v) = Real.exp ((v : ℝ) * x ^ 2 / 2) by
      simpa only [mul_comm _ x] using h]; congr 1
    change (β ^ 2 / (2 * (N : ℝ))) * x ^ 2 = (β ^ 2 / (N : ℝ)) * x ^ 2 / 2; ring
  let e : (Fin N → Bool × Bool) ≃ (Fin N → Bool) × (Fin N → Bool) :=
    ⟨fun ω ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2), fun p i ↦ (p.1 i, p.2 i),
      fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let w (a b : Bool) : ℝ := ((1 + m * isingSpin a) / 2) * ((1 + m * isingSpin b) / 2)
  have hsum_t (t : ℝ) : (∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
      bolthausenSpinWeight N m σ * bolthausenSpinWeight N m τ *
        Real.exp (t * ∑ i : Fin N, d σ τ i)) ≤ Real.exp (8 * (N : ℝ) * t ^ 2) := by
    have hrew : (∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
        bolthausenSpinWeight N m σ * bolthausenSpinWeight N m τ *
          Real.exp (t * ∑ i : Fin N, d σ τ i)) =
        ∑ ω : Fin N → Bool × Bool, ∏ i : Fin N,
          (w (ω i).1 (ω i).2 *
            Real.exp (t * ((isingSpin (ω i).1 - m) * (isingSpin (ω i).2 - m)))) := by
      rw [← Fintype.sum_prod_type (f := fun p : (Fin N → Bool) × (Fin N → Bool) ↦
        bolthausenSpinWeight N m p.1 * bolthausenSpinWeight N m p.2 *
          Real.exp (t * ∑ i : Fin N, d p.1 p.2 i)), ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [e, Equiv.coe_fn_mk, w, d, bolthausenSpinWeight_def, Finset.mul_sum, Real.exp_sum,
        ← Finset.prod_mul_distrib]
    rw [hrew, ← Fintype.prod_sum (fun (_ : Fin N) (ab : Bool × Bool) ↦
      w ab.1 ab.2 * Real.exp (t * ((isingSpin ab.1 - m) * (isingSpin ab.2 - m))))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsite : (∑ ab : Bool × Bool,
        w ab.1 ab.2 * Real.exp (t * ((isingSpin ab.1 - m) * (isingSpin ab.2 - m)))) ≤
        Real.exp (16 * t ^ 2 / 2) := by
      simpa [w, Fintype.sum_prod_type] using single_site_centered_overlap_mgf_le hm t
    calc (∑ ab : Bool × Bool, w ab.1 ab.2 *
            Real.exp (t * ((isingSpin ab.1 - m) * (isingSpin ab.2 - m)))) ^ N
        ≤ (Real.exp (16 * t ^ 2 / 2)) ^ N := by
          gcongr; exact Finset.sum_nonneg fun (ab : Bool × Bool) _ ↦ by
            have ha : 0 ≤ (1 + m * isingSpin ab.1) / 2 := by
              cases ab.1 <;> simp <;> linarith [hm.1, hm.2]
            have hb : 0 ≤ (1 + m * isingSpin ab.2) / 2 := by
              cases ab.2 <;> simp <;> linarith [hm.1, hm.2]
            dsimp [w]; positivity
      _ = Real.exp (8 * (N : ℝ) * t ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]; congr 1; · ring
    · apply NNReal.eq; simp [Real.sq_sqrt v.coe_nonneg]
  have hquad (z : ℝ) : 8 * (N : ℝ) * (Real.sqrt (v : ℝ) * z) ^ 2 = 8 * β ^ 2 * z ^ 2 := by
    rw [mul_pow, Real.sq_sqrt v.coe_nonneg]
    change 8 * (N : ℝ) * ((β ^ 2 / (N : ℝ)) * z ^ 2) = 8 * β ^ 2 * z ^ 2; field_simp [hNne]
  have hcont_gau_v : Continuous fun t : ℝ ↦ Real.exp (8 * (N : ℝ) * t ^ 2) := by fun_prop
  have hint_gau_v : Integrable (fun t : ℝ ↦ Real.exp (8 * (N : ℝ) * t ^ 2)) (gaussianReal 0 v) := by
    rw [← hmap, integrable_map_measure hcont_gau_v.aestronglyMeasurable (by fun_prop)]
    exact (integrable_exp_mul_sq_gaussianReal (by linarith : 8 * β ^ 2 < 1 / 2)).congr
      (.of_forall fun z ↦ congrArg Real.exp (hquad z).symm)
  have hscale : (∫ t : ℝ, Real.exp (8 * (N : ℝ) * t ^ 2) ∂gaussianReal 0 v) =
      ∫ z : ℝ, Real.exp (8 * β ^ 2 * z ^ 2) ∂gaussianReal 0 1 := by
    rw [← hmap, integral_map (by fun_prop) hcont_gau_v.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun z ↦ congrArg Real.exp (hquad z))
  have hint_t (σ τ : Fin N → Bool) : Integrable (fun t : ℝ ↦ bolthausenSpinWeight N m σ *
      bolthausenSpinWeight N m τ * Real.exp (t * ∑ i : Fin N, d σ τ i)) (gaussianReal 0 v) :=
    ((integrable_exp_mul_gaussianReal (∑ i : Fin N, d σ τ i) (μ := 0) (v := v)).const_mul
      (bolthausenSpinWeight N m σ * bolthausenSpinWeight N m τ)).congr
      (.of_forall fun t ↦ by dsimp only; rw [mul_comm t])
  rw [hsecond]; simp_rw [hmgf_gau, ← integral_const_mul]
  have hswap : (∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool, ∫ t : ℝ, bolthausenSpinWeight N m σ *
      bolthausenSpinWeight N m τ * Real.exp (t * ∑ i : Fin N, d σ τ i) ∂gaussianReal 0 v) =
      ∫ t : ℝ, (∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool, bolthausenSpinWeight N m σ *
        bolthausenSpinWeight N m τ * Real.exp (t * ∑ i : Fin N, d σ τ i)) ∂gaussianReal 0 v := by
    simp_rw [← integral_finsetSum _ fun τ _ ↦ hint_t _ τ]
    exact (integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint_t σ τ).symm
  rw [hswap, ← hscale]
  exact integral_mono
    (integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint_t σ τ)
    hint_gau_v hsum_t

/-- Annealed and second-moment free-energy limits at high temperature: for every $m \in [-1, 1]$
and $\beta \in \mathbb{R}$ with $16 \beta^2 < 1$, both
$\frac{1}{N} \log \mathbb{E}[Z_{N,\beta,m}]$ and $\frac{1}{N} \log \mathbb{E}[Z_{N,\beta,m}^2]$
converge to $0$ as $N \to \infty$. -/
theorem tendsto_annealed_and_second_moment_freeEnergy_of_sq_lt {m β : ℝ}
    (hm : m ∈ Set.Icc (-1) 1) (hβ : 16 * β ^ 2 < 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (∫ g, bolthausenPartition N β m g
      ∂bolthausenCouplingMeasure N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (∫ g, (bolthausenPartition N β m g) ^ 2
      ∂bolthausenCouplingMeasure N)) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    rw [integral_bolthausenPartition hN, Real.log_one, mul_zero]
  · let C : ℝ := ∫ z : ℝ, Real.exp (8 * β ^ 2 * z ^ 2) ∂gaussianReal 0 1
    have hC_ge : (1 : ℝ) ≤ C := by
      calc (1 : ℝ) = ∫ _z : ℝ, (1 : ℝ) ∂gaussianReal 0 1 := by simp
        _ ≤ C := integral_mono (integrable_const 1)
            (integrable_exp_mul_sq_gaussianReal (by linarith))
            fun _ ↦ Real.one_le_exp (by positivity)
    have hlim_hi : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log C) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
    · filter_upwards [eventually_ne_atTop 0] with N hN
      have hZ_memLp : MemLp (bolthausenPartition N β m) 2 (bolthausenCouplingMeasure N) := by
        rw [memLp_two_iff_integrable_sq
          (continuous_bolthausenPartition N β m).aestronglyMeasurable]
        simp_rw [bolthausenPartition_sq_eq]
        exact integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
          (integrable_exp_bolthausenHamiltonian_mul_exp N β m σ τ).const_mul _
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_const (1 : ℝ)) hZ_memLp
      simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul,
        integral_bolthausenPartition hN] at hcs
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Real.log_nonneg hcs)
    · filter_upwards [eventually_ne_atTop 0] with N hN
      have hZ_memLp : MemLp (bolthausenPartition N β m) 2 (bolthausenCouplingMeasure N) := by
        rw [memLp_two_iff_integrable_sq
          (continuous_bolthausenPartition N β m).aestronglyMeasurable]
        simp_rw [bolthausenPartition_sq_eq]
        exact integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
          (integrable_exp_bolthausenHamiltonian_mul_exp N β m σ τ).const_mul _
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_const (1 : ℝ)) hZ_memLp
      simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul,
        integral_bolthausenPartition hN] at hcs
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith) (integral_bolthausenPartition_sq_le hm hβ hN))
        (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- High-temperature replica-symmetric regime: for every $m \in (-1, 1)$ and $\beta \ge 0$ with
$16 \beta^2 < 1$, the inverse temperature $\beta$ lies in $\mathrm{HT}_m$. -/
theorem mem_bolthausenHighTempSet_of_sq_lt {m β : ℝ} (hm : m ∈ Set.Ioo (-1) 1)
    (hβ0 : 0 ≤ β) (hβ : 16 * β ^ 2 < 1) : β ∈ bolthausenHighTempSet m := by
  refine ⟨hβ0, ?_⟩
  by_cases hβ_eq : β = 0; · simp [hβ_eq]
  have hm' : m ∈ Set.Icc (-1) 1 := ⟨hm.1.le, hm.2.le⟩
  let F : ℕ → ℝ := fun N ↦
    ∫ g, (N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) ∂bolthausenCouplingMeasure N
  have hF_nonpos {N : ℕ} (hN : N ≠ 0) : F N ≤ 0 := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    dsimp [F]; rw [integral_const_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hNpos.le) ?_
    have hlog_le := integral_mono (integrable_log_bolthausenPartition hm' N β)
      ((integrable_bolthausenPartition N β m).sub (integrable_const 1))
      fun g ↦ Real.log_le_sub_one_of_pos (bolthausenPartition_pos hm' N β g)
    dsimp only [Pi.sub_apply] at hlog_le
    rw [integral_sub (integrable_bolthausenPartition N β m) (integrable_const 1),
      integral_bolthausenPartition hN, integral_const, smul_eq_mul, mul_one, probReal_univ,
      sub_self] at hlog_le
    exact hlog_le
  let C : ℝ := ∫ z : ℝ, Real.exp (8 * β ^ 2 * z ^ 2) ∂gaussianReal 0 1
  have hC_pos : 0 < C := by
    have h1 : (1 : ℝ) ≤ C := by
      calc (1 : ℝ) = ∫ _z : ℝ, (1 : ℝ) ∂gaussianReal 0 1 := by simp
        _ ≤ C := integral_mono (integrable_const 1)
            (integrable_exp_mul_sq_gaussianReal (by linarith))
            fun _ ↦ Real.one_le_exp (by positivity)
    linarith
  have hpz {N : ℕ} (hN : N ≠ 0) : 1 / (4 * C) ≤
      (bolthausenCouplingMeasure N).real {g | 1 / 2 ≤ bolthausenPartition N β m g} := by
    let μ := bolthausenCouplingMeasure N; let Z := bolthausenPartition N β m
    let A : Set (Fin N × Fin N → ℝ) := {g | 1 / 2 ≤ Z g}
    have hZ_cont : Continuous Z := continuous_bolthausenPartition N β m
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const hZ_cont.measurable
    have hZ_int : Integrable Z μ := integrable_bolthausenPartition N β m
    have hZ_memLp : MemLp Z 2 μ := by
      rw [memLp_two_iff_integrable_sq hZ_cont.aestronglyMeasurable]
      simp_rw [Z, bolthausenPartition_sq_eq]
      exact integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
        (integrable_exp_bolthausenHamiltonian_mul_exp N β m σ τ).const_mul _
    have hsplit : (∫ g, Z g ∂μ) = (∫ g, A.indicator Z g ∂μ) + (∫ g, Aᶜ.indicator Z g ∂μ) := by
      rw [← integral_add (hZ_int.indicator hA_meas) (hZ_int.indicator hA_meas.compl)]
      exact integral_congr_ae (.of_forall fun g ↦ by by_cases hg : g ∈ A <;> simp [hg])
    have hcompl_le : (∫ g, Aᶜ.indicator Z g ∂μ) ≤ 1 / 2 := by
      calc (∫ g, Aᶜ.indicator Z g ∂μ) ≤ ∫ _g, (1 / 2 : ℝ) ∂μ :=
            integral_mono (hZ_int.indicator hA_meas.compl) (integrable_const _) fun g ↦ by
              by_cases hg : g ∈ A; · simp [hg]
              · have hnot : g ∉ A := hg; simp only [A, Set.mem_ofPred_eq, not_le] at hg
                rw [Set.indicator_of_mem (Set.mem_compl hnot)]; exact hg.le
        _ = 1 / 2 := by simp
    have hmain_ge : 1 / 2 ≤ ∫ g, A.indicator Z g ∂μ := by
      have h1 : (∫ g, Z g ∂μ) = 1 := integral_bolthausenPartition hN β m; linarith
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      ((memLp_const (1 : ℝ)).indicator hA_meas.nullMeasurableSet) hZ_memLp
    have hmul_eq : (∫ g, A.indicator (fun _ ↦ (1 : ℝ)) g * Z g ∂μ) = ∫ g, A.indicator Z g ∂μ :=
      integral_congr_ae (.of_forall fun g ↦ by by_cases hg : g ∈ A <;> simp [hg])
    have hind_sq : (∫ g, A.indicator (fun _ ↦ (1 : ℝ)) g ^ 2 ∂μ) = μ.real A := by
      have hpt : (fun g ↦ A.indicator (fun _ ↦ (1 : ℝ)) g ^ 2) = A.indicator (fun _ ↦ (1 : ℝ)) := by
        ext g; by_cases hg : g ∈ A <;> simp [hg]
      rw [hpt, integral_indicator hA_meas]; simp [measureReal_def]
    rw [hmul_eq, hind_sq] at hcs
    have hsq_ge : (1 / 4 : ℝ) ≤ μ.real A * C := by
      have h1 : (1 / 4 : ℝ) ≤ (∫ g, A.indicator Z g ∂μ) ^ 2 := by nlinarith
      have h2 : μ.real A * (∫ g, Z g ^ 2 ∂μ) ≤ μ.real A * C :=
        mul_le_mul_of_nonneg_left (integral_bolthausenPartition_sq_le hm' hβ hN) measureReal_nonneg
      linarith
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [Metric.tendsto_atTop]; intro η hη
  have hlim := tendsto_const_mul_exp_neg_mul_div_nat 2 ((η / 2) ^ 2) (16 * β ^ 2)
    (by positivity) (by positivity)
  have hlog2 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log 2) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.mul_const (Real.log 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ne_atTop 0).and
      ((hlim.eventually (eventually_lt_nhds (by positivity : 0 < 1 / (4 * C)))).and
        (hlog2.eventually (eventually_le_nhds (by positivity : 0 < η / 2)))))
  refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨hN0, hconc_lt, hlog2_le⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  let μ := bolthausenCouplingMeasure N
  let A : Set (Fin N × Fin N → ℝ) := {g | 1 / 2 ≤ bolthausenPartition N β m g}
  let B : Set (Fin N × Fin N → ℝ) :=
    {g | η / 2 ≤ |(N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) - F N|}
  have hB_lt : μ.real B < μ.real A :=
    (measureReal_abs_log_bolthausenPartition_sub_integral_ge_le hm hN0 hβ_eq
      (half_pos hη).le).trans_lt (hconc_lt.trans_le (hpz hN0))
  have hex : ∃ g, g ∈ A ∧ g ∉ B := by
    by_contra! hall; linarith [measureReal_mono (μ := μ) (show A ⊆ B from hall)]
  obtain ⟨g, hgA, hgB⟩ := hex
  simp only [A, B, Set.mem_ofPred_eq, not_le] at hgA hgB
  have hlog_ge : -(N : ℝ)⁻¹ * Real.log 2 ≤ (N : ℝ)⁻¹ * Real.log (bolthausenPartition N β m g) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hgA
    rw [one_div, Real.log_inv] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)]
  have habs := abs_lt.mp hgB; rw [Real.dist_eq, sub_zero, abs_lt]
  refine ⟨by linarith [hF_nonpos hN0], by linarith [hF_nonpos hN0]⟩

end Papers.arxiv_2412_04336
