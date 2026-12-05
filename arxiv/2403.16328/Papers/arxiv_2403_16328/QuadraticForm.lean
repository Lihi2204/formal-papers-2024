module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2403_16328.Basic
public import Papers.arxiv_2403_16328.EigenWeights
public import Papers.arxiv_2403_16328.GaussianDampingCLT
public import Papers.arxiv_2403_16328.Levy
public import Papers.arxiv_2403_16328.QuadraticEigenDecomp
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Uniform-over-Dimension Quadratic-Form Limit Theorems

Uniform-over-dimension weak convergence of centered, uncentered, and unscaled quadratic forms of
normalized empirical sums to weighted `χ²₁` series, for single i.i.d. samples (Lemma
`\label{lemma_gaussian}`) and `K` independent groups (supporting Theorem `\label{thm:1}`) from
`arXiv:2403.16328` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16328.multiGroupNormSqStat`, `multiGroupNormSqStatUncentered`,
  `sum_integral_inner_mul_eq_of_sum_covMatrix`: `K`-group quadratic-form statistics and eigenbasis
  orthogonality for sums of group covariance matrices.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_sampleMeanNormSqStat`,
  `tendstoUniformlyInDistributionRV_sampleMeanNormSqStatUnscaled`,
  `tendstoUniformlyInDistributionRV_sampleMeanNormSqStatUncentered`: single-sample quadratic-form
  limit theorems.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_multiGroupNormSqStat`,
  `tendstoUniformlyInDistributionRV_multiGroupNormSqStatUncentered`: `K`-group quadratic-form limit
  theorems.

## Formalization Notes

In `arXiv:2403.16328`, Lemma `\label{lemma_gaussian}` displays normalization by `(∑_k δ_k²)^{1/2}`
(variance `2`), whereas its proof normalizes by `(2 ∑_k δ_k²)^{1/2}` (unit variance). Both hold as
`√2` cancels identically; both forms are exported here.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

private instance isProbabilityMeasure_chiSquaredOne :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one

private lemma isProb_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → E} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

private lemma bddAbove_norm_charFun_sub {ι : Type*} (P Q : ι → Measure ℝ) [∀ p,
    IsProbabilityMeasure (P p)] [∀ p, IsProbabilityMeasure (Q p)] (t : ℝ) :
    BddAbove (range fun p : ι ↦ ‖charFun (P p) t - charFun (Q p) t‖) := by
  refine ⟨2, ?_⟩; rintro _ ⟨p, rfl⟩; exact (norm_sub_le _ _).trans ((add_le_add
    (norm_charFun_le_one t) (norm_charFun_le_one t)).trans_eq (by norm_num))

private lemma tendsto_sup_zero_of_forall_eps {ι : Type*} {f : ℕ → ι → ℝ} (hf_nn : ∀ n p, 0 ≤ f n
    p) (hf_bdd : ∀ n, BddAbove (range (f n)))
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p : ι, f n p < ε) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι, f n p) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩; by_cases hι : Nonempty ι
  · have hnn : 0 ≤ ⨆ p : ι, f n p := (hf_nn n hι.some).trans (le_ciSup (hf_bdd n) hι.some)
    simpa [Real.dist_eq, abs_of_nonneg hnn] using (ciSup_le fun p ↦ (hN n hn p).le).trans_lt
      (half_lt_self hε)
  · rw [not_nonempty_iff] at hι; simpa [Real.dist_eq] using hε

/-! ### 1. Multi-Group Quadratic-Form Statistics and Covariance Decomposition -/

section MultiGroupStats

/-- Centered quadratic-form statistic of a `K`-group normalized empirical sum, scaled by
`√(2 * ∑ k, (δ k) ^ 2)`. -/
def multiGroupNormSqStat {K m : ℕ} {α : Fin K → Type*} (nk : Fin K → ℕ)
    (Ψ : (r : Fin K) → α r → EuclideanSpace ℝ (Fin m)) (δ : Fin m → ℝ)
    (Y : (r : Fin K) → Fin (nk r) → α r) : ℝ :=
  (‖∑ r : Fin K, (√(nk r : ℝ))⁻¹ • ∑ j : Fin (nk r), Ψ r (Y r j)‖ ^ 2 - ∑ k : Fin m, δ k) /
    √(2 * ∑ k : Fin m, (δ k) ^ 2)

/-- Definitional unfolding of `multiGroupNormSqStat`. -/
theorem multiGroupNormSqStat_def {K m : ℕ} {α : Fin K → Type*} (nk : Fin K → ℕ) (Ψ : (r : Fin K) →
    α r → EuclideanSpace ℝ (Fin m)) (δ : Fin m → ℝ) (Y : (r : Fin K) → Fin (nk r) → α r) :
    multiGroupNormSqStat nk Ψ δ Y =
      (‖∑ r : Fin K, (√(nk r : ℝ))⁻¹ • ∑ j : Fin (nk r), Ψ r (Y r j)‖ ^ 2 - ∑ k : Fin m, δ k) /
        √(2 * ∑ k : Fin m, (δ k) ^ 2) := by rfl

/-- Uncentered quadratic-form statistic of a `K`-group normalized empirical sum, scaled by
`√(2 * ∑ k, (δ k) ^ 2)`. -/
def multiGroupNormSqStatUncentered {K m : ℕ} {α : Fin K → Type*} (nk : Fin K → ℕ)
    (Ψ : (r : Fin K) → α r → EuclideanSpace ℝ (Fin m)) (δ : Fin m → ℝ)
    (Y : (r : Fin K) → Fin (nk r) → α r) : ℝ :=
  ‖∑ r : Fin K, (√(nk r : ℝ))⁻¹ • ∑ j : Fin (nk r), Ψ r (Y r j)‖ ^ 2 / √(2 * ∑ k : Fin m, (δ k) ^ 2)

/-- Definitional unfolding of `multiGroupNormSqStatUncentered`. -/
theorem multiGroupNormSqStatUncentered_def {K m : ℕ} {α : Fin K → Type*} (nk : Fin K → ℕ) (Ψ : (r
    : Fin K) → α r → EuclideanSpace ℝ (Fin m)) (δ : Fin m → ℝ)
    (Y : (r : Fin K) → Fin (nk r) → α r) :
    multiGroupNormSqStatUncentered nk Ψ δ Y =
      ‖∑ r : Fin K, (√(nk r : ℝ))⁻¹ • ∑ j : Fin (nk r), Ψ r (Y r j)‖ ^ 2 /
        √(2 * ∑ k : Fin m, (δ k) ^ 2) := by rfl

/-- Exact centering relation between `multiGroupNormSqStat` and `multiGroupNormSqStatUncentered`. -/
theorem multiGroupNormSqStat_eq_sub {K m : ℕ} {α : Fin K → Type*} (nk : Fin K → ℕ) (Ψ : (r : Fin
    K) → α r → EuclideanSpace ℝ (Fin m)) (δ : Fin m → ℝ) (Y : (r : Fin K) → Fin (nk r) → α r) :
    multiGroupNormSqStat nk Ψ δ Y =
      multiGroupNormSqStatUncentered nk Ψ δ Y - ∑ k : Fin m, normalizedWeights δ k := by
  rw [multiGroupNormSqStat_def, multiGroupNormSqStatUncentered_def, sum_normalizedWeights_eq,
    sub_div]

/-- Measurability of `multiGroupNormSqStat` when each group feature map `Ψ r` is measurable. -/
theorem measurable_multiGroupNormSqStat {K m : ℕ} {α : Fin K → Type*} [∀ r, MeasurableSpace (α r)]
    (nk : Fin K → ℕ) {Ψ : (r : Fin K) → α r → EuclideanSpace ℝ (Fin m)}
    (hΨ : ∀ r, Measurable (Ψ r)) (δ : Fin m → ℝ) : Measurable (multiGroupNormSqStat nk Ψ δ) := by
  unfold multiGroupNormSqStat; refine (((Finset.measurable_sum Finset.univ fun r _ ↦
    ?_).norm.pow_const 2).sub measurable_const).div_const _
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
    (hΨ r).comp ((measurable_pi_apply j).comp (measurable_pi_apply r))).const_smul (√(nk r : ℝ))⁻¹

/-- Measurability of `multiGroupNormSqStatUncentered` when each `Ψ r` is measurable. -/
theorem measurable_multiGroupNormSqStatUncentered {K m : ℕ} {α : Fin K → Type*}
    [∀ r, MeasurableSpace (α r)] (nk : Fin K → ℕ)
    {Ψ : (r : Fin K) → α r → EuclideanSpace ℝ (Fin m)} (hΨ : ∀ r, Measurable (Ψ r))
    (δ : Fin m → ℝ) : Measurable (multiGroupNormSqStatUncentered nk Ψ δ) := by
  rw [show multiGroupNormSqStatUncentered nk Ψ δ = fun Y ↦ multiGroupNormSqStat nk Ψ δ Y + ∑ k :
    Fin m, normalizedWeights δ k from funext fun Y ↦ by
      linarith [multiGroupNormSqStat_eq_sub nk Ψ δ Y]]
  exact (measurable_multiGroupNormSqStat nk hΨ δ).add_const _

private lemma aemeasurable_multiGroupNormSqStat {K m : ℕ} {α : Fin K → Type*} [∀ r,
    MeasurableSpace (α r)] (nk : Fin K → ℕ) {ν : (r : Fin K) → Measure (α r)} [∀ r,
    IsProbabilityMeasure (ν r)] {Ψ : (r : Fin K) → α r → EuclideanSpace ℝ (Fin m)} (hΨ : ∀ r,
    AEMeasurable (Ψ r) (ν r)) (δ : Fin m → ℝ) :
    AEMeasurable (multiGroupNormSqStat nk Ψ δ)
      (Measure.pi fun r : Fin K ↦ Measure.pi fun _ : Fin (nk r) ↦ ν r) := by
  obtain ⟨Ψ', hΨ'_meas, hΨ'_ae⟩ : ∃ Ψ' : (r : Fin K) → α r → EuclideanSpace ℝ (Fin m), (∀ r,
    Measurable (Ψ' r)) ∧ (∀ r, Ψ' r =ᵐ[ν r] Ψ r) := ⟨fun r ↦ (hΨ r).mk (Ψ r), fun r ↦ (hΨ
    r).measurable_mk, fun r ↦ (hΨ r).ae_eq_mk.symm⟩
  refine (measurable_multiGroupNormSqStat nk hΨ'_meas δ).aemeasurable.congr ?_
  have hall : ∀ᵐ Y ∂(Measure.pi fun r : Fin K ↦ Measure.pi fun _ : Fin (nk r) ↦ ν r), ∀ (r : Fin
    K) (j : Fin (nk r)), Ψ' r (Y r j) = Ψ r (Y r j) := ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun j
    ↦ ((measurePreserving_eval (fun _ : Fin (nk r) ↦ ν r) j).comp (measurePreserving_eval (fun r'
    : Fin K ↦ Measure.pi fun _ : Fin (nk r') ↦ ν r') r)).quasiMeasurePreserving.ae (hΨ'_ae r)
  filter_upwards [hall] with Y hY; simp only [multiGroupNormSqStat_def]; simp_rw [hY]

private lemma aemeasurable_multiGroupNormSqStatUncentered {K m : ℕ} {α : Fin K → Type*} [∀ r,
    MeasurableSpace (α r)] (nk : Fin K → ℕ) {ν : (r : Fin K) → Measure (α r)} [∀ r,
    IsProbabilityMeasure (ν r)] {Ψ : (r : Fin K) → α r → EuclideanSpace ℝ (Fin m)} (hΨ : ∀ r,
    AEMeasurable (Ψ r) (ν r)) (δ : Fin m → ℝ) :
    AEMeasurable (multiGroupNormSqStatUncentered nk Ψ δ)
      (Measure.pi fun r : Fin K ↦ Measure.pi fun _ : Fin (nk r) ↦ ν r) := by
  rw [show multiGroupNormSqStatUncentered nk Ψ δ = fun Y ↦ multiGroupNormSqStat nk Ψ δ Y + ∑ k :
    Fin m, normalizedWeights δ k from funext fun Y ↦ by
      linarith [multiGroupNormSqStat_eq_sub nk Ψ δ Y]]
  exact (aemeasurable_multiGroupNormSqStat nk hΨ δ).add_const _

/-- Eigenbasis second-moment orthogonality and eigenvalue nonnegativity when the sum of group
pushforward covariance matrices equals `S_mat` with eigenpairs `(b k, δ k)`. -/
theorem sum_integral_inner_mul_eq_of_sum_covMatrix {K m : ℕ} {α : Fin K → Type*} [∀ r,
    MeasurableSpace (α r)] {ν : (r : Fin K) → Measure (α r)} [∀ r, IsProbabilityMeasure (ν r)] {Ψ
    : (r : Fin K) → α r → EuclideanSpace ℝ (Fin m)} (h2 : ∀ r, MemLp (Ψ r) 2 (ν r)) (hmean : ∀ r,
    ∫ x, Ψ r x ∂(ν r) = 0) {S_mat : Matrix (Fin m) (Fin m) ℝ} (hcov_sum : ∑ r : Fin K,
    TauCeti.covMatrix ((ν r).map (Ψ r)) = S_mat) {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ
    (Fin m))} {δ : Fin m → ℝ} (heig : ∀ k, S_mat.toEuclideanLin (b k) = δ k • b k) :
    (∀ k, 0 ≤ δ k) ∧ ∀ k l : Fin m,
      ∑ r : Fin K, ∫ x, ⟪Ψ r x, b k⟫ * ⟪Ψ r x, b l⟫ ∂(ν r) = if k = l then δ k else 0 := by
  have hterm : ∀ (r : Fin K) (k l : Fin m), ∫ x, ⟪Ψ r x, b k⟫ * ⟪Ψ r x, b l⟫ ∂(ν r) = ⟪b k,
    (TauCeti.covMatrix ((ν r).map (Ψ r))).toEuclideanLin (b l)⟫ := fun r k l ↦ by
    let μ := (ν r).map (Ψ r); have haem := (h2 r).aestronglyMeasurable.aemeasurable
    have : IsProbabilityMeasure μ := isProb_map haem
    have hμ2 : MemLp id 2 μ := (memLp_map_measure_iff aestronglyMeasurable_id haem).mpr (h2 r)
    have hμ_mean : ∫ z, z ∂μ = 0 := (integral_map haem aestronglyMeasurable_id).trans (hmean r)
    have hmem : ∀ j : Fin m, MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪b j, z⟫) 2 μ := fun j ↦
      ((innerSL ℝ (b j)).comp_memLp' hμ2).ae_eq (ae_of_all _ fun _ ↦ rfl)
    have h0 : ∀ j : Fin m, ∫ z, ⟪b j, z⟫ ∂μ = 0 := fun j ↦ by
      simpa [real_inner_comm] using integral_inner_eigenbasis_eq_zero hμ2 hμ_mean (b j)
    have hmap : ∫ x, ⟪Ψ r x, b k⟫ * ⟪Ψ r x, b l⟫ ∂(ν r) = ∫ z, ⟪z, b k⟫ * ⟪z, b l⟫ ∂μ :=
      (integral_map (f := fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪z, b k⟫ * ⟪z, b l⟫) haem
        ((continuous_id.inner continuous_const).mul
          (continuous_id.inner continuous_const)).aestronglyMeasurable).symm
    rw [hmap, ← TauCeti.covarianceBilin_eq_covMatrix μ hμ2 (b k) (b l),
      covarianceBilin_apply_eq_cov hμ2, covariance_eq_sub (hmem k) (hmem l), h0 k, h0 l, mul_zero,
      sub_zero]; exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp [Pi.mul_apply, real_inner_comm (b k) z, real_inner_comm (b l) z])
  have horth : ∀ k l : Fin m, ∑ r : Fin K, ∫ x, ⟪Ψ r x, b k⟫ * ⟪Ψ r x, b l⟫ ∂(ν r) = if k = l then
    δ k else 0 := fun k l ↦ by
    simp_rw [hterm _ k l, ← inner_sum, ← LinearMap.sum_apply, ← map_sum, hcov_sum, heig l,
      real_inner_smul_right, b.inner_eq_ite]; split_ifs with h <;> simp [h]
  refine ⟨fun k ↦ ?_, horth⟩; have hdiag := horth k k; simp only [↓reduceIte, ← sq] at hdiag
  exact hdiag ▸ Finset.sum_nonneg fun r _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

end MultiGroupStats

/-! ### 2. Multi-Group Uniform-over-Dimension Quadratic-Form Convergence -/

section MultiGroupLimit

private lemma group_emp_sum_coord_moments {α₀ : Type*} [MeasurableSpace α₀] {ν₀ : Measure α₀}
    [IsProbabilityMeasure ν₀] {m m_n : ℕ} {Ψ₀ : α₀ → EuclideanSpace ℝ (Fin m)} (hΨ_meas :
    Measurable Ψ₀) (h4 : MemLp Ψ₀ 4 ν₀) (hmean : ∫ x, Ψ₀ x ∂ν₀ = 0) (hm_n : 1 ≤ m_n) (v :
    EuclideanSpace ℝ (Fin m)) :
    let Pr := Measure.pi fun _ : Fin m_n ↦ ν₀
    let Sr : (Fin m_n → α₀) → EuclideanSpace ℝ (Fin m) := fun z ↦ (√(m_n : ℝ))⁻¹ • ∑ j, Ψ₀ (z j)
    MemLp Sr 4 Pr ∧ (∫ z, Sr z ∂Pr = 0) ∧ (∫ z, ⟪Sr z, v⟫ ^ 2 ∂Pr = ∫ x, ⟪Ψ₀ x, v⟫ ^ 2 ∂ν₀) ∧
      ∫ z, ⟪Sr z, v⟫ ^ 4 ∂Pr ≤
        (m_n : ℝ)⁻¹ * (∫ x, ⟪Ψ₀ x, v⟫ ^ 4 ∂ν₀) + 3 * (∫ x, ⟪Ψ₀ x, v⟫ ^ 2 ∂ν₀) ^ 2 := by
  intro Pr Sr; have hm_pos : (0 : ℝ) < (m_n : ℝ) := Nat.cast_pos.mpr hm_n
  let μ₀ := ν₀.map Ψ₀; have : IsProbabilityMeasure μ₀ := isProb_map hΨ_meas.aemeasurable; have hμ4
    : MemLp id 4 μ₀ := (memLp_map_measure_iff aestronglyMeasurable_id hΨ_meas.aemeasurable).mpr h4
  have hμ_mean : ∫ z, z ∂μ₀ = 0 := (integral_map hΨ_meas.aemeasurable
    aestronglyMeasurable_id).trans hmean
  have hzv4 : MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪z, v⟫) 4 μ₀ := ((innerSL ℝ v).comp_memLp'
    hμ4).ae_eq (ae_of_all _ fun z ↦ real_inner_comm z v); let g : α₀ → ℝ := fun x ↦ ⟪Ψ₀ x, v⟫
  have hg4 : MemLp g 4 ν₀ := (memLp_map_measure_iff hzv4.aestronglyMeasurable
    hΨ_meas.aemeasurable).mp hzv4
  have hg_mean : ∫ x, g x ∂ν₀ = 0 := (integral_map hΨ_meas.aemeasurable
    (hzv4.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 4)).aestronglyMeasurable).symm.trans
      (integral_inner_eigenbasis_eq_zero (hμ4.mono_exponent (by norm_num)) hμ_mean v)
  have hSr4 : MemLp Sr 4 Pr := ((memLp_finsetSum' Finset.univ fun j _ ↦ h4.comp_measurePreserving
    (measurePreserving_eval _ j)).const_smul (√(m_n : ℝ))⁻¹).ae_eq
      (ae_of_all _ fun _ ↦ by simp [Sr, Finset.sum_apply])
  have hSr_mean : ∫ z, Sr z ∂Pr = 0 := by
    dsimp only [Sr]; rw [integral_smul, integral_finsetSum _ fun j _ ↦
      (show Integrable (fun z : Fin m_n → α₀ ↦ Ψ₀ (z j)) Pr from
        (h4.comp_measurePreserving (measurePreserving_eval _ j)).integrable (by norm_num))]
    have hj0 : ∀ j : Fin m_n, ∫ z, Ψ₀ (z j) ∂Pr = 0 := fun j ↦ (integral_comp_eval (μ := fun _ :
      Fin m_n ↦ ν₀) h4.aestronglyMeasurable).trans hmean; simp [hj0]
  have hSrv : ∀ z, ⟪Sr z, v⟫ = (√(m_n : ℝ))⁻¹ * ∑ j : Fin m_n, g (z j) := fun z ↦ by
    dsimp only [Sr, g]; rw [real_inner_smul_left, sum_inner]
  have hind_g : iIndepFun (fun (j : Fin m_n) (z : Fin m_n → α₀) ↦ g (z j)) Pr := iIndepFun_pi (X
    := fun _ ↦ g) fun _ ↦ hg4.aemeasurable; have hgj4 : ∀ j : Fin m_n, MemLp (fun z : Fin m_n → α₀
    ↦ g (z j)) 4 Pr := fun j ↦ hg4.comp_measurePreserving (measurePreserving_eval _ j)
  have hgj_mean : ∀ j : Fin m_n, ∫ z, g (z j) ∂Pr = 0 := fun j ↦ (integral_comp_eval (μ := fun _ :
    Fin m_n ↦ ν₀) hg4.aestronglyMeasurable).trans hg_mean; have hgj_sq : ∀ j : Fin m_n, ∫ z, g (z
    j) ^ 2 ∂Pr = ∫ x, g x ^ 2 ∂ν₀ := fun j ↦ integral_comp_eval (μ := fun _ : Fin m_n ↦ ν₀)
    (integrable_pow_of_memLp_four hg4 (by omega : 2 ≤ 4)).aestronglyMeasurable; have hgj_p4 : ∀ j
    : Fin m_n, ∫ z, g (z j) ^ 4 ∂Pr = ∫ x, g x ^ 4 ∂ν₀ := fun j ↦ integral_comp_eval (μ := fun _ :
    Fin m_n ↦ ν₀) (integrable_pow_of_memLp_four hg4 le_rfl).aestronglyMeasurable
  have hsq_eq : ∫ z, ⟪Sr z, v⟫ ^ 2 ∂Pr = ∫ x, g x ^ 2 ∂ν₀ := by
    simp_rw [hSrv, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hm_pos.le]
    rw [integral_finsetSum_sq_of_indep hind_g (fun j ↦ (hgj4 j).mono_exponent (by norm_num))
      hgj_mean Finset.univ]; simp [hgj_sq, hm_pos.ne']
  have hp4_le : ∫ z, ⟪Sr z, v⟫ ^ 4 ∂Pr ≤ (m_n : ℝ)⁻¹ * (∫ x, g x ^ 4 ∂ν₀) + 3 * (∫ x, g x ^ 2 ∂ν₀)
    ^ 2 := by
    simp_rw [hSrv, mul_pow, integral_const_mul]
    have hc4 : ((√(m_n : ℝ))⁻¹) ^ 4 = ((m_n : ℝ) ^ 2)⁻¹ := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, inv_pow, Real.sq_sqrt hm_pos.le, inv_pow]
    rw [hc4]; have h4b := integral_finsetSum_pow_four_le_of_indep hind_g hgj4 hgj_mean Finset.univ
    simp only [hgj_p4, hgj_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h4b
    exact (mul_le_mul_of_nonneg_left h4b (by positivity)).trans_eq (by field_simp [hm_pos.ne'])
  exact ⟨hSr4, hSr_mean, hsq_eq, hp4_le⟩

/-- **Multi-group uniform-over-dimension quadratic-form characteristic convergence**. -/
theorem tendsto_sup_norm_charFun_multiGroupNormSqStat.{u} {ι : Type*} {K : ℕ} {d : ι → ℕ} {α : (p
    : ι) → Fin K → Type u} [∀ p r, MeasurableSpace (α p r)] {nk : ℕ → Fin K → ℕ} (hnk : ∀ r : Fin
    K, Tendsto (fun n ↦ nk n r) atTop atTop) (ν : (p : ι) → (r : Fin K) → Measure (α p r)) [∀ p r,
    IsProbabilityMeasure (ν p r)] (Ψ : (p : ι) → (r : Fin K) → α p r → EuclideanSpace ℝ (Fin (d
    p))) (b : (p : ι) → OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p)))) (δ : (p :
    ι) → Fin (d p) → ℝ) (M : ℝ) (h4 : ∀ p r, MemLp (Ψ p r) 4 (ν p r)) (hmean : ∀ p r, ∫ x, Ψ p r x
    ∂(ν p r) = 0) (hδ_nn : ∀ p k, 0 ≤ δ p k) (hpos : ∀ p, 0 < ∑ k : Fin (d p), (δ p k) ^ 2) (hcov
    : ∀ p k l, ∑ r, ∫ x, ⟪Ψ p r x, b p k⟫ * ⟪Ψ p r x, b p l⟫ ∂(ν p r) = if k = l then δ p k else
    0) (hmom4 : ∀ p r k, ∫ x, ⟪Ψ p r x, b p k⟫ ^ 4 ∂(ν p r) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) (t : ℝ) :
    let P := fun n p ↦ Measure.pi fun r : Fin K ↦ Measure.pi fun _ : Fin (nk n r) ↦ ν p r
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      ‖charFun ((P n p).map (multiGroupNormSqStat (nk n) (Ψ p) (δ p))) t -
        charFun (weightedChiSqCenteredLaw (normalizedWeights (δ p))) t‖) atTop (𝓝 0) := by
  intro P; have : ∀ n p, IsProbabilityMeasure ((P n p).map (multiGroupNormSqStat (nk n) (Ψ p) (δ
    p))) := fun n p ↦ isProb_map (aemeasurable_multiGroupNormSqStat _ (fun r ↦ (h4 p
    r).aestronglyMeasurable.aemeasurable) _); refine tendsto_sup_zero_of_forall_eps (fun _ _ ↦
    norm_nonneg _) (fun _ ↦ bddAbove_norm_charFun_sub _ _ t) fun ε hε ↦ ?_
  let M_tot : ℝ := (K : ℝ) * (max M 0 + 3)
  let K₁ : ℝ := |t| * √(max M_tot 0 + 2) + 1; have hK₁_pos : 0 < K₁ := by positivity
  obtain ⟨Q, hQ⟩ := (isUniformEigenvalueTail_def d δ).mp htail (ε / (3 * K₁)) (by positivity)
  obtain ⟨N_clt, hN_clt⟩ := exists_nat_uniform_finiteProj_multiGroup_charFun_lt.{u} (K := K) (q :=
    Q) (M := M) t (ε / 3) (by positivity); obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    Filter.eventually_all.mpr fun r : Fin K ↦ (tendsto_atTop.mp (hnk r)) (max N_clt 1)
  refine ⟨N, fun n hn p ↦ ?_⟩
  have hnk_clt : ∀ r : Fin K, N_clt ≤ nk n r := fun r ↦ (le_max_left _ _).trans (hN n hn r)
  have hnk_ge1 : ∀ r : Fin K, 1 ≤ nk n r := fun r ↦ (le_max_right _ _).trans (hN n hn r)
  obtain ⟨Ψ', hΨ'_meas, hΨ'_ae⟩ : ∃ Ψ' : (r : Fin K) → α p r → EuclideanSpace ℝ (Fin (d p)), (∀ r,
    Measurable (Ψ' r)) ∧ (∀ r, Ψ' r =ᵐ[ν p r] Ψ p r) := ⟨fun r ↦ (h4 p r).aestronglyMeasurable.mk
    (Ψ p r), fun r ↦ (h4 p r).aestronglyMeasurable.stronglyMeasurable_mk.measurable, fun r ↦ (h4 p
    r).aestronglyMeasurable.ae_eq_mk.symm⟩
  have h4' : ∀ r, MemLp (Ψ' r) 4 (ν p r) := fun r ↦ (h4 p r).ae_eq (hΨ'_ae r).symm; have hmean' :
    ∀ r, ∫ x, Ψ' r x ∂(ν p r) = 0 := fun r ↦ (integral_congr_ae (hΨ'_ae r)).trans (hmean p r)
  have hcov' : ∀ k l : Fin (d p), ∑ r : Fin K, ∫ x, ⟪Ψ' r x, b p k⟫ * ⟪Ψ' r x, b p l⟫ ∂(ν p r) =
    if k = l then δ p k else 0 := fun k l ↦ (Finset.sum_congr rfl fun r _ ↦ integral_congr_ae <|
    by
      filter_upwards [hΨ'_ae r] with x hx; simp [hx]).trans (hcov p k l)
  have hmom4' : ∀ r (k : Fin (d p)), ∫ x, ⟪Ψ' r x, b p k⟫ ^ 4 ∂(ν p r) ≤ M * (δ p k) ^ 2 := fun r
    k ↦ (integral_congr_ae <| by
      filter_upwards [hΨ'_ae r] with x hx; simp [hx]).trans_le (hmom4 p r k)
  have hstat_ae : multiGroupNormSqStat (nk n) (Ψ p) (δ p) =ᵐ[P n p] multiGroupNormSqStat (nk n) Ψ'
    (δ p) := by
    have hall : ∀ᵐ Y ∂(P n p), ∀ (r : Fin K) (j : Fin (nk n r)), Ψ' r (Y r j) = Ψ p r (Y r j) :=
      ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun j ↦ ((measurePreserving_eval (fun _ : Fin (nk n r)
      ↦ ν p r) j).comp (measurePreserving_eval (fun r' : Fin K ↦ Measure.pi fun _ : Fin (nk n r')
      ↦ ν p r') r)).quasiMeasurePreserving.ae (hΨ'_ae r)
    filter_upwards [hall] with Y hY; simp only [multiGroupNormSqStat_def]; simp_rw [hY]
  rw [Measure.map_congr hstat_ae]
  let w := normalizedWeights (δ p); have hw_nn := normalizedWeights_nonneg (hδ_nn p)
  let μ_fam : (r : Fin K) → Measure (Fin (nk n r) → α p r) := fun r ↦ Measure.pi fun _ : Fin (nk n
    r) ↦ ν p r; let Zr' : (r : Fin K) → (Fin (nk n r) → α p r) → EuclideanSpace ℝ (Fin (d p)) :=
    fun r z ↦ (√(nk n r : ℝ))⁻¹ • ∑ j : Fin (nk n r), Ψ' r (z j)
  have hZr'_meas : ∀ r, Measurable (Zr' r) := fun r ↦ (Finset.measurable_sum Finset.univ fun j _ ↦
    (hΨ'_meas r).comp (measurable_pi_apply j)).const_smul (√(nk n r : ℝ))⁻¹
  let Z : Fin K → ((r : Fin K) → Fin (nk n r) → α p r) → EuclideanSpace ℝ (Fin (d p)) :=
    fun r Y ↦ Zr' r (Y r)
  have hZ_meas : ∀ r, Measurable (Z r) := fun r ↦ (hZr'_meas r).comp (measurable_pi_apply r)
  have hind_Z : iIndepFun Z (P n p) := iIndepFun_pi (μ := μ_fam) (X := Zr') fun r ↦ (hZr'_meas
    r).aemeasurable; have hmom_r := fun (r : Fin K) (k : Fin (d p)) ↦ group_emp_sum_coord_moments
    (hΨ'_meas r) (h4' r) (hmean' r) (hnk_ge1 r) (b p k); have hZ4 : ∀ r : Fin K, MemLp (Z r) 4 (P
    n p) := fun r ↦ ((group_emp_sum_coord_moments (hΨ'_meas r) (h4' r) (hmean' r) (hnk_ge1 r)
    0).1).comp_measurePreserving (measurePreserving_eval μ_fam r)
  have hZ_mean : ∀ r : Fin K, ∫ Y, Z r Y ∂(P n p) = 0 := fun r ↦ by
    have hm := group_emp_sum_coord_moments (hΨ'_meas r) (h4' r) (hmean' r) (hnk_ge1 r) 0
    exact (integral_comp_eval (μ := μ_fam) hm.1.aestronglyMeasurable).trans hm.2.1
  have hZ_var : ∀ k : Fin (d p), ∑ r : Fin K, ∫ Y, ⟪Z r Y, b p k⟫ ^ 2 ∂(P n p) = δ p k := fun k ↦
    by
    have hr_sq : ∀ r, ∫ Y, ⟪Z r Y, b p k⟫ ^ 2 ∂(P n p) = ∫ x, ⟪Ψ' r x, b p k⟫ ^ 2 ∂(ν p r) := fun
      r ↦ by
        have hZr_k4 : MemLp (fun z ↦ ⟪Zr' r z, b p k⟫) 4 (μ_fam r) := ((innerSL ℝ (b p
          k)).comp_memLp' (hmom_r r k).1).ae_eq (ae_of_all _ fun z ↦ real_inner_comm (Zr' r z) (b
          p k)); exact (integral_comp_eval (μ := μ_fam) (f := fun z ↦ ⟪Zr' r z, b p k⟫ ^ 2)
          (integrable_pow_of_memLp_four hZr_k4 (by omega : 2 ≤ 4)).aestronglyMeasurable).trans
          (hmom_r r k).2.2.1
    simp_rw [hr_sq]; simpa [sq] using hcov' k k
  have hZ_mom4 : ∀ k : Fin (d p), ∑ r : Fin K, ∫ Y, ⟪Z r Y, b p k⟫ ^ 4 ∂(P n p) ≤ M_tot * (δ p k)
    ^ 2 := fun k ↦ by
    have hr_le : ∀ r : Fin K, ∫ Y, ⟪Z r Y, b p k⟫ ^ 4 ∂(P n p) ≤ (max M 0 + 3) * (δ p k) ^ 2 :=
      fun r ↦ by
      have hZr_k4 : MemLp (fun z ↦ ⟪Zr' r z, b p k⟫) 4 (μ_fam r) := ((innerSL ℝ (b p
        k)).comp_memLp' (hmom_r r k).1).ae_eq (ae_of_all _ fun z ↦ real_inner_comm (Zr' r z) (b p
        k)); have hcomp4 : ∫ Y, ⟪Z r Y, b p k⟫ ^ 4 ∂(P n p) = ∫ z, ⟪Zr' r z, b p k⟫ ^ 4 ∂(μ_fam r)
        := integral_comp_eval (μ := μ_fam) (f := fun z ↦ ⟪Zr' r z, b p k⟫ ^ 4)
        (integrable_pow_of_memLp_four hZr_k4 le_rfl).aestronglyMeasurable
      have hinv_le : ((nk n r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hnk_ge1 r)
      have hp4_le : ((nk n r : ℝ))⁻¹ * ∫ x, ⟪Ψ' r x, b p k⟫ ^ 4 ∂(ν p r) ≤ max M 0 * (δ p k) ^ 2 :=
        (mul_le_mul_of_nonneg_right hinv_le (integral_nonneg fun _ ↦ by positivity)).trans <|
          (one_mul _).trans_le ((hmom4' r k).trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
            (sq_nonneg _)))
      have hv_le : ∫ x, ⟪Ψ' r x, b p k⟫ ^ 2 ∂(ν p r) ≤ δ p k := (Finset.single_le_sum
        (f := fun r' ↦ ∫ x, ⟪Ψ' r' x, b p k⟫ ^ 2 ∂(ν p r')) (fun _ _ ↦ integral_nonneg fun _ ↦
          sq_nonneg _) (Finset.mem_univ r)).trans_eq (by simpa [sq] using hcov' k k)
      have hv2_le : (∫ x, ⟪Ψ' r x, b p k⟫ ^ 2 ∂(ν p r)) ^ 2 ≤ (δ p k) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hv_le 2
      rw [hcomp4]; linarith [(hmom_r r k).2.2.2]
    exact (Finset.sum_le_sum fun r _ ↦ hr_le r).trans_eq (by simp [M_tot]; ring)
  have h1 := norm_charFun_indep_norm_sq_sub_trunc_le hZ_meas hind_Z hZ4 hZ_mean (hδ_nn p) hZ_var
    hZ_mom4 Q t; dsimp only at h1; let Uq : ((r : Fin K) → Fin (nk n r) → α p r) → ℝ := fun Y ↦ ∑
    k : Fin (d p) with k.1 < Q, w k * ((∑ r : Fin K, (√(nk n r : ℝ))⁻¹ * ∑ j : Fin (nk n r),
    stdPrincipalComp (b p) (δ p) k (Ψ' r (Y r j))) ^ 2 - 1)
  have hUq_eq : (fun Y ↦ ∑ k : Fin (d p) with k.1 < Q, w k * ((∑ r : Fin K, stdPrincipalComp (b p)
    (δ p) k (Z r Y)) ^ 2 - 1)) = Uq := funext fun Y ↦ Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [Z, Zr', Uq]; simp_rw [stdPrincipalComp_smul, stdPrincipalComp_sum]
  rw [show (fun Y ↦ (‖∑ r : Fin K, Z r Y‖ ^ 2 - ∑ k : Fin (d p), δ p k) / √(2 * ∑ k : Fin (d p),
    (δ p k) ^ 2)) = multiGroupNormSqStat (nk n) Ψ' (δ p) from rfl, hUq_eq] at h1; have h2_mid :=
    hN_clt (d p) (nk n) (ν p) Ψ' h4' hmean' (b p) (δ p) (hδ_nn p) (hpos p) hcov' hmom4' hnk_clt
  let Wq : (Fin (d p) → ℝ) → ℝ := fun W ↦ ∑ k : Fin (d p) with k.1 < Q, w k * (W k - 1)
  have h3 := norm_charFun_weightedChiSqCenteredLaw_sub_trunc_le w Q t
  rw [Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hw_nn k)] at h3
  have htail_lt : ∑ k : Fin (d p) with Q ≤ k.1, w k < ε / (3 * K₁) := (Finset.sum_le_sum fun k _ ↦
    normalizedWeights_le_div_sqrt_sum_sq (hδ_nn p) k).trans_lt (hQ Q p le_rfl)
  have hK_mul : K₁ * ∑ k : Fin (d p) with Q ≤ k.1, w k < ε / 3 := (mul_lt_mul_of_pos_left htail_lt
    hK₁_pos).trans_eq (by field_simp [hK₁_pos.ne'])
  have h1' : ‖charFun ((P n p).map (multiGroupNormSqStat (nk n) Ψ' (δ p))) t - charFun ((P n
    p).map Uq) t‖ < ε / 3 := (h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith)
    (Finset.sum_nonneg fun k _ ↦ hw_nn k))).trans_lt hK_mul; have hK_le3 : |t| * √2 ≤ K₁ := by
    have hsq : √2 ≤ √(max M_tot 0 + 2) := Real.sqrt_le_sqrt (by linarith [le_max_right M_tot 0])
    dsimp only [K₁]; nlinarith [abs_nonneg t]
  have h3' : ‖charFun (weightedChiSqCenteredLaw w) t - charFun ((Measure.pi fun _ : Fin (d p) ↦
    TauCeti.Probability.chiSquaredMeasure 1).map Wq) t‖ < ε / 3 := (h3.trans
    (mul_le_mul_of_nonneg_right hK_le3 (Finset.sum_nonneg fun k _ ↦ hw_nn k))).trans_lt hK_mul
  have htri1 := norm_sub_le_norm_sub_add_norm_sub (charFun ((P n p).map (multiGroupNormSqStat (nk
    n) Ψ' (δ p))) t) (charFun ((P n p).map Uq) t) (charFun (weightedChiSqCenteredLaw w) t)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub (charFun ((P n p).map Uq) t) (charFun
    ((Measure.pi fun _ : Fin (d p) ↦ TauCeti.Probability.chiSquaredMeasure 1).map Wq) t) (charFun
    (weightedChiSqCenteredLaw w) t); rw [norm_sub_rev (charFun ((Measure.pi fun _ : Fin (d p) ↦
    TauCeti.Probability.chiSquaredMeasure 1).map Wq) t)] at htri2; linarith

/-- **Uncentered multi-group uniform-over-dimension quadratic-form characteristic convergence**. -/
theorem tendsto_sup_norm_charFun_multiGroupNormSqStatUncentered.{u} {ι : Type*} {K : ℕ} {d : ι →
    ℕ} {α : (p : ι) → Fin K → Type u} [∀ p r, MeasurableSpace (α p r)] {nk : ℕ → Fin K → ℕ} (hnk :
    ∀ r : Fin K, Tendsto (fun n ↦ nk n r) atTop atTop) (ν : (p : ι) → (r : Fin K) → Measure (α p
    r)) [∀ p r, IsProbabilityMeasure (ν p r)] (Ψ : (p : ι) → (r : Fin K) → α p r → EuclideanSpace
    ℝ (Fin (d p))) (b : (p : ι) → OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p))))
    (δ : (p : ι) → Fin (d p) → ℝ) (M : ℝ) (h4 : ∀ p r, MemLp (Ψ p r) 4 (ν p r)) (hmean : ∀ p r, ∫
    x, Ψ p r x ∂(ν p r) = 0) (hδ_nn : ∀ p k, 0 ≤ δ p k) (hpos : ∀ p, 0 < ∑ k : Fin (d p), (δ p k)
    ^ 2) (hcov : ∀ p k l, ∑ r, ∫ x, ⟪Ψ p r x, b p k⟫ * ⟪Ψ p r x, b p l⟫ ∂(ν p r) = if k = l then δ
    p k else 0) (hmom4 : ∀ p r k, ∫ x, ⟪Ψ p r x, b p k⟫ ^ 4 ∂(ν p r) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) (t : ℝ) :
    let P := fun n p ↦ Measure.pi fun r : Fin K ↦ Measure.pi fun _ : Fin (nk n r) ↦ ν p r
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      ‖charFun ((P n p).map (multiGroupNormSqStatUncentered (nk n) (Ψ p) (δ p))) t -
        charFun (weightedChiSqLaw (normalizedWeights (δ p))) t‖) atTop (𝓝 0) := by
  intro P; refine (tendsto_sup_norm_charFun_multiGroupNormSqStat hnk ν Ψ b δ M h4 hmean hδ_nn hpos
    hcov hmom4 htail t).congr fun n ↦ congrArg iSup <| funext fun p ↦ ?_
  let c : ℝ := ∑ k : Fin (d p), normalizedWeights (δ p) k
  have hae_c := aemeasurable_multiGroupNormSqStat (nk n) (fun r ↦ (h4 p
    r).aestronglyMeasurable.aemeasurable) (δ p)
  have hae_u := aemeasurable_multiGroupNormSqStatUncentered (nk n) (fun r ↦ (h4 p
    r).aestronglyMeasurable.aemeasurable) (δ p); have hsample : charFun ((P n p).map
    (multiGroupNormSqStat (nk n) (Ψ p) (δ p))) t = Complex.exp ((-(t * c) : ℝ) * Complex.I) *
    charFun ((P n p).map (multiGroupNormSqStatUncentered (nk n) (Ψ p) (δ p))) t := by
    rw [charFun_apply_real, charFun_apply_real, integral_map hae_c (by fun_prop), integral_map
      hae_u (by fun_prop), ← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [← Complex.exp_add]; congr 1
      rw [multiGroupNormSqStat_eq_sub]; dsimp only [c]; push_cast; ring)
  have hlimit : charFun (weightedChiSqCenteredLaw (normalizedWeights (δ p))) t = Complex.exp ((-(t
    * c) : ℝ) * Complex.I) * charFun (weightedChiSqLaw (normalizedWeights (δ p))) t := by
    rw [charFun_weightedChiSqCenteredLaw, charFun_weightedChiSqLaw]
    congr 2; dsimp only [c]; push_cast; ring
  rw [hsample, hlimit, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Multi-group centered uniform-over-dimension convergence in distribution** (measure form). -/
theorem tendstoUniformlyInDistribution_multiGroupNormSqStat.{u} {ι : Type*} {K : ℕ} {d : ι → ℕ} {α
    : (p : ι) → Fin K → Type u} [∀ p r, MeasurableSpace (α p r)] {nk : ℕ → Fin K → ℕ} (hnk : ∀ r :
    Fin K, Tendsto (fun n ↦ nk n r) atTop atTop) (ν : (p : ι) → (r : Fin K) → Measure (α p r)) [∀
    p r, IsProbabilityMeasure (ν p r)] (Ψ : (p : ι) → (r : Fin K) → α p r → EuclideanSpace ℝ (Fin
    (d p))) (b : (p : ι) → OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p)))) (δ : (p
    : ι) → Fin (d p) → ℝ) (M : ℝ) (h4 : ∀ p r, MemLp (Ψ p r) 4 (ν p r)) (hmean : ∀ p r, ∫ x, Ψ p r
    x ∂(ν p r) = 0) (hδ_nn : ∀ p k, 0 ≤ δ p k) (hpos : ∀ p, 0 < ∑ k : Fin (d p), (δ p k) ^ 2)
    (hcov : ∀ p k l, ∑ r, ∫ x, ⟪Ψ p r x, b p k⟫ * ⟪Ψ p r x, b p l⟫ ∂(ν p r) = if k = l then δ p k
    else 0) (hmom4 : ∀ p r k, ∫ x, ⟪Ψ p r x, b p k⟫ ^ 4 ∂(ν p r) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) :
    let P := fun n p ↦ Measure.pi fun r : Fin K ↦ Measure.pi fun _ : Fin (nk n r) ↦ ν p r
    TendstoUniformlyInDistribution (fun n p ↦ (P n p).map (multiGroupNormSqStat (nk n) (Ψ p) (δ p)))
      (fun p ↦ weightedChiSqCenteredLaw (normalizedWeights (δ p))) := by
  intro P; have : ∀ n p, IsProbabilityMeasure ((P n p).map (multiGroupNormSqStat (nk n) (Ψ p) (δ
    p))) := fun n p ↦ isProb_map (aemeasurable_multiGroupNormSqStat _ (fun r ↦ (h4 p
    r).aestronglyMeasurable.aemeasurable) _)
  exact (tendstoUniformlyInDistribution_real_iff_tendsto_sup_norm_charFun_of_isTight
    (isTightFamilyMeasures_weightedChiSqCenteredLaw_normalizedWeights hpos)).mpr
    (tendsto_sup_norm_charFun_multiGroupNormSqStat hnk ν Ψ b δ M h4 hmean hδ_nn hpos hcov hmom4
    htail)

/-- **Multi-group centered uniform-over-dimension convergence in distribution** (RV form). -/
theorem tendstoUniformlyInDistributionRV_multiGroupNormSqStat.{u} {ι : Type*} {K : ℕ} {d : ι → ℕ}
    {α : (p : ι) → Fin K → Type u} [∀ p r, MeasurableSpace (α p r)] {nk : ℕ → Fin K → ℕ} (hnk : ∀
    r : Fin K, Tendsto (fun n ↦ nk n r) atTop atTop) (ν : (p : ι) → (r : Fin K) → Measure (α p r))
    [∀ p r, IsProbabilityMeasure (ν p r)] (Ψ : (p : ι) → (r : Fin K) → α p r → EuclideanSpace ℝ
    (Fin (d p))) (b : (p : ι) → OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p)))) (δ
    : (p : ι) → Fin (d p) → ℝ) (M : ℝ) (h4 : ∀ p r, MemLp (Ψ p r) 4 (ν p r)) (hmean : ∀ p r, ∫ x,
    Ψ p r x ∂(ν p r) = 0) (hδ_nn : ∀ p k, 0 ≤ δ p k) (hpos : ∀ p, 0 < ∑ k : Fin (d p), (δ p k) ^
    2) (hcov : ∀ p k l, ∑ r, ∫ x, ⟪Ψ p r x, b p k⟫ * ⟪Ψ p r x, b p l⟫ ∂(ν p r) = if k = l then δ p
    k else 0) (hmom4 : ∀ p r k, ∫ x, ⟪Ψ p r x, b p k⟫ ^ 4 ∂(ν p r) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) :
    TendstoUniformlyInDistributionRV (fun n p ↦ Measure.pi fun r : Fin K ↦
        Measure.pi fun _ : Fin (nk n r) ↦ ν p r)
      (fun p : ι ↦ Measure.pi fun _ : Fin (d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p ↦ multiGroupNormSqStat (nk n) (Ψ p) (δ p))
      (fun p W ↦ ∑ k : Fin (d p), normalizedWeights (δ p) k * (W k - 1)) := by
  rw [tendstoUniformlyInDistributionRV_def]; simpa only [← weightedChiSqCenteredLaw_def] using
    tendstoUniformlyInDistribution_multiGroupNormSqStat hnk ν Ψ b δ M h4 hmean hδ_nn hpos hcov
    hmom4 htail

/-- **Multi-group uncentered uniform-over-dimension convergence in distribution** (measure form). -/
theorem tendstoUniformlyInDistribution_multiGroupNormSqStatUncentered.{u} {ι : Type*} {K : ℕ} {d :
    ι → ℕ} {α : (p : ι) → Fin K → Type u} [∀ p r, MeasurableSpace (α p r)] {nk : ℕ → Fin K → ℕ}
    (hnk : ∀ r : Fin K, Tendsto (fun n ↦ nk n r) atTop atTop) (ν : (p : ι) → (r : Fin K) → Measure
    (α p r)) [∀ p r, IsProbabilityMeasure (ν p r)] (Ψ : (p : ι) → (r : Fin K) → α p r →
    EuclideanSpace ℝ (Fin (d p))) (b : (p : ι) → OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ
    (Fin (d p)))) (δ : (p : ι) → Fin (d p) → ℝ) (M : ℝ) (h4 : ∀ p r, MemLp (Ψ p r) 4 (ν p r))
    (hmean : ∀ p r, ∫ x, Ψ p r x ∂(ν p r) = 0) (hδ_nn : ∀ p k, 0 ≤ δ p k) (hpos : ∀ p, 0 < ∑ k :
    Fin (d p), (δ p k) ^ 2) (hcov : ∀ p k l, ∑ r, ∫ x, ⟪Ψ p r x, b p k⟫ * ⟪Ψ p r x, b p l⟫ ∂(ν p
    r) = if k = l then δ p k else 0) (hmom4 : ∀ p r k, ∫ x, ⟪Ψ p r x, b p k⟫ ^ 4 ∂(ν p r) ≤ M * (δ
    p k) ^ 2) (htail : IsUniformEigenvalueTail d δ) :
    let P := fun n p ↦ Measure.pi fun r : Fin K ↦ Measure.pi fun _ : Fin (nk n r) ↦ ν p r
    TendstoUniformlyInDistribution (fun n p ↦ (P n p).map
      (multiGroupNormSqStatUncentered (nk n) (Ψ p) (δ p)))
      (fun p ↦ weightedChiSqLaw (normalizedWeights (δ p))) := by
  intro P; have : ∀ n p, IsProbabilityMeasure ((P n p).map (multiGroupNormSqStatUncentered (nk n)
    (Ψ p) (δ p))) := fun n p ↦ isProb_map (aemeasurable_multiGroupNormSqStatUncentered _ (fun r ↦
    (h4 p r).aestronglyMeasurable.aemeasurable) _)
  exact (tendstoUniformlyInDistribution_real_iff_tendsto_sup_norm_charFun_of_isTight
    (isTightFamilyMeasures_weightedChiSqLaw_of_isUniformEigenvalueTail hδ_nn hpos htail)).mpr
    (tendsto_sup_norm_charFun_multiGroupNormSqStatUncentered hnk ν Ψ b δ M h4 hmean hδ_nn hpos
    hcov hmom4 htail)

/-- **Multi-group uncentered uniform-over-dimension convergence in distribution** (RV form). -/
theorem tendstoUniformlyInDistributionRV_multiGroupNormSqStatUncentered.{u} {ι : Type*} {K : ℕ} {d
    : ι → ℕ} {α : (p : ι) → Fin K → Type u} [∀ p r, MeasurableSpace (α p r)] {nk : ℕ → Fin K → ℕ}
    (hnk : ∀ r : Fin K, Tendsto (fun n ↦ nk n r) atTop atTop) (ν : (p : ι) → (r : Fin K) → Measure
    (α p r)) [∀ p r, IsProbabilityMeasure (ν p r)] (Ψ : (p : ι) → (r : Fin K) → α p r →
    EuclideanSpace ℝ (Fin (d p))) (b : (p : ι) → OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ
    (Fin (d p)))) (δ : (p : ι) → Fin (d p) → ℝ) (M : ℝ) (h4 : ∀ p r, MemLp (Ψ p r) 4 (ν p r))
    (hmean : ∀ p r, ∫ x, Ψ p r x ∂(ν p r) = 0) (hδ_nn : ∀ p k, 0 ≤ δ p k) (hpos : ∀ p, 0 < ∑ k :
    Fin (d p), (δ p k) ^ 2) (hcov : ∀ p k l, ∑ r, ∫ x, ⟪Ψ p r x, b p k⟫ * ⟪Ψ p r x, b p l⟫ ∂(ν p
    r) = if k = l then δ p k else 0) (hmom4 : ∀ p r k, ∫ x, ⟪Ψ p r x, b p k⟫ ^ 4 ∂(ν p r) ≤ M * (δ
    p k) ^ 2) (htail : IsUniformEigenvalueTail d δ) :
    TendstoUniformlyInDistributionRV (fun n p ↦ Measure.pi fun r : Fin K ↦
        Measure.pi fun _ : Fin (nk n r) ↦ ν p r)
      (fun p : ι ↦ Measure.pi fun _ : Fin (d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p ↦ multiGroupNormSqStatUncentered (nk n) (Ψ p) (δ p))
      (fun p W ↦ ∑ k : Fin (d p), normalizedWeights (δ p) k * W k) := by
  rw [tendstoUniformlyInDistributionRV_def]; simpa only [← weightedChiSqLaw_def] using
    tendstoUniformlyInDistribution_multiGroupNormSqStatUncentered hnk ν Ψ b δ M h4 hmean hδ_nn
    hpos hcov hmom4 htail

end MultiGroupLimit

/-! ### 3. Single-Sample Quadratic-Form Convergence -/
section SingleSampleLimit

/-- **Single-sample uniform-over-dimension quadratic-form characteristic convergence**. -/
theorem tendsto_sup_norm_charFun_sampleMeanNormSqStat {ι : Type*} {d : ι → ℕ} (μ : (p : ι) →
    Measure (EuclideanSpace ℝ (Fin (d p)))) [∀ p, IsProbabilityMeasure (μ p)] (b : (p : ι) →
    OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p)))) (δ : (p : ι) → Fin (d p) → ℝ)
    (M : ℝ) (h4 : ∀ p, MemLp id 4 (μ p)) (hmean : ∀ p, ∫ z, z ∂(μ p) = 0) (heig : ∀ p k,
    (TauCeti.covMatrix (μ p)).toEuclideanLin (b p k) = δ p k • b p k) (hpos : ∀ p, 0 < ∑ k : Fin
    (d p), (δ p k) ^ 2) (hmom4 : ∀ p k, ∫ z, ⟪z, b p k⟫ ^ 4 ∂(μ p) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      ‖charFun ((Measure.pi fun _ : Fin (n + 1) ↦ μ p).map (sampleMeanNormSqStat (δ p) n)) t -
        charFun (weightedChiSqCenteredLaw (normalizedWeights (δ p))) t‖) atTop (𝓝 0) := by
  have : ∀ n p, IsProbabilityMeasure ((Measure.pi fun _ : Fin (n + 1) ↦ μ p).map
    (sampleMeanNormSqStat (δ p) n)) := fun n p ↦ isProb_map (measurable_sampleMeanNormSqStat _
    _).aemeasurable; refine tendsto_sup_zero_of_forall_eps (fun _ _ ↦ norm_nonneg _) (fun _ ↦
    bddAbove_norm_charFun_sub _ _ t) fun ε hε ↦ ?_
  let K₁ : ℝ := |t| * √(max M 0 + 2) + 1; have hK₁_pos : 0 < K₁ := by positivity
  obtain ⟨Q, hQ⟩ := (isUniformEigenvalueTail_def d δ).mp htail (ε / (3 * K₁)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_uniform_finiteProj_charFun_lt (q := Q) (M := M) t (ε / 3)
    (by positivity); refine ⟨N, fun n hn p ↦ ?_⟩
  let P := Measure.pi fun _ : Fin (n + 1) ↦ μ p; let w := normalizedWeights (δ p); let Uq : (Fin
    (n + 1) → EuclideanSpace ℝ (Fin (d p))) → ℝ := fun z ↦ ∑ k : Fin (d p) with k.1 < Q, w k *
    (((√((n : ℝ) + 1))⁻¹ * ∑ i : Fin (n + 1), stdPrincipalComp (b p) (δ p) k (z i)) ^ 2 - 1)
  let Wq : (Fin (d p) → ℝ) → ℝ := fun W ↦ ∑ k : Fin (d p) with k.1 < Q, w k * (W k - 1)
  have hδ_nn := eigenvalue_nonneg_of_memLp ((h4 p).mono_exponent (by norm_num)) (heig p)
  have hw_nn := normalizedWeights_nonneg hδ_nn
  have htail_lt : ∑ k : Fin (d p) with Q ≤ k.1, w k < ε / (3 * K₁) := (Finset.sum_le_sum fun k _ ↦
    normalizedWeights_le_div_sqrt_sum_sq hδ_nn k).trans_lt (hQ Q p le_rfl)
  have h1 := norm_charFun_sample_sub_trunc_le (h4 p) (hmean p) (heig p) (hmom4 p) n Q t
  have h2_mid := hN (d p) n (μ p) (h4 p) (hmean p) (b p) (δ p) (heig p) (hpos p) (hmom4 p) hn
  have h3 := norm_charFun_weightedChiSqCenteredLaw_sub_trunc_le w Q t
  rw [Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hw_nn k)] at h3
  have hK_le3 : |t| * √2 ≤ K₁ := by
    have hsq : √2 ≤ √(max M 0 + 2) := Real.sqrt_le_sqrt (by linarith [le_max_right M 0])
    dsimp only [K₁]; nlinarith [abs_nonneg t]
  have hK_mul : K₁ * ∑ k : Fin (d p) with Q ≤ k.1, w k < ε / 3 := (mul_lt_mul_of_pos_left htail_lt
    hK₁_pos).trans_eq (by field_simp [hK₁_pos.ne'])
  have h1' : ‖charFun (P.map (sampleMeanNormSqStat (δ p) n)) t - charFun (P.map Uq) t‖ < ε / 3 :=
    (h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith) (Finset.sum_nonneg fun k
    _ ↦ hw_nn k))).trans_lt hK_mul
  have h3' : ‖charFun (weightedChiSqCenteredLaw w) t - charFun ((Measure.pi fun _ : Fin (d p) ↦
    TauCeti.Probability.chiSquaredMeasure 1).map Wq) t‖ < ε / 3 := (h3.trans
    (mul_le_mul_of_nonneg_right hK_le3 (Finset.sum_nonneg fun k _ ↦ hw_nn k))).trans_lt hK_mul
  have htri1 := norm_sub_le_norm_sub_add_norm_sub (charFun (P.map (sampleMeanNormSqStat (δ p) n))
    t) (charFun (P.map Uq) t) (charFun (weightedChiSqCenteredLaw w) t)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub (charFun (P.map Uq) t) (charFun ((Measure.pi fun
    _ : Fin (d p) ↦ TauCeti.Probability.chiSquaredMeasure 1).map Wq) t) (charFun
    (weightedChiSqCenteredLaw w) t); rw [norm_sub_rev (charFun ((Measure.pi fun _ : Fin (d p) ↦
    TauCeti.Probability.chiSquaredMeasure 1).map Wq) t)] at htri2; linarith

/-- Canonical sorted-eigenbasis specialization using `covEigenbasis` and `covEigenvalues`. -/
theorem tendsto_sup_norm_charFun_sampleMeanNormSqStat_covEigenvalues {ι : Type*} {d : ι → ℕ} (μ :
    (p : ι) → Measure (EuclideanSpace ℝ (Fin (d p)))) [∀ p, IsProbabilityMeasure (μ p)] (M : ℝ)
    (h4 : ∀ p, MemLp id 4 (μ p)) (hmean : ∀ p, ∫ z, z ∂(μ p) = 0) (hne : ∀ p, TauCeti.covMatrix (μ
    p) ≠ 0) (hmom4 : ∀ p k, ∫ z, ⟪z, covEigenbasis (μ p) k⟫ ^ 4 ∂(μ p) ≤ M * (covEigenvalues (μ p)
    k) ^ 2) (htail : IsUniformEigenvalueTail d (fun p ↦ covEigenvalues (μ p))) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι, ‖charFun ((Measure.pi fun _ : Fin (n + 1) ↦ μ p).map
      (sampleMeanNormSqStat (covEigenvalues (μ p)) n)) t -
      charFun (weightedChiSqCenteredLaw (normalizedWeights (covEigenvalues (μ p)))) t‖)
      atTop (𝓝 0) :=
  tendsto_sup_norm_charFun_sampleMeanNormSqStat μ (fun p ↦ covEigenbasis (μ p))
    (fun p ↦ covEigenvalues (μ p)) M h4 hmean (fun _ ↦ toEuclideanLin_covMatrix_covEigenbasis _)
    (fun p ↦ sum_sq_covEigenvalues_pos_of_ne_zero (hne p)) hmom4 htail t

/-- **Uncentered single-sample uniform-over-dimension quadratic-form characteristic
convergence**. -/
theorem tendsto_sup_norm_charFun_sampleMeanNormSqStatUncentered {ι : Type*} {d : ι → ℕ} (μ : (p :
    ι) → Measure (EuclideanSpace ℝ (Fin (d p)))) [∀ p, IsProbabilityMeasure (μ p)] (b : (p : ι) →
    OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p)))) (δ : (p : ι) → Fin (d p) → ℝ)
    (M : ℝ) (h4 : ∀ p, MemLp id 4 (μ p)) (hmean : ∀ p, ∫ z, z ∂(μ p) = 0) (heig : ∀ p k,
    (TauCeti.covMatrix (μ p)).toEuclideanLin (b p k) = δ p k • b p k) (hpos : ∀ p, 0 < ∑ k : Fin
    (d p), (δ p k) ^ 2) (hmom4 : ∀ p k, ∫ z, ⟪z, b p k⟫ ^ 4 ∂(μ p) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι, ‖charFun ((Measure.pi fun _ : Fin (n + 1) ↦ μ p).map
      (sampleMeanNormSqStatUncentered (δ p) n)) t -
      charFun (weightedChiSqLaw (normalizedWeights (δ p))) t‖) atTop (𝓝 0) := by
  refine (tendsto_sup_norm_charFun_sampleMeanNormSqStat μ b δ M h4 hmean heig hpos hmom4 htail
    t).congr fun n ↦ congrArg iSup <| funext fun p ↦ ?_; let P := Measure.pi fun _ : Fin (n + 1) ↦
    μ p; let c := ∑ k : Fin (d p), normalizedWeights (δ p) k
  have hsample : charFun (P.map (sampleMeanNormSqStat (δ p) n)) t = Complex.exp ((-(t * c) : ℝ) *
    Complex.I) * charFun (P.map (sampleMeanNormSqStatUncentered (δ p) n)) t := by
    rw [charFun_apply_real, charFun_apply_real, integral_map (measurable_sampleMeanNormSqStat _
      _).aemeasurable (by fun_prop), integral_map (measurable_sampleMeanNormSqStatUncentered _
      _).aemeasurable (by fun_prop), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [← Complex.exp_add]; congr 1
      rw [sampleMeanNormSqStat_eq_sub]; dsimp only [c]; push_cast; ring)
  have hlimit : charFun (weightedChiSqCenteredLaw (normalizedWeights (δ p))) t = Complex.exp ((-(t
    * c) : ℝ) * Complex.I) * charFun (weightedChiSqLaw (normalizedWeights (δ p))) t := by
    rw [charFun_weightedChiSqCenteredLaw, charFun_weightedChiSqLaw]
    congr 2; dsimp only [c]; push_cast; ring
  rw [hsample, hlimit, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Single-sample centered uniform-over-dimension convergence in distribution** (measure form). -/
theorem tendstoUniformlyInDistribution_sampleMeanNormSqStat {ι : Type*} {d : ι → ℕ} (μ : (p : ι) →
    Measure (EuclideanSpace ℝ (Fin (d p)))) [∀ p, IsProbabilityMeasure (μ p)] (b : (p : ι) →
    OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p)))) (δ : (p : ι) → Fin (d p) → ℝ)
    (M : ℝ) (h4 : ∀ p, MemLp id 4 (μ p)) (hmean : ∀ p, ∫ z, z ∂(μ p) = 0) (heig : ∀ p k,
    (TauCeti.covMatrix (μ p)).toEuclideanLin (b p k) = δ p k • b p k) (hpos : ∀ p, 0 < ∑ k : Fin
    (d p), (δ p k) ^ 2) (hmom4 : ∀ p k, ∫ z, ⟪z, b p k⟫ ^ 4 ∂(μ p) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) :
    TendstoUniformlyInDistribution (fun n p ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ p).map
      (sampleMeanNormSqStat (δ p) n)) (fun p ↦ weightedChiSqCenteredLaw (normalizedWeights (δ p)))
      := by
  have : ∀ n p, IsProbabilityMeasure ((Measure.pi fun _ : Fin (n + 1) ↦ μ p).map
    (sampleMeanNormSqStat (δ p) n)) := fun n p ↦ isProb_map (measurable_sampleMeanNormSqStat _
    _).aemeasurable
  exact (tendstoUniformlyInDistribution_real_iff_tendsto_sup_norm_charFun_of_isTight
    (isTightFamilyMeasures_weightedChiSqCenteredLaw_normalizedWeights hpos)).mpr
    (tendsto_sup_norm_charFun_sampleMeanNormSqStat μ b δ M h4 hmean heig hpos hmom4 htail)

/-- **Single-sample centered uniform-over-dimension convergence in distribution** (RV form). -/
theorem tendstoUniformlyInDistributionRV_sampleMeanNormSqStat {ι : Type*} {d : ι → ℕ} (μ : (p : ι)
    → Measure (EuclideanSpace ℝ (Fin (d p)))) [∀ p, IsProbabilityMeasure (μ p)] (b : (p : ι) →
    OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p)))) (δ : (p : ι) → Fin (d p) → ℝ)
    (M : ℝ) (h4 : ∀ p, MemLp id 4 (μ p)) (hmean : ∀ p, ∫ z, z ∂(μ p) = 0) (heig : ∀ p k,
    (TauCeti.covMatrix (μ p)).toEuclideanLin (b p k) = δ p k • b p k) (hpos : ∀ p, 0 < ∑ k : Fin
    (d p), (δ p k) ^ 2) (hmom4 : ∀ p k, ∫ z, ⟪z, b p k⟫ ^ 4 ∂(μ p) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) :
    TendstoUniformlyInDistributionRV (fun n p ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ p)
      (fun p : ι ↦ Measure.pi fun _ : Fin (d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p ↦ sampleMeanNormSqStat (δ p) n)
      (fun p W ↦ ∑ k : Fin (d p), normalizedWeights (δ p) k * (W k - 1)) := by
  rw [tendstoUniformlyInDistributionRV_def]; simpa only [← weightedChiSqCenteredLaw_def] using
    tendstoUniformlyInDistribution_sampleMeanNormSqStat μ b δ M h4 hmean heig hpos hmom4 htail

/-- Canonical sorted-eigenbasis specialization on `covEigenvalues` and `covEigenbasis`. -/
theorem tendstoUniformlyInDistributionRV_sampleMeanNormSqStat_covEigenvalues {ι : Type*} {d : ι →
    ℕ} (μ : (p : ι) → Measure (EuclideanSpace ℝ (Fin (d p)))) [∀ p, IsProbabilityMeasure (μ p)] (M
    : ℝ) (h4 : ∀ p, MemLp id 4 (μ p)) (hmean : ∀ p, ∫ z, z ∂(μ p) = 0) (hne : ∀ p,
    TauCeti.covMatrix (μ p) ≠ 0) (hmom4 : ∀ p k, ∫ z, ⟪z, covEigenbasis (μ p) k⟫ ^ 4 ∂(μ p) ≤ M *
    (covEigenvalues (μ p) k) ^ 2) (htail : IsUniformEigenvalueTail d (fun p ↦ covEigenvalues (μ
    p))) :
    TendstoUniformlyInDistributionRV (fun n p ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ p)
      (fun p : ι ↦ Measure.pi fun _ : Fin (d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p ↦ sampleMeanNormSqStat (covEigenvalues (μ p)) n)
      (fun p W ↦ ∑ k : Fin (d p), normalizedWeights (covEigenvalues (μ p)) k * (W k - 1)) :=
  tendstoUniformlyInDistributionRV_sampleMeanNormSqStat μ (fun p ↦ covEigenbasis (μ p))
    (fun p ↦ covEigenvalues (μ p)) M h4 hmean (fun _ ↦ toEuclideanLin_covMatrix_covEigenbasis _)
    (fun p ↦ sum_sq_covEigenvalues_pos_of_ne_zero (hne p)) hmom4 htail

/-- **`(∑ δ_k²)^{1/2}`-normalized single-sample quadratic-form limit**. -/
theorem tendstoUniformlyInDistributionRV_sampleMeanNormSqStatUnscaled {ι : Type*} {d : ι → ℕ} (μ :
    (p : ι) → Measure (EuclideanSpace ℝ (Fin (d p)))) [∀ p, IsProbabilityMeasure (μ p)] (b : (p :
    ι) → OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p)))) (δ : (p : ι) → Fin (d p) →
    ℝ) (M : ℝ) (h4 : ∀ p, MemLp id 4 (μ p)) (hmean : ∀ p, ∫ z, z ∂(μ p) = 0) (heig : ∀ p k,
    (TauCeti.covMatrix (μ p)).toEuclideanLin (b p k) = δ p k • b p k) (hpos : ∀ p, 0 < ∑ k : Fin
    (d p), (δ p k) ^ 2) (hmom4 : ∀ p k, ∫ z, ⟪z, b p k⟫ ^ 4 ∂(μ p) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) :
    TendstoUniformlyInDistributionRV (fun n p ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ p)
      (fun p : ι ↦ Measure.pi fun _ : Fin (d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p ↦ sampleMeanNormSqStatUnscaled (δ p) n)
      (fun p W ↦ (∑ k : Fin (d p), δ p k * (W k - 1)) / √(∑ k : Fin (d p), (δ p k) ^ 2)) := by
  have hbase := tendstoUniformlyInDistributionRV_sampleMeanNormSqStat μ b δ M h4 hmean heig hpos
    hmom4 htail; have hY_meas : ∀ p : ι, Measurable (fun W : Fin (d p) → ℝ ↦ ∑ k : Fin (d p),
    normalizedWeights (δ p) k * (W k - 1)) := fun p ↦ Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul ((measurable_pi_apply k).sub measurable_const); have hscaled :=
    hbase.continuous_comp (fun n p ↦ (measurable_sampleMeanNormSqStat (δ p) n).aemeasurable) (fun
    p ↦ (hY_meas p).aemeasurable) (g := fun x : ℝ ↦ √2 * x) (continuous_const.mul continuous_id)
  have hX_eq : (fun (n : ℕ) (p : ι) z ↦ √2 * sampleMeanNormSqStat (δ p) n z) = fun n p ↦
    sampleMeanNormSqStatUnscaled (δ p) n := funext fun n ↦ funext fun p ↦ funext fun z ↦
    (sampleMeanNormSqStatUnscaled_eq_sqrt_two_mul (δ p) n z).symm; have hY_eq : (fun (p : ι) (W :
    Fin (d p) → ℝ) ↦ √2 * ∑ k : Fin (d p), normalizedWeights (δ p) k * (W k - 1)) = fun p W ↦ (∑ k
    : Fin (d p), δ p k * (W k - 1)) / √(∑ k : Fin (d p), (δ p k) ^ 2) := by
    ext p W; rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [normalizedWeights_def, Real.sqrt_mul zero_le_two]
    have h2 : (√(2 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'; field_simp [h2]
  rwa [hX_eq, hY_eq] at hscaled

/-- **Single-sample uncentered uniform-over-dimension convergence in distribution** (measure
form). -/
theorem tendstoUniformlyInDistribution_sampleMeanNormSqStatUncentered {ι : Type*} {d : ι → ℕ} (μ :
    (p : ι) → Measure (EuclideanSpace ℝ (Fin (d p)))) [∀ p, IsProbabilityMeasure (μ p)] (b : (p :
    ι) → OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p)))) (δ : (p : ι) → Fin (d p) →
    ℝ) (M : ℝ) (h4 : ∀ p, MemLp id 4 (μ p)) (hmean : ∀ p, ∫ z, z ∂(μ p) = 0) (heig : ∀ p k,
    (TauCeti.covMatrix (μ p)).toEuclideanLin (b p k) = δ p k • b p k) (hpos : ∀ p, 0 < ∑ k : Fin
    (d p), (δ p k) ^ 2) (hmom4 : ∀ p k, ∫ z, ⟪z, b p k⟫ ^ 4 ∂(μ p) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) :
    TendstoUniformlyInDistribution (fun n p ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ μ p).map (sampleMeanNormSqStatUncentered (δ p) n))
      (fun p ↦ weightedChiSqLaw (normalizedWeights (δ p))) := by
  have : ∀ n p, IsProbabilityMeasure ((Measure.pi fun _ : Fin (n + 1) ↦ μ p).map
    (sampleMeanNormSqStatUncentered (δ p) n)) := fun n p ↦ isProb_map
    (measurable_sampleMeanNormSqStatUncentered _ _).aemeasurable; have hδ_nn : ∀ p k, 0 ≤ δ p k :=
    fun p ↦ eigenvalue_nonneg_of_memLp ((h4 p).mono_exponent (by norm_num)) (heig p)
  exact (tendstoUniformlyInDistribution_real_iff_tendsto_sup_norm_charFun_of_isTight
    (isTightFamilyMeasures_weightedChiSqLaw_of_isUniformEigenvalueTail hδ_nn hpos htail)).mpr
    (tendsto_sup_norm_charFun_sampleMeanNormSqStatUncentered μ b δ M h4 hmean heig hpos hmom4
    htail)

/-- **Single-sample uncentered uniform-over-dimension convergence in distribution** (RV form). -/
theorem tendstoUniformlyInDistributionRV_sampleMeanNormSqStatUncentered {ι : Type*} {d : ι → ℕ} (μ
    : (p : ι) → Measure (EuclideanSpace ℝ (Fin (d p)))) [∀ p, IsProbabilityMeasure (μ p)] (b : (p
    : ι) → OrthonormalBasis (Fin (d p)) ℝ (EuclideanSpace ℝ (Fin (d p)))) (δ : (p : ι) → Fin (d p)
    → ℝ) (M : ℝ) (h4 : ∀ p, MemLp id 4 (μ p)) (hmean : ∀ p, ∫ z, z ∂(μ p) = 0) (heig : ∀ p k,
    (TauCeti.covMatrix (μ p)).toEuclideanLin (b p k) = δ p k • b p k) (hpos : ∀ p, 0 < ∑ k : Fin
    (d p), (δ p k) ^ 2) (hmom4 : ∀ p k, ∫ z, ⟪z, b p k⟫ ^ 4 ∂(μ p) ≤ M * (δ p k) ^ 2) (htail :
    IsUniformEigenvalueTail d δ) :
    TendstoUniformlyInDistributionRV (fun n p ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ p)
      (fun p : ι ↦ Measure.pi fun _ : Fin (d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p ↦ sampleMeanNormSqStatUncentered (δ p) n)
      (fun p W ↦ ∑ k : Fin (d p), normalizedWeights (δ p) k * W k) := by
  rw [tendstoUniformlyInDistributionRV_def]; simpa only [← weightedChiSqLaw_def] using
    tendstoUniformlyInDistribution_sampleMeanNormSqStatUncentered μ b δ M h4 hmean heig hpos hmom4
    htail

end SingleSampleLimit

/-! ### 4. Non-Vacuity Witness -/
section NonVacuity
private example :
    let d : ℕ → ℕ := fun p ↦ p + 1; let δ : (p : ℕ) → Fin (d p) → ℝ := fun _ k ↦ (2 : ℝ)⁻¹ ^ k.1
    let μ := fun p ↦ ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal (δ p))
    let nk : ℕ → Fin 2 → ℕ := fun n _ ↦ n + 1; let Ψ := fun (p : ℕ) (_ : Fin 2)
      (z : EuclideanSpace ℝ (Fin (d p))) ↦ (√(2 : ℝ))⁻¹ • z
    TendstoUniformlyInDistributionRV (fun n p ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ p)
      (fun p : ℕ ↦ Measure.pi fun _ : Fin (d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p ↦ sampleMeanNormSqStatUncentered (δ p) n)
      (fun p W ↦ ∑ k : Fin (d p), normalizedWeights (δ p) k * W k) ∧
    TendstoUniformlyInDistributionRV (fun n p ↦ Measure.pi fun r : Fin 2 ↦
        Measure.pi fun _ : Fin (nk n r) ↦ μ p)
      (fun p : ℕ ↦ Measure.pi fun _ : Fin (d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p ↦ multiGroupNormSqStatUncentered (nk n) (Ψ p) (δ p))
      (fun p W ↦ ∑ k : Fin (d p), normalizedWeights (δ p) k * W k) := by
  intro d δ μ nk Ψ; let b := fun p : ℕ ↦ EuclideanSpace.basisFun (Fin (d p)) ℝ
  have hδ_nn : ∀ p k, 0 ≤ δ p k := fun _ _ ↦ by positivity
  have hpos : ∀ p, 0 < ∑ k : Fin (d p), (δ p k) ^ 2 := fun p ↦ lt_of_lt_of_le
    (by positivity : (0 : ℝ) < (δ p ⟨0, Nat.succ_pos p⟩) ^ 2)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (δ p j)) (Finset.mem_univ _))
  have hS_psd : ∀ p, (Matrix.diagonal (δ p)).PosSemidef := fun p ↦ .diagonal (hδ_nn p)
  have heig : ∀ p k, (TauCeti.covMatrix (μ p)).toEuclideanLin (b p k) = δ p k • b p k := by
    intro p k; rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 (hS_psd p)]
    ext j; simp [b, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.single_apply]
  have hmom4 : ∀ p k, ∫ z, ⟪z, b p k⟫ ^ 4 ∂(μ p) ≤ 3 * (δ p k) ^ 2 := fun p k ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) (hS_psd p) (i := k)
    simp_rw [show ∀ z : EuclideanSpace ℝ (Fin (d p)), ⟪z, b p k⟫ = z k from fun _ ↦ by
      simp [b, PiLp.inner_apply]]
    rw [← integral_map (φ := fun x : EuclideanSpace ℝ (Fin (d p)) ↦ x k) (f := fun x : ℝ ↦ x ^ 4)
      hmp.measurable.aemeasurable (by fun_prop), hmp.map_eq]; simp only [PiLp.zero_apply,
      Matrix.diagonal_apply_eq]
    have h4g := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (δ p k).toNNReal
    simp only [sub_zero, Real.coe_toNNReal _ (hδ_nn p k)] at h4g; exact h4g.le
  have htail : IsUniformEigenvalueTail d δ := isUniformEigenvalueTail_of_le_summable
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun p k ↦ div_le_self (hδ_nn p k) <|
    Real.one_le_sqrt.mpr <| by
      simpa [δ] using Finset.single_le_sum (fun j _ ↦ sq_nonneg (δ p j))
        (Finset.mem_univ (⟨0, Nat.succ_pos p⟩ : Fin (d p)))
  have h4 : ∀ p, MemLp id 4 (μ p) := fun p ↦ IsGaussian.memLp_id (μ p) 4 (by simp)
  have hmean : ∀ p, ∫ z, z ∂(μ p) = 0 := fun _ ↦ integral_id_multivariateGaussian
  refine ⟨tendstoUniformlyInDistributionRV_sampleMeanNormSqStatUncentered μ b δ 3 h4 hmean heig
    hpos hmom4 htail, ?_⟩
  have hcov2 : ∀ p (k l : Fin (d p)), ∑ r : Fin 2, ∫ x, ⟪Ψ p r x, b p k⟫ * ⟪Ψ p r x, b p l⟫ ∂(μ p)
      = if k = l then δ p k else 0 := fun p k l ↦ by
    have hpt : ∀ r : Fin 2, ∫ x, ⟪Ψ p r x, b p k⟫ * ⟪Ψ p r x, b p l⟫ ∂(μ p) = (2 : ℝ)⁻¹ * if k = l
        then δ p k else 0 := fun _ ↦ by
      dsimp only [Ψ]; simp_rw [real_inner_smul_left, mul_mul_mul_comm, ← sq, inv_pow,
        Real.sq_sqrt zero_le_two, integral_const_mul]; rw [integral_inner_eigenbasis_mul_eq ((h4
        p).mono_exponent (by norm_num)) (hmean p) (heig p)]
    simp [hpt]
  have hmom4_2 : ∀ p (r : Fin 2) (k : Fin (d p)), ∫ x, ⟪Ψ p r x, b p k⟫ ^ 4 ∂(μ p) ≤ 3 * (δ p k) ^
      2 := fun p _ k ↦ by
    dsimp only [Ψ]; simp_rw [real_inner_smul_left, mul_pow, integral_const_mul]
    have hc4 : ((√(2 : ℝ))⁻¹) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀
      (Real.one_le_sqrt.mpr one_le_two))
    exact (mul_le_mul_of_nonneg_right hc4 (integral_nonneg fun _ ↦ by positivity)).trans
      ((one_mul _).trans_le (hmom4 p k))
  exact tendstoUniformlyInDistributionRV_multiGroupNormSqStatUncentered (fun _ ↦
    tendsto_add_atTop_nat 1) (fun p _ ↦ μ p) Ψ b δ 3
    (fun p _ ↦ ((h4 p).const_smul (√(2 : ℝ))⁻¹).ae_eq (ae_of_all _ fun _ ↦ rfl))
    (fun p _ ↦ by dsimp only [Ψ]; rw [integral_smul, hmean p, smul_zero])
    hδ_nn hpos hcov2 hmom4_2 htail
end NonVacuity
end Papers.arxiv_2403_16328
