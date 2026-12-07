module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tvrtko Tadić, Cassiano Becker, Jennifer
   Neville, "Node Similarities under Random Projections: Limits and Pathological Cases",
   arXiv:2404.10148 (v2), https://arxiv.org/abs/2404.10148. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2404_10148.Defs
public import Papers.arxiv_2404_10148.Rotation
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2404_10148.SubGammaAppendix
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# Asymptotic and Finite-Sample Theory for Projected Dot Products (`arXiv:2404.10148v2`)

Formalizes Appendix §A.3 and `propo:dotProduct` (`paper_appendix.tex:41-72, 394-669`):
sign-change probabilities, first/second moments, CLT, MGF/Laplace and sub-gamma bounds,
upper/lower concentration, Johnson–Lindenstrauss dot-product bounds, and comparisons with
Kabán (2015) and Kang (2021) / Achlioptas (2003).
-/

public section

namespace Papers.arxiv_2404_10148

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

section Helpers

/-- Event probabilities on `extProjMeasure q n` depending only on `Q` equal those on
`jlGaussianMatrixMeasure q n`. -/
lemma measureReal_extProjMeasure_fst (q n : ℕ) (s : Set (Fin q → Fin n → ℝ)) :
    (extProjMeasure q n).real {p | p.1 ∈ s} = (jlGaussianMatrixMeasure q n).real s := by
  rw [show {p : (Fin q → Fin n → ℝ) × _ | p.1 ∈ s} = s ×ˢ univ from by ext p; simp,
    extProjMeasure_def, Measure.real, Measure.prod_prod, measure_univ, mul_one]; rfl

private lemma measureReal_jl_eq_of_ae {q n : ℕ} {P : (Fin q → Fin n → ℝ) → Prop}
    {f : (Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q) → ℝ} {ν : Measure ℝ}
    (hf : HasLaw f ν (extProjMeasure q n)) {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ᵐ p ∂extProjMeasure q n, P p.1 ↔ f p ∈ s) :
    (jlGaussianMatrixMeasure q n).real {Q | P Q} = ν.real s := by
  rw [← measureReal_extProjMeasure_fst q n _, measureReal_congr (h.mono fun _ hp ↦ hp :
    ({p : _ × _ | p.1 ∈ {Q | P Q}} : Set _) =ᵐ[_] f ⁻¹' s), Measure.real,
    ← Measure.map_apply_of_aemeasurable hf.aemeasurable hs, hf.map_eq]; rfl

private lemma gaussian_inner_eq_unnorm_div {q n : ℕ} (hq : 0 < q) (Q : Fin q → Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ⟪gaussianProjectionLinearMap Q x,
      gaussianProjectionLinearMap Q y⟫ = ⟪unnormalizedProjLinearMap Q x,
      unnormalizedProjLinearMap Q y⟫ / (q : ℝ) := by
  rw [inner_unnormalizedProjLinearMap hq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne')]

private lemma dotProduct_unit_eq_unnorm {q n : ℕ} (hq : 0 < q) (Q : Fin q → Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ⟪gaussianProjectionLinearMap Q x,
      gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖) = ⟪unnormalizedProjLinearMap Q
      (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫ / (q : ℝ) := by
  rw [unitVec_def, unitVec_def, map_smul, map_smul, inner_smul_left, inner_smul_right,
    conj_trivial, inner_unnormalizedProjLinearMap hq]; field_simp [Nat.cast_ne_zero.mpr hq.ne']

private lemma measureReal_Iio_neg_eq_Ioi (ν : Measure ℝ) (hν : ν.map (-·) = ν) (a : ℝ) :
    ν.real (Iio (-a)) = ν.real (Ioi a) := by
  simp only [Measure.real]; conv_lhs => rw [← hν]
  rw [Measure.map_apply measurable_neg measurableSet_Iio]; congr 2; ext; simp

private lemma gaussianReal_Iio_Ioi_zero : (gaussianReal (0 : ℝ) 1).real (Iio 0) = 1 / 2 ∧
    (gaussianReal (0 : ℝ) 1).real (Ioi 0) = 1 / 2 := by
  set ν := gaussianReal (0 : ℝ) 1
  have hIio := neg_zero (G := ℝ) ▸ measureReal_Iio_neg_eq_Ioi ν
    (by simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)) 0
  have hsum : ν.real (Iio 0) + ν.real (Ioi 0) = 1 := by
    rw [← measureReal_union (disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2) measurableSet_Ioi,
      Iio_union_Ioi, measureReal_compl (measurableSet_singleton 0)]
    simp [Measure.real, ν, (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton]
  exact ⟨by linarith, by linarith⟩

private lemma meas_gauss_inner (q n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : Measurable fun Q :
    Fin q → Fin n → ℝ ↦ ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ :=
  continuous_inner.measurable.comp ((measurable_gaussianProjectionLinearMap x).prodMk
    (measurable_gaussianProjectionLinearMap y))

private lemma cos_unit_neg {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    cosineSimilarity (-x) y = -cosineSimilarity x y ∧ unitVec (-x) = -unitVec x :=
  ⟨by simp [cosineSimilarity_def, neg_div], by simp [unitVec_def]⟩

private lemma mr_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p q : Ω → Prop} (hpq : ∀ ω, p ω → q ω) {b : ℝ} (h : μ.real {ω | q ω} ≤ b) :
    μ.real {ω | p ω} ≤ b :=
  (measureReal_mono fun _ hω ↦ Set.mem_ofPred_eq.mpr (hpq _ (Set.mem_ofPred_eq.mp hω))).trans h

private lemma memLp_sq_of_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 4 μ) : MemLp (fun x ↦ f x ^ 2) 2 μ :=
  have : ENNReal.HolderTriple 4 4 2 := ⟨by rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  by rw [show (fun x ↦ f x ^ 2) = f * f from funext fun _ ↦ sq _]; exact hf.mul hf
end Helpers

section SignChange
/-- Orthogonal sign-change probability (`propo:signChange` (a)). -/
theorem propo_signChange_zero {q n : ℕ} (hq : 1 ≤ q) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ⟪x, y⟫ = 0) : (jlGaussianMatrixMeasure q n).real
      {Q | ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ < 0} = 1 / 2 ∧
      (jlGaussianMatrixMeasure q n).real
        {Q | 0 < ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫} = 1 / 2 := by
  obtain ⟨hM, hN, -, -, hdot, -⟩ := representationTheorem hq hx hy
  have hM₀ := hasLaw_head_of_multivariateGaussian hq hM
  have hN_ae := (ae_ne_zero_of_multivariateGaussian hq hN).mono fun _ hp ↦ norm_pos_iff.mpr hp
  have hc := div_pos (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)) (Nat.cast_pos.mpr hq)
  have hdot_eq p : ⟪gaussianProjectionLinearMap p.1 x, gaussianProjectionLinearMap p.1 y⟫ =
      (‖x‖ * ‖y‖ / (q : ℝ)) * ‖rotVecN y (q := q) p‖ * rotVecM hq x y (q := q) p ⟨0, hq⟩ := by
    rw [gaussian_inner_eq_unnorm_div hq, hdot p]; simp [cosineSimilarity_def, hxy]; ring
  refine ⟨(measureReal_jl_eq_of_ae hM₀ measurableSet_Iio (s := Iio 0) (hN_ae.mono fun p hp ↦ by
      have := mul_pos hc hp; simp only [mem_Iio, hdot_eq]
      exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩)).trans gaussianReal_Iio_Ioi_zero.1,
    (measureReal_jl_eq_of_ae hM₀ measurableSet_Ioi (s := Ioi 0) (hN_ae.mono fun p hp ↦ by
      simp only [mem_Ioi, hdot_eq]; exact mul_pos_iff_of_pos_left (mul_pos hc hp))).trans
      gaussianReal_Iio_Ioi_zero.2⟩

private lemma propo_signChange_pos {q n : ℕ} (hq : 1 ≤ q) {x y : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < ⟪x, y⟫) (hcos : cosineSimilarity x y ≠ 1) : (jlGaussianMatrixMeasure q n).real
        {Q | ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ < 0} =
      (studentTMeasure (q : ℝ)).real
        (Ioi (|cosineSimilarity x y| * √(q : ℝ) / √(1 - cosineSimilarity x y ^ 2))) := by
  obtain ⟨hx, hy⟩ : x ≠ 0 ∧ y ≠ 0 := ⟨fun h ↦ by simp [h] at hpos, fun h ↦ by simp [h] at hpos⟩
  have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq; set ρ := cosineSimilarity x y
  have hρp : 0 < ρ := show 0 < cosineSimilarity x y from (cosineSimilarity_def x y).symm ▸
    div_pos hpos (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))
  have hs1ρ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr
    (by nlinarith [lt_of_le_of_ne (cosineSimilarity_mem_Icc x y).2 hcos])
  obtain ⟨hM, hN, -, hpair, hdot, -⟩ := representationTheorem hq hx hy
  let M := rotVecM hq x y (q := q); let N := rotVecN y (q := q)
  refine (measureReal_jl_eq_of_ae (hasLaw_studentT_of_gaussian_chiSquared hq_real
      (indepFun_head_normSq hq hpair) (hasLaw_head_of_multivariateGaussian hq hM)
      (hasLaw_norm_sq_of_multivariateGaussian hN)) measurableSet_Iio (s := Iio (-(|ρ| * √(q : ℝ) /
      √(1 - ρ ^ 2)))) ((ae_ne_zero_of_multivariateGaussian hq hN).mono fun p hp ↦ by
    have hp := norm_pos_iff.mpr hp
    have hid := mul_pos (div_pos (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)) hq_real) hp
    rw [gaussian_inner_eq_unnorm_div hq, hdot p, mem_Iio, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hp.le, div_div_eq_mul_div, abs_of_pos hρp, ← neg_div,
      show ‖x‖ * ‖y‖ * (ρ * ‖N p‖ ^ 2 + M p ⟨0, hq⟩ * ‖N p‖ * √(1 - ρ ^ 2)) / (q : ℝ) =
        (‖x‖ * ‖y‖ / (q : ℝ)) * ‖N p‖ * (ρ * ‖N p‖ + M p ⟨0, hq⟩ * √(1 - ρ ^ 2)) by ring,
      div_lt_div_iff₀ hp hs1ρ]
    exact ⟨fun h ↦ by nlinarith [neg_of_mul_neg_right h hid.le, Real.sqrt_pos.mpr hq_real],
      fun h ↦ mul_neg_of_pos_of_neg hid (neg_of_mul_neg_left (by nlinarith : (ρ * ‖N p‖ +
        M p ⟨0, hq⟩ * √(1 - ρ ^ 2)) * √(q : ℝ) < 0) (Real.sqrt_pos.mpr hq_real).le)⟩)).trans
    (measureReal_Iio_neg_eq_Ioi _ (studentTMeasure_map_neg (q : ℝ)) _)

/-- Exact Student-t sign-change probability (`propo:signChange` (b)). -/
theorem propo_signChange {q n : ℕ} (hq : 1 ≤ q) {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : ⟪x, y⟫ ≠ 0) (hρ : |cosineSimilarity x y| < 1) :
    (jlGaussianMatrixMeasure q n).real {Q | ⟪gaussianProjectionLinearMap Q x,
        gaussianProjectionLinearMap Q y⟫ / ⟪x, y⟫ < 0} = (studentTMeasure (q : ℝ)).real
      (Ioi (|cosineSimilarity x y| * √(q : ℝ) / √(1 - cosineSimilarity x y ^ 2))) := by
  let f (Q : Fin q → Fin n → ℝ) :=
    ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫
  rcases lt_or_gt_of_ne hxy with hneg | hpos
  · rw [show {Q | f Q / ⟪x, y⟫ < 0} = {Q | ⟪gaussianProjectionLinearMap Q (-x),
          gaussianProjectionLinearMap Q y⟫ < 0} from by ext; simp [f, div_lt_iff_of_neg hneg],
      propo_signChange_pos hq (by rw [inner_neg_left]; linarith : 0 < ⟪-x, y⟫)
        (by rw [(cos_unit_neg x y).1]; linarith [(abs_lt.mp hρ).1]), (cos_unit_neg x y).1,
      abs_neg, neg_sq]
  · rw [show {Q | f Q / ⟪x, y⟫ < 0} = {Q | f Q < 0} from by ext; simp [div_lt_iff₀ hpos]]
    exact propo_signChange_pos hq hpos (abs_lt.mp hρ).2.ne

/-- Appendix specialization (`propo:signChangeAppendix`, `paper_appendix.tex:64-68`). -/
theorem propo_signChangeAppendix {q n : ℕ} (hq : 1 ≤ q) {p₁ p₂ : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < ⟪p₂, p₁⟫) (hcos : cosineSimilarity p₂ p₁ ≠ 1) : (jlGaussianMatrixMeasure q n).real
        {Q | ⟪gaussianProjectionLinearMap Q p₂, gaussianProjectionLinearMap Q p₁⟫ < 0} =
      (studentTMeasure (q : ℝ)).real
        (Ioi (|cosineSimilarity p₂ p₁| * √(q : ℝ) / √(1 - cosineSimilarity p₂ p₁ ^ 2))) :=
  propo_signChange_pos hq hpos hcos
end SignChange

section ExpectationVariance
private lemma memLp_id_chiSquaredMeasure {k : ℝ≥0} (p : ℝ≥0) :
    MemLp (id : ℝ → ℝ) p (chiSquaredMeasure (k : ℝ)) := by
  have _ := isProbabilityMeasure_chiSquaredMeasure k.coe_nonneg
  simpa [show ((fun x : ℝ ↦ x - (k : ℝ)) + fun _ ↦ (k : ℝ)) = id from funext fun _ ↦ by simp]
    using ((hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure k).memLp p).add (memLp_const (k : ℝ))

private lemma dotProduct_unit_memLp_and_moments {q n : ℕ} (hq : 1 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    let Y : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖)
    MemLp Y 2 (jlGaussianMatrixMeasure q n) ∧ ∫ Q, Y Q ∂jlGaussianMatrixMeasure q n =
      cosineSimilarity x y ∧ Var[Y; jlGaussianMatrixMeasure q n] =
      (1 + cosineSimilarity x y ^ 2) / (q : ℝ) := by
  intro Y; have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq; set μ := extProjMeasure q n
  set ρ := cosineSimilarity x y; set s := √(1 - ρ ^ 2)
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp (abs_cosineSimilarity_le_one x y)]
  obtain ⟨hM, hN, -, hpair, hdot, -⟩ := representationTheorem hq hx hy
  let M₀ p := rotVecM hq x y (q := q) p ⟨0, hq⟩; let U p := ‖rotVecN y (q := q) p‖ ^ 2
  have hM₀_law := hasLaw_head_of_multivariateGaussian hq hM
  have hU_law := hasLaw_norm_sq_of_multivariateGaussian hN
  have hInd := indepFun_head_normSq hq hpair; have hmp := measurePreserving_fst_extProjMeasure q n
  have hM₀_4 : MemLp M₀ 4 μ := by simpa using hM₀_law.memLp (memLp_id_gaussianReal 4)
  have hU_4 : MemLp U 4 μ := by simpa using hU_law.memLp (memLp_id_chiSquaredMeasure (k := q) 4)
  have hM₀_2 : MemLp M₀ 2 μ := hM₀_4.mono_exponent (by norm_num)
  have hU_2 : MemLp U 2 μ := hU_4.mono_exponent (by norm_num)
  have hM₀sq_2 := memLp_sq_of_four hM₀_4
  have hMN_2 : MemLp (fun p ↦ M₀ p * √(U p)) 2 μ := (memLp_two_iff_integrable_sq_norm
    (hM₀_law.aemeasurable.mul hU_law.aemeasurable.sqrt).aestronglyMeasurable).mpr
    ((hM₀sq_2.integrable_mul hU_2).congr (.of_forall fun p ↦ by simp [mul_pow, M₀, U]))
  have hY_ext : Y ∘ Prod.fst = fun p ↦ (ρ / (q : ℝ)) * U p +
      (s / (q : ℝ)) * (M₀ p * √(U p)) := funext fun p ↦ by
    dsimp [Y, M₀, U]; rw [gaussian_inner_eq_unnorm_div hq, hdot p, Real.sqrt_sq (norm_nonneg _)]
    dsimp [s]; field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]; ring
  have hY_meas : Measurable Y := (meas_gauss_inner q n x y).div_const _
  have hY_2 : MemLp Y 2 (jlGaussianMatrixMeasure q n) := by
    rw [← hmp.map_eq, memLp_map_measure_iff (hmp.map_eq ▸ hY_meas.aestronglyMeasurable)
      hmp.aemeasurable, hY_ext]; exact (hU_2.const_mul _).add (hMN_2.const_mul _)
  have _ := isProbabilityMeasure_chiSquaredMeasure hq_real.le
  have hM₀_int : ∫ p, M₀ p ∂μ = 0 := hM₀_law.integral_eq.trans (by simp)
  have hM₀sq_int : ∫ p, M₀ p ^ 2 ∂μ = 1 := ((HasLaw.comp ⟨by fun_prop, gaussianReal_map_sq⟩
    hM₀_law).integral_eq : ∫ p, M₀ p ^ 2 ∂μ = _).trans (integral_id_chiSquaredMeasure zero_le_one)
  have hU_int : ∫ p, U p ∂μ = (q : ℝ) :=
    hU_law.integral_eq.trans (integral_id_chiSquaredMeasure hq_real.le)
  have hUsq_int : ∫ p, U p ^ 2 ∂μ = (q : ℝ) * ((q : ℝ) + 2) := by
    have hv := (variance_id_chiSquaredMeasure hq_real.le).symm.trans (variance_eq_sub
      (by simpa using memLp_id_chiSquaredMeasure (k := (q : ℝ≥0)) 2))
    simp only [Pi.pow_apply, id_eq, integral_id_chiSquaredMeasure hq_real.le] at hv
    rw [← hU_law.map_eq, integral_map hU_law.aemeasurable (hU_law.map_eq ▸ (by fun_prop))] at hv
    linarith
  have hMN_int : ∫ p, M₀ p * √(U p) ∂μ = 0 :=
    ((hInd.comp measurable_id Real.continuous_sqrt.measurable).integral_fun_mul_eq_mul_integral
      hM₀_2.aestronglyMeasurable hU_law.aemeasurable.sqrt.aestronglyMeasurable).trans
      (by rw [show (∫ p, (id ∘ M₀) p ∂μ) = 0 from hM₀_int, zero_mul])
  have hY_int : ∫ Q, Y Q ∂jlGaussianMatrixMeasure q n = ρ := by
    rw [← hmp.map_eq, integral_map hmp.aemeasurable hY_meas.aestronglyMeasurable,
      show (fun p ↦ Y p.1) = Y ∘ Prod.fst from rfl, hY_ext, integral_add ((hU_2.integrable
        one_le_two).const_mul _) ((hMN_2.integrable one_le_two).const_mul _), integral_const_mul,
      integral_const_mul, hU_int, hMN_int, mul_zero, add_zero]; field_simp [hq_real.ne']
  have hYsq_int : ∫ p, Y p.1 ^ 2 ∂μ = ρ ^ 2 + (1 + ρ ^ 2) / (q : ℝ) := by
    let f₁ p := (ρ ^ 2 / (q : ℝ) ^ 2) * U p ^ 2
    let f₂ p := (2 * ρ * s / (q : ℝ) ^ 2) * (M₀ p * (√(U p) * U p))
    let f₃ p := (s ^ 2 / (q : ℝ) ^ 2) * (M₀ p ^ 2 * U p)
    have hT1 : Integrable f₁ μ := ((memLp_sq_of_four hU_4).integrable one_le_two).const_mul _
    have hT2 : Integrable f₂ μ := ((hU_2.integrable_mul hMN_2).const_mul
      (2 * ρ * s / (q : ℝ) ^ 2)).congr (.of_forall fun _ ↦ by dsimp [f₂]; ring)
    have hT3 : Integrable f₃ μ := (hM₀sq_2.integrable_mul hU_2).const_mul _
    have hInd_MNU : M₀ ⟂ᵢ[μ] (fun p ↦ √(U p) * U p) :=
      hInd.comp measurable_id (Real.continuous_sqrt.measurable.mul measurable_id)
    have hInd_MsqU : (fun p ↦ M₀ p ^ 2) ⟂ᵢ[μ] U :=
      hInd.comp (continuous_pow 2).measurable measurable_id
    rw [show (fun p ↦ Y p.1 ^ 2) = fun p ↦ (f₁ p + f₂ p) + f₃ p from funext fun p ↦ by
        have hp := congrFun hY_ext p; simp only [Function.comp_apply] at hp
        rw [hp, add_sq]; simp only [f₁, f₂, f₃, mul_pow, U, Real.sq_sqrt (sq_nonneg _)]; ring,
      integral_add (hT1.fun_add hT2) hT3, integral_add hT1 hT2]
    dsimp only [f₁, f₂, f₃]; rw [integral_const_mul, integral_const_mul, integral_const_mul,
      hInd_MNU.integral_fun_mul_eq_mul_integral hM₀_2.aestronglyMeasurable
        (hU_law.aemeasurable.sqrt.mul hU_law.aemeasurable).aestronglyMeasurable,
      hInd_MsqU.integral_fun_mul_eq_mul_integral hM₀sq_2.aestronglyMeasurable
        hU_2.aestronglyMeasurable, hM₀_int, zero_mul, mul_zero, add_zero, hUsq_int, hM₀sq_int,
      one_mul, hU_int, Real.sq_sqrt h1ρ]; field_simp [hq_real.ne']; ring
  exact ⟨hY_2, hY_int, by rw [variance_eq_sub hY_2, Pi.pow_def, hY_int, ← hmp.map_eq,
    integral_map hmp.aemeasurable (hY_meas.pow_const 2).aestronglyMeasurable,
    show ∫ p, (fun Q ↦ Y Q ^ 2) p.1 ∂μ = ∫ p, Y p.1 ^ 2 ∂μ from rfl, hYsq_int]; ring⟩

/-- Integrability of the normalized projected dot product under `jlGaussianMatrixMeasure q n`. -/
theorem integrable_dotProduct_unit {q n : ℕ} (hq : 1 ≤ q) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) : Integrable (fun Q : Fin q → Fin n → ℝ ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖))
      (jlGaussianMatrixMeasure q n) :=
  (dotProduct_unit_memLp_and_moments hq hx hy).1.integrable one_le_two

/-- Expectation of the normalized projected dot product (`paper_appendix.tex:441`). -/
theorem integral_dotProduct_unit {q n : ℕ} (hq : 1 ≤ q) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) : ∫ Q : Fin q → Fin n → ℝ, ⟪gaussianProjectionLinearMap Q x,
      gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖) ∂jlGaussianMatrixMeasure q n =
      cosineSimilarity x y :=
  (dotProduct_unit_memLp_and_moments hq hx hy).2.1

/-- Square-integrability of the normalized projected dot product. -/
theorem memLp_two_dotProduct_unit {q n : ℕ} (hq : 1 ≤ q) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) : MemLp (fun Q : Fin q → Fin n → ℝ ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖))
      2 (jlGaussianMatrixMeasure q n) :=
  (dotProduct_unit_memLp_and_moments hq hx hy).1

/-- Variance `(1 + ρ²) / q` of the normalized projected dot product (`paper_appendix.tex:441`). -/
theorem variance_dotProduct_unit {q n : ℕ} (hq : 1 ≤ q) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) : Var[fun Q : Fin q → Fin n → ℝ ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖);
      jlGaussianMatrixMeasure q n] = (1 + cosineSimilarity x y ^ 2) / (q : ℝ) :=
  (dotProduct_unit_memLp_and_moments hq hx hy).2.2
end ExpectationVariance

section AsymptoticNormality
private lemma measurePreserving_prefix_jl {q n : ℕ} :
    MeasurePreserving (fun (ω : ℕ → Fin n → ℝ) (i : Fin q) ↦ ω i.1)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1)
      (jlGaussianMatrixMeasure q n) := by
  let rowLaw : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  refine ⟨by fun_prop, ?_⟩; rw [jlGaussianMatrixMeasure_def]; symm
  refine Measure.pi_eq fun s hs ↦ ?_
  let t k := if hk : k < q then s ⟨k, hk⟩ else Set.univ
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), show (fun (ω : ℕ → Fin n → ℝ)
      (i : Fin q) ↦ ω i.1) ⁻¹' Set.pi Set.univ s = Set.pi ↑(Finset.range q) t from by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      exact ⟨fun h _ hk ↦ by simp [t, hk, h ⟨_, hk⟩], fun h i ↦ by
        simpa [t, i.isLt] using h i.1 i.isLt⟩, Measure.infinitePi_pi _ fun k hk ↦ by
      simpa [t, Finset.mem_range.mp hk] using hs _,
    ← Fin.prod_univ_eq_prod_range (fun k ↦ rowLaw (t k)) q]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [t, i.isLt, rowLaw]

/-- Asymptotic normality of the normalized projected dot product
(`paper_appendix.tex:460-467`). -/
theorem thm_dotProduct_clt {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    AsymptoticallyNormal (fun q (Q : Fin q → Fin n → ℝ) ↦ ⟪gaussianProjectionLinearMap Q x,
        gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖))
      (fun q ↦ jlGaussianMatrixMeasure q n) (cosineSimilarity x y)
      (1 + cosineSimilarity x y ^ 2) := by
  let rowLaw : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  let P_inf := Measure.infinitePi fun _ : ℕ ↦ rowLaw
  let w₀ (g : Fin n → ℝ) := (∑ j, g j * unitVec x j) * (∑ j, g j * unitVec y j)
  let W (k : ℕ) (ω : ℕ → Fin n → ℝ) := w₀ (ω k); have hw₀ : Measurable w₀ := by fun_prop
  let Y (q : ℕ) (Q : Fin q → Fin n → ℝ) :=
    ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖)
  have hW_law k : HasLaw (W k) (rowLaw.map w₀) P_inf := HasLaw.comp ⟨hw₀.aemeasurable, rfl⟩
    (measurePreserving_eval_infinitePi (fun _ ↦ rowLaw) k).hasLaw
  have hW0_Y₁ : IdentDistrib (W 0) (Y 1) P_inf (jlGaussianMatrixMeasure 1 n) :=
    (hW_law 0).identDistrib <| by
      rw [show Y 1 = w₀ ∘ (fun Q : Fin 1 → Fin n → ℝ ↦ Q 0) from funext fun Q ↦ by
        dsimp [Y, w₀]; rw [dotProduct_unit_eq_unnorm one_pos, Nat.cast_one, div_one,
          PiLp.inner_apply, Fin.sum_univ_one]; simp [RCLike.inner_apply, conj_trivial, mul_comm]]
      exact HasLaw.comp ⟨hw₀.aemeasurable, rfl⟩ ((jlGaussianMatrixMeasure_def 1 n).symm ▸
        (measurePreserving_eval (fun _ : Fin 1 ↦ rowLaw) 0).hasLaw)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 (1 + cosineSimilarity x y ^ 2).toNNReal) (Y := (id : ℝ → ℝ))
    (by rw [hW0_Y₁.variance_eq, show Var[Y 1; jlGaussianMatrixMeasure 1 n] = 1 +
          cosineSimilarity x y ^ 2 by simpa [Y] using variance_dotProduct_unit le_rfl hx hy]
        exact HasLaw.id) (hW0_Y₁.memLp_iff.mpr (memLp_two_dotProduct_unit le_rfl hx hy))
    (iIndepFun_infinitePi fun _ ↦ hw₀) fun k ↦ (hW_law k).identDistrib (hW_law 0)
  have hmeas_q (q : ℕ) : Measurable fun Q ↦ √(q : ℝ) * (Y q Q - cosineSimilarity x y) :=
    measurable_const.mul (((meas_gauss_inner q n x y).div_const _).sub_const _)
  rw [asymptoticallyNormal_def]; refine ⟨fun q ↦ (hmeas_q q).aemeasurable,
    measurable_id.aemeasurable, hclt.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with q hq; apply ProbabilityMeasure.toMeasure_injective
  have hmp := measurePreserving_prefix_jl (q := q) (n := n)
  dsimp; rw [show (fun ω : ℕ → Fin n → ℝ ↦ (√(q : ℝ))⁻¹ * (∑ k ∈ Finset.range q, W k ω -
        (q : ℝ) * P_inf[W 0])) = (fun Q ↦ √(q : ℝ) * (Y q Q - cosineSimilarity x y)) ∘
      (fun (ω : ℕ → Fin n → ℝ) (i : Fin q) ↦ ω i.1) from funext fun ω ↦ by
      simp only [Function.comp_apply, hW0_Y₁.integral_eq.trans
        (integral_dotProduct_unit le_rfl hx hy), Y]; rw [dotProduct_unit_eq_unnorm hq]
      simp only [PiLp.inner_apply, unnormalizedProjLinearMap_apply, RCLike.inner_apply,
        conj_trivial, ← Fin.sum_univ_eq_sum_range (fun k ↦ W k ω) q, W, w₀]
      simp_rw [mul_comm (∑ j, _ * unitVec x j)]; field_simp [(Nat.cast_pos.mpr hq).ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg q)], ← Measure.map_map (hmeas_q q) hmp.measurable,
    hmp.map_eq]

/-- Unnormalized dot-product asymptotic normality (`cor:CLTDotProd`,
`paper_appendix.tex:480-486`): holds for **all** `x, y : EuclideanSpace ℝ (Fin n)`, including
`x = 0` or `y = 0`. -/
theorem cor_CLTDotProd {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    AsymptoticallyNormal (fun q (Q : Fin q → Fin n → ℝ) ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫)
      (fun q ↦ jlGaussianMatrixMeasure q n) ⟪x, y⟫ (‖x‖ ^ 2 * ‖y‖ ^ 2 + ⟪x, y⟫ ^ 2) := by
  rw [asymptoticallyNormal_def]; refine ⟨fun q ↦ (measurable_const.mul
    ((meas_gauss_inner q n x y).sub_const _)).aemeasurable, measurable_id.aemeasurable, ?_⟩
  by_cases hxy : x = 0 ∨ y = 0
  · rcases hxy with rfl | rfl <;> simpa [Measure.map_const] using tendsto_const_nhds
  · push Not at hxy; obtain ⟨hx, hy⟩ := hxy
    have hx0 := norm_ne_zero_iff.mpr hx; have hy0 := norm_ne_zero_iff.mpr hy
    let s := ‖x‖ * ‖y‖; let v := (‖x‖ ^ 2 * ‖y‖ ^ 2 + ⟪x, y⟫ ^ 2).toNNReal
    have hclt := ((asymptoticallyNormal_def _ _ _ _).mp
      (thm_dotProduct_clt hx hy)).continuous_comp (g := fun t : ℝ ↦ s * t)
      (continuous_const.mul continuous_id)
    have hvar : NNReal.mk (s ^ 2) (sq_nonneg _) * (1 + cosineSimilarity x y ^ 2).toNNReal = v :=
      NNReal.eq <| by simp only [NNReal.coe_mul, NNReal.coe_mk, s, v, Real.coe_toNNReal _
        (add_nonneg zero_le_one (sq_nonneg _)), Real.coe_toNNReal _ (by positivity :
        0 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 + ⟪x, y⟫ ^ 2), cosineSimilarity_def]; field_simp [hx0, hy0]
    rw [show (⟨(gaussianReal 0 v).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 (1 + cosineSimilarity x y ^ 2).toNNReal).map ((fun t ↦ s * t) ∘ id),
          inferInstance⟩ from ProbabilityMeasure.toMeasure_injective (by
        dsimp; rw [gaussianReal_map_const_mul, mul_zero, hvar, Measure.map_id])]
    refine hclt.tendsto.congr fun q ↦ ProbabilityMeasure.toMeasure_injective ?_
    exact congrArg (fun f ↦ (jlGaussianMatrixMeasure q n).map f) (funext fun Q ↦ by
      simp only [Function.comp_apply, cosineSimilarity_def, s]; field_simp [hx0, hy0])

/-- Summary Proposition `propo:dotProduct` part (a) (`paper_appendix.tex:44`). -/
theorem propo_dotProduct_clt {ι : Type*} {n : ℕ} (p : ι → EuclideanSpace ℝ (Fin n)) (i j : ι) :
    AsymptoticallyNormal (fun q (Q : Fin q → Fin n → ℝ) ↦
      ⟪gaussianProjectionLinearMap Q (p i), gaussianProjectionLinearMap Q (p j)⟫)
      (fun q ↦ jlGaussianMatrixMeasure q n) ⟪p i, p j⟫
      (‖p j‖ ^ 2 * ‖p i‖ ^ 2 + ⟪p j, p i⟫ ^ 2) := by
  simpa only [mul_comm (‖p j‖ ^ 2) (‖p i‖ ^ 2), real_inner_comm (p j) (p i)] using
    cor_CLTDotProd (p i) (p j)
end AsymptoticNormality

section MGFAndLaplace
/-- Equivalence between `-1 < l * (1 - ρ) ∧ l * (1 + ρ) < 1` and `l ∈ (-(1 - ρ)⁻¹, (1 + ρ)⁻¹)`. -/
lemma mem_Ioo_inv_sub_add_iff {ρ l : ℝ} (hρ : |ρ| < 1) :
    (-1 < l * (1 - ρ) ∧ l * (1 + ρ) < 1) ↔ l ∈ Ioo (-(1 - ρ)⁻¹) ((1 + ρ)⁻¹) := by
  have ⟨h1m, h1p⟩ : 0 < 1 - ρ ∧ 0 < 1 + ρ :=
    ⟨by linarith [(abs_lt.mp hρ).2], by linarith [(abs_lt.mp hρ).1]⟩
  rw [mem_Ioo, neg_lt]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by nlinarith [mul_inv_cancel₀ h1m.ne', inv_pos.mpr h1m],
      by nlinarith [mul_inv_cancel₀ h1p.ne', inv_pos.mpr h1p]⟩,
    fun ⟨_, _⟩ ↦ ⟨by nlinarith [mul_inv_cancel₀ h1m.ne', h1m],
      by nlinarith [mul_inv_cancel₀ h1p.ne', h1p]⟩⟩

/-- Moment-generating function of the unnormalized unit dot product (`mgf:dotprod`, L506–513). -/
theorem mgf_dotprod {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    {l : ℝ} (hl1 : -1 < l * (1 - cosineSimilarity x y))
    (hl2 : l * (1 + cosineSimilarity x y) < 1) :
    Integrable (fun Q : Fin q → Fin n → ℝ ↦ Real.exp (l * ⟪unnormalizedProjLinearMap Q
        (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫)) (jlGaussianMatrixMeasure q n) ∧
      mgf (fun Q : Fin q → Fin n → ℝ ↦ ⟪unnormalizedProjLinearMap Q (unitVec x),
          unnormalizedProjLinearMap Q (unitVec y)⟫) (jlGaussianMatrixMeasure q n) l =
        ((1 - l * (1 + cosineSimilarity x y)) * (1 - l * (cosineSimilarity x y - 1))) ^
          (-(q : ℝ) / 2) := by
  set ρ := cosineSimilarity x y; let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
    ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨(integrable_const 1).congr (.of_forall fun _ ↦ by simp [PiLp.inner_apply]), by
      change mgf Z _ l = _; simp [mgf, Z, PiLp.inner_apply, Measure.real]⟩
  · have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp (abs_cosineSimilarity_le_one x y)]
    obtain ⟨hM, hN, -, hpair, hdot, -⟩ := representationTheorem hq hx hy
    let M₀ p := rotVecM hq x y (q := q) p ⟨0, hq⟩; let U p := ‖rotVecN y (q := q) p‖ ^ 2
    have hpair_law := (indepFun_head_normSq hq hpair).hasLaw_prod
      (hasLaw_head_of_multivariateGaussian hq hM) (hasLaw_norm_sq_of_multivariateGaussian hN)
    have hZ_ext p : Z p.1 = ρ * U p + M₀ p * √(U p) * √(1 - ρ ^ 2) := by
      dsimp [Z, M₀, U]; rw [unitVec_def, unitVec_def, map_smul, map_smul, inner_smul_left,
        inner_smul_right, conj_trivial, hdot p, Real.sqrt_sq (norm_nonneg _)]
      field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]; ring
    let g (z : ℝ × ℝ) := Real.exp (l * (ρ * z.2 + z.1 * √z.2 * √(1 - ρ ^ 2)))
    set a := l * ρ + l ^ 2 * (1 - ρ ^ 2) / 2; let P := (1 - l * (1 + ρ)) * (1 - l * (ρ - 1))
    have hP : 0 < P := mul_pos (sub_pos.mpr hl2) (by linarith : 0 < 1 - l * (ρ - 1))
    have h12a : 1 - 2 * a = P := (by dsimp [a, P]; ring); have ha_lt : a < 2⁻¹ := by linarith
    have _ := isProbabilityMeasure_chiSquaredMeasure hq_real.le
    let ν := gaussianReal (0 : ℝ) 1; let χ := chiSquaredMeasure (q : ℝ)
    have hme : Measurable fun Q ↦ Real.exp (l * Z Q) := Real.continuous_exp.measurable.comp
      ((continuous_inner.measurable.comp ((measurable_unnormalizedProjLinearMap _).prodMk
        (measurable_unnormalizedProjLinearMap _))).const_mul l)
    have hmp := measurePreserving_fst_extProjMeasure q n; have hg : Measurable g := by fun_prop
    have hle : ∫⁻ Q, ENNReal.ofReal (Real.exp (l * Z Q)) ∂jlGaussianMatrixMeasure q n =
        ENNReal.ofReal (P ^ (-(q : ℝ) / 2)) := by
      rw [← hmp.map_eq, lintegral_map' hme.ennreal_ofReal.aemeasurable hmp.aemeasurable,
        show (fun p ↦ ENNReal.ofReal (Real.exp (l * Z p.1))) = fun p ↦ ENNReal.ofReal
          (g (M₀ p, U p)) from funext fun p ↦ by simp only [g, hZ_ext], ← lintegral_map'
        hg.ennreal_ofReal.aemeasurable hpair_law.aemeasurable, hpair_law.map_eq,
        lintegral_prod_symm _ hg.ennreal_ofReal.aemeasurable,
        lintegral_congr_ae ((ae_nonneg_chiSquaredMeasure (q : ℝ)).mono fun u hu ↦ by
          simp_rw [g, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _),
            show ∀ m, l * (m * √u * √(1 - ρ ^ 2)) = (l * √u * √(1 - ρ ^ 2)) * m from
              fun _ ↦ by ring]
          rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
            (integrable_exp_mul_gaussianReal _) (.of_forall fun _ ↦ Real.exp_nonneg _),
            show (∫ m : ℝ, Real.exp (_ * m) ∂ν) = mgf id ν _ from rfl,
            mgf_gaussianReal (μ := 0) (v := 1) HasLaw.id, ← ENNReal.ofReal_mul
            (Real.exp_nonneg _), ← Real.exp_add, show l * (ρ * u) + (0 * (l * √u *
              √(1 - ρ ^ 2)) + (1 : ℝ≥0) * (l * √u * √(1 - ρ ^ 2)) ^ 2 / 2) = a * u by
              simp [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt h1ρ, a]; ring]),
        ← ofReal_integral_eq_lintegral_ofReal (by
          change a ∈ integrableExpSet id χ; rw [integrableExpSet_id_chiSquaredMeasure hq_real]
          simpa [one_div] using ha_lt) (.of_forall fun _ ↦ Real.exp_nonneg _),
        show (∫ z : ℝ, Real.exp (a * z) ∂χ) = mgf id χ a from rfl,
        mgf_id_chiSquaredMeasure hq_real.le ha_lt, h12a, neg_div]
    exact ⟨⟨hme.aestronglyMeasurable, by
        simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (Real.exp_nonneg _)] using
          (hle ▸ ENNReal.ofReal_lt_top : _ < ∞)⟩, by
      change mgf Z (jlGaussianMatrixMeasure q n) l = _
      rw [mgf, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.exp_nonneg _)
        hme.aestronglyMeasurable, hle, ENNReal.toReal_ofReal (Real.rpow_nonneg hP.le _)]⟩

/-- Upper-side Laplace / cumulant bound (`eq:upperSideLaplace`, `paper_appendix.tex:528-533`). -/
theorem upperSideLaplace {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l * (1 + cosineSimilarity x y) < 1) :
    let ρ := cosineSimilarity x y
    let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
    Real.log (mgf (fun Q ↦ Z Q - (q : ℝ) * ρ) (jlGaussianMatrixMeasure q n) l) ≤
      l ^ 2 * (q : ℝ) * (1 + ρ ^ 2) / (2 * (1 - l * (1 + ρ))) := by
  intro ρ Z; have hρ := cosineSimilarity_mem_Icc x y
  have ⟨h1m, h1p⟩ : 0 ≤ 1 - ρ ∧ 0 ≤ 1 + ρ := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hf1 : 0 < 1 - l * (1 + ρ) := sub_pos.mpr hl1
  have hf2 : 0 < 1 - l * (ρ - 1) := by nlinarith [mul_nonneg hl0.le h1m]
  rw [show (fun Q ↦ Z Q - (q : ℝ) * ρ) = fun Q ↦ Z Q + (-(q : ℝ) * ρ) from funext fun _ ↦ by
      ring, mgf_add_const, (mgf_dotprod (q := q) hx hy (lt_of_lt_of_le (by norm_num)
      (mul_nonneg hl0.le h1m)) hl1).2, Real.log_mul (Real.rpow_pos_of_pos (mul_pos hf1 hf2)
      _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow (mul_pos hf1 hf2),
    Real.log_mul hf1.ne' hf2.ne']
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left ((add_le_add
    (lemma_inequality1_nonneg ⟨mul_nonneg hl0.le h1p, hl1⟩) ((lemma_inequality1_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hl0.le (sub_nonpos.mpr hρ.2))).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by nlinarith [mul_nonneg hl0.le h1p])))).trans_eq (add_div _ _ _).symm)
    (by positivity : 0 ≤ (q : ℝ) / 2)).trans_eq (by field_simp [hf1.ne']; ring))

/-- Lower-side Laplace / cumulant bound (`eq:lowerSideLaplace`, `paper_appendix.tex:534-537`). -/
theorem lowerSideLaplace {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l * (1 - cosineSimilarity x y) < 1) :
    let ρ := cosineSimilarity x y
    let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
    Real.log (mgf (fun Q ↦ -(Z Q - (q : ℝ) * ρ)) (jlGaussianMatrixMeasure q n) l) ≤
      l ^ 2 * (q : ℝ) * (1 + ρ ^ 2) / (2 * (1 - l * (1 - ρ))) := by
  obtain ⟨hc, hu⟩ := cos_unit_neg x y
  have h := upperSideLaplace (q := q) (neg_ne_zero.mpr hx) hy hl0 (by rwa [hc, ← sub_eq_add_neg])
  dsimp only at h; rw [hc, neg_sq, show 1 + -cosineSimilarity x y = 1 - cosineSimilarity x y by
    ring] at h; refine (le_of_eq ?_).trans h; congr 2; ext Q; simp [hu]; ring

/-- Right-tail `HasSubGammaMGF` property for `⟪Q x̃, Q ỹ⟫ - q ρ`. -/
theorem hasSubGammaMGF_dotProduct {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    let ρ := cosineSimilarity x y
    HasSubGammaMGF (fun Q : Fin q → Fin n → ℝ ↦ ⟪unnormalizedProjLinearMap Q (unitVec x),
        unnormalizedProjLinearMap Q (unitVec y)⟫ - (q : ℝ) * ρ)
      ((q : ℝ) * (1 + ρ ^ 2)).toNNReal (1 + ρ).toNNReal (jlGaussianMatrixMeasure q n) := by
  intro ρ; let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
    ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
  have hρ := cosineSimilarity_mem_Icc x y
  have ⟨h1p, h1m⟩ : 0 ≤ 1 + ρ ∧ 0 ≤ 1 - ρ := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hint {l : ℝ} (hl0 : 0 ≤ l) (hcl : l * (1 + ρ) < 1) :
      Integrable (fun Q ↦ Real.exp (l * (Z Q - (q : ℝ) * ρ))) (jlGaussianMatrixMeasure q n) :=
    ((mgf_dotprod (q := q) hx hy (lt_of_lt_of_le (by norm_num) (mul_nonneg hl0 h1m))
      hcl).1.const_mul (Real.exp (-(l * (q : ℝ) * ρ)))).congr (.of_forall fun Q ↦ by
      dsimp only [Z]; rw [← Real.exp_add]; congr 1; ring)
  rw [hasSubGammaMGF_iff, Real.coe_toNNReal _ h1p, Real.coe_toNNReal _ (by positivity)]
  refine ⟨fun l hl0 hcl ↦ hint hl0 (mul_comm (1 + ρ) l ▸ hcl), fun l hl0 hcl ↦ ?_⟩
  exact hl0.eq_or_lt.elim (fun h ↦ by subst h; simp) fun hlp ↦ by
    rw [mul_comm] at hcl
    exact (Real.exp_log (mgf_pos' (IsProbabilityMeasure.ne_zero _) (hint hlp.le hcl)) ▸
      Real.exp_le_exp.mpr (upperSideLaplace (q := q) hx hy hlp hcl)).trans_eq (by congr 1; ring)

/-- Left-tail `HasSubGammaMGF` property for `-(⟪Q x̃, Q ỹ⟫ - q ρ)`. -/
theorem hasSubGammaMGF_neg_dotProduct {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    let ρ := cosineSimilarity x y
    HasSubGammaMGF (fun Q : Fin q → Fin n → ℝ ↦ -(⟪unnormalizedProjLinearMap Q (unitVec x),
        unnormalizedProjLinearMap Q (unitVec y)⟫ - (q : ℝ) * ρ))
      ((q : ℝ) * (1 + ρ ^ 2)).toNNReal (1 - ρ).toNNReal (jlGaussianMatrixMeasure q n) := by
  have hn := hasSubGammaMGF_dotProduct (q := q) (neg_ne_zero.mpr hx) hy
  obtain ⟨hc, hu⟩ := cos_unit_neg x y; dsimp only at hn
  rw [hc, neg_sq, show 1 + -cosineSimilarity x y = 1 - cosineSimilarity x y by ring] at hn
  convert hn using 1; ext Q; simp [hu]; ring
end MGFAndLaplace

section ConcentrationAndJL
/-- Weak-inequality upper and lower concentration tails (`thm:upperLowerEstimates`). -/
theorem thm_upperLowerEstimates_le {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    let ρ := cosineSimilarity x y
    let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
    (jlGaussianMatrixMeasure q n).real {Q | t ≤ Z Q - (q : ℝ) * ρ} ≤
        Real.exp (-t ^ 2 / (2 * (q : ℝ) * (1 + ρ ^ 2) + 2 * (1 + ρ) * t)) ∧
      (jlGaussianMatrixMeasure q n).real {Q | Z Q - (q : ℝ) * ρ ≤ -t} ≤
        Real.exp (-t ^ 2 / (2 * (q : ℝ) * (1 + ρ ^ 2) + 2 * (1 - ρ) * t)) := by
  intro ρ Z; have hρ := cosineSimilarity_mem_Icc x y
  have hu := (hasSubGammaMGF_dotProduct (q := q) hx hy).measureReal_ge_le ht
  have hl := (hasSubGammaMGF_neg_dotProduct (q := q) hx hy).measureReal_ge_le ht
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by linarith [hρ.1])] at hu
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by linarith [hρ.2])] at hl
  exact ⟨hu.trans_eq (by congr 1; ring), (mr_mono (fun _ h ↦ show t ≤ -(Z _ - (q : ℝ) * ρ) by
    change Z _ - (q : ℝ) * ρ ≤ -t at h; linarith) hl).trans_eq (by congr 1; ring)⟩

/-- Two-sided strict exponential tail estimates (`thm:upperLowerEstimates`, L563–573). -/
theorem thm_upperLowerEstimates {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    let ρ := cosineSimilarity x y
    let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
    (jlGaussianMatrixMeasure q n).real {Q | t < Z Q - (q : ℝ) * ρ} ≤
        Real.exp (-t ^ 2 / (2 * (q : ℝ) * (1 + ρ ^ 2) + 2 * (1 + ρ) * t)) ∧
      (jlGaussianMatrixMeasure q n).real {Q | Z Q - (q : ℝ) * ρ < -t} ≤
        Real.exp (-t ^ 2 / (2 * (q : ℝ) * (1 + ρ ^ 2) + 2 * (1 - ρ) * t)) :=
  let ⟨hu, hl⟩ := thm_upperLowerEstimates_le (q := q) hx hy ht
  ⟨mr_mono (fun _ h ↦ h.le) hu, mr_mono (fun _ h ↦ h.le) hl⟩

/-- Function-parameterized dot-product concentration (`paper_appendix.tex:583-591`). -/
theorem prop_func_concentration {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {f : ℝ → ℝ} (hf : ∀ r ∈ Icc (-1 : ℝ) 1, 0 ≤ f r)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let ρ := cosineSimilarity x y
    let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
    (jlGaussianMatrixMeasure q n).real {Q | (q : ℝ) * ε * f ρ < Z Q - (q : ℝ) * ρ} ≤
        Real.exp ((-(q : ℝ) * f ρ ^ 2 / (2 * (1 + ρ ^ 2))) *
          (ε ^ 2 - ε ^ 3 * ((1 + ρ) / (1 + ρ ^ 2)) * f ρ)) ∧
      (jlGaussianMatrixMeasure q n).real {Q | Z Q - (q : ℝ) * ρ < -(q : ℝ) * ε * f ρ} ≤
        Real.exp ((-(q : ℝ) * f ρ ^ 2 / (2 * (1 + ρ ^ 2))) *
          (ε ^ 2 - ε ^ 3 * ((1 - ρ) / (1 + ρ ^ 2)) * f ρ)) := by
  intro ρ Z; have hρ := cosineSimilarity_mem_Icc x y; have hfρ := hf ρ hρ
  let t := (q : ℝ) * ε * f ρ
  obtain ⟨hu, hl⟩ := thm_upperLowerEstimates (q := q) hx hy (show 0 ≤ t by positivity)
  have helper {c : ℝ} (hc : 0 ≤ c) : -t ^ 2 / (2 * (q : ℝ) * (1 + ρ ^ 2) + 2 * c * t) ≤
      (-(q : ℝ) * f ρ ^ 2 / (2 * (1 + ρ ^ 2))) * (ε ^ 2 - ε ^ 3 * (c / (1 + ρ ^ 2)) * f ρ) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq; · simp [t]
    exact (div_le_iff₀ (by positivity)).mpr <| sub_nonneg.mp <|
      (by positivity : 0 ≤ (q : ℝ) ^ 2 * ε ^ 4 * f ρ ^ 4 * c ^ 2 / (1 + ρ ^ 2) ^ 2).trans_eq
        (by dsimp [t]; field_simp; ring)
  rw [show -(q : ℝ) * ε * f ρ = -t by dsimp [t]; ring]
  exact ⟨hu.trans (Real.exp_le_exp.mpr (helper (by linarith [hρ.1]))),
    hl.trans (Real.exp_le_exp.mpr (helper (by linarith [hρ.2])))⟩

/-- Chi-squared specialization (`paper_appendix.tex:592-594`). -/
theorem remark_chiSquared_specialization {q n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) : (jlGaussianMatrixMeasure q n).real
        {Q | (q : ℝ) * ε < ‖unnormalizedProjLinearMap Q (unitVec x)‖ ^ 2 - (q : ℝ)} ≤
        Real.exp (-(q : ℝ) * (ε ^ 2 - ε ^ 3) / 4) ∧
      (jlGaussianMatrixMeasure q n).real
        {Q | ‖unnormalizedProjLinearMap Q (unitVec x)‖ ^ 2 - (q : ℝ) < -(q : ℝ) * ε} ≤
        Real.exp (-(q : ℝ) * ε ^ 2 / 4) := by
  obtain ⟨h1, h2⟩ := prop_func_concentration (q := q) hx hx (fun _ _ ↦ zero_le_one) hε
  simp only [cosineSimilarity_self_of_ne_zero hx, real_inner_self_eq_norm_sq, mul_one, one_pow,
    sub_self, zero_div, mul_zero, sub_zero] at h1 h2
  exact ⟨h1.trans_eq (by congr 1; ring), h2.trans_eq (by congr 1; ring)⟩

/-- Weak-inequality `ρ`-free tail bounds (`propo:EstimatesNoRho`). -/
theorem propo_EstimatesNoRho_le {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    let ρ := cosineSimilarity x y
    let Y : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖)
    (jlGaussianMatrixMeasure q n).real {Q | ε ≤ Y Q - ρ} ≤
        Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))) ∧
      (jlGaussianMatrixMeasure q n).real {Q | Y Q - ρ ≤ -ε} ≤
        Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))) := by
  intro ρ Y
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · let _ := isProbabilityMeasure_jlGaussianMatrixMeasure 0 n
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
    exact ⟨measureReal_le_one, measureReal_le_one⟩
  · have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    obtain ⟨hu, hl⟩ := thm_upperLowerEstimates_le (q := q) hx hy (mul_nonneg hqp.le hε)
    have hρm := cosineSimilarity_mem_Icc x y
    have hexp {c : ℝ} (hc : c ≤ 2) (hcnn : 0 ≤ c) : -((q : ℝ) * ε) ^ 2 / (2 * (q : ℝ) *
        (1 + ρ ^ 2) + 2 * c * ((q : ℝ) * ε)) ≤ -(q : ℝ) * ε ^ 2 / (4 * (1 + ε)) := by
      rw [show -((q : ℝ) * ε) ^ 2 / (2 * (q : ℝ) * (1 + ρ ^ 2) + 2 * c * ((q : ℝ) * ε)) =
          -((q : ℝ) * ε ^ 2 / (2 * (1 + ρ ^ 2) + 2 * c * ε)) by field_simp [hqp.ne'], neg_mul,
        neg_div]; exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [abs_le.mp (abs_cosineSimilarity_le_one x y)]))
    have hYZ Q : Y Q - ρ = (⟪unnormalizedProjLinearMap Q (unitVec x),
        unnormalizedProjLinearMap Q (unitVec y)⟫ - (q : ℝ) * ρ) / (q : ℝ) := by
      dsimp [Y]; rw [dotProduct_unit_eq_unnorm hq]; field_simp [hqp.ne']
    exact ⟨mr_mono (fun Q hQ ↦ by linarith [(le_div_iff₀ hqp).mp (hYZ Q ▸ hQ)])
        (hu.trans (Real.exp_le_exp.mpr (hexp (by linarith [hρm.2]) (by linarith [hρm.1])))),
      mr_mono (fun Q hQ ↦ by linarith [(div_le_iff₀ hqp).mp (hYZ Q ▸ hQ)])
        (hl.trans (Real.exp_le_exp.mpr (hexp (by linarith [hρm.1]) (by linarith [hρm.2]))))⟩

/-- Cosine-similarity-free tail bounds (`propo:EstimatesNoRho`, `paper_appendix.tex:607-618`). -/
theorem propo_EstimatesNoRho {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    let ρ := cosineSimilarity x y
    let Y : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖)
    (jlGaussianMatrixMeasure q n).real {Q | ε < Y Q - ρ} ≤
        Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))) ∧
      (jlGaussianMatrixMeasure q n).real {Q | Y Q - ρ < -ε} ≤
        Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))) :=
  let ⟨hu, hl⟩ := propo_EstimatesNoRho_le hx hy hε
  ⟨mr_mono (fun _ h ↦ h.le) hu, mr_mono (fun _ h ↦ h.le) hl⟩

/-- Johnson–Lindenstrauss theorem for normalized dot products (`JLTheoremDotProd`, L599–603). -/
theorem jlTheoremDotProd {k n q : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin n))
    (hp : ∀ i, p i ≠ 0) {ε δ : ℝ} (hε : ε ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1)
    (hq : 4 * ((1 + ε) / ε ^ 2) * Real.log ((k : ℝ) * ((k : ℝ) - 1) / δ) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q n).real {Q | ∀ i j : Fin k, i < j →
      |⟪gaussianProjectionLinearMap Q (p j), gaussianProjectionLinearMap Q (p i)⟫ /
        (‖p j‖ * ‖p i‖) - ⟪p j, p i⟫ / (‖p j‖ * ‖p i‖)| < ε} := by
  let Y (ij : Fin k × Fin k) (Q : Fin q → Fin n → ℝ) : ℝ := ⟪gaussianProjectionLinearMap Q
    (p ij.2), gaussianProjectionLinearMap Q (p ij.1)⟫ / (‖p ij.2‖ * ‖p ij.1‖)
  by_cases hk : k ≤ 1
  · rw [show {Q : Fin q → Fin n → ℝ | ∀ i j : Fin k, i < j → |Y (i, j) Q - ⟪p j, p i⟫ /
        (‖p j‖ * ‖p i‖)| < ε} = univ from Set.eq_univ_of_forall fun _ _ _ _ ↦ by omega]
    simp [Measure.real]; linarith [hδ.1]
  · let pairs := Finset.univ.filter fun ij : Fin k × Fin k ↦ ij.1 < ij.2
    let B (ij : Fin k × Fin k) := {Q | ε ≤ |Y ij Q - cosineSimilarity (p ij.2) (p ij.1)|}
    let bad : Set (Fin q → Fin n → ℝ) := ⋃ ij ∈ pairs, B ij
    have hbm : MeasurableSet bad := Finset.measurableSet_biUnion pairs fun ij _ ↦ (continuous_abs
      |>.measurable.comp (((meas_gauss_inner q n (p ij.2) (p ij.1)).div_const _).sub_const _))
      measurableSet_Ici
    have hcomp : badᶜ = {Q | ∀ i j : Fin k, i < j → |Y (i, j) Q - ⟪p j, p i⟫ /
        (‖p j‖ * ‖p i‖)| < ε} := by ext; simp [bad, B, pairs, cosineSimilarity_def]
    let C := Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))); let D := (k : ℝ) * ((k : ℝ) - 1)
    have hpl ij : (jlGaussianMatrixMeasure q n).real (B ij) ≤ 2 * C := by
      obtain ⟨hu, hl⟩ := propo_EstimatesNoRho_le (hp ij.2) (hp ij.1) hε.1.le
      exact mr_mono (fun _ (hQ : ε ≤ |Y ij _ - cosineSimilarity (p ij.2) (p ij.1)|) ↦
        (le_abs.mp hQ).elim Or.inl fun h ↦ Or.inr (le_neg_of_le_neg h))
        (Set.ofPred_or ▸ (measureReal_union_le _ _).trans (by linarith))
    have hcard : 2 * pairs.card ≤ k * (k - 1) := by
      have hu := Finset.card_le_card (Finset.union_subset (fun _ h ↦ by simpa using
        (Finset.mem_filter.mp h).2.ne) (Finset.image_subset_iff.mpr fun _ h ↦ by simpa using
        (Finset.mem_filter.mp h).2.ne') : pairs ∪ pairs.image Prod.swap ⊆ Finset.univ.offDiag)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ ha hb ↦ by
          obtain ⟨_, hcd, rfl⟩ := Finset.mem_image.mp hb
          exact lt_asymm (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hcd).2),
        Finset.card_image_of_injective _ Prod.swap_injective, Finset.offDiag_card,
        Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one] at hu; omega
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have hkk_pos : 0 < D := by dsimp [D]; nlinarith
    have hexp_le : C ≤ δ / D := by
      dsimp [C, D]; rw [← Real.exp_log (div_pos hδ.1 hkk_pos), Real.exp_le_exp, neg_mul, neg_div,
        neg_le, ← Real.log_inv, inv_div]
      refine ((le_div_iff₀' (by have := hε.1; positivity : 0 < 4 * ((1 + ε) / ε ^ 2))).mpr
        hq).trans_eq ?_; field_simp [hε.1.ne', (by linarith [hε.1] : 0 < 1 + ε).ne']
    have hbad : (jlGaussianMatrixMeasure q n).real bad ≤ δ :=
      ((measureReal_biUnion_finset_le pairs B).trans (Finset.sum_le_sum fun ij _ ↦ hpl ij)).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
            have hc := Nat.cast_le (α := ℝ).mpr (mul_comm 2 pairs.card ▸ hcard)
            push_cast [show 1 ≤ k by omega] at hc
            exact (mul_le_mul hc hexp_le (by dsimp [C]; positivity) hkk_pos.le).trans_eq
              (mul_div_cancel₀ δ hkk_pos.ne'))
    rw [← hcomp, measureReal_compl hbm, Measure.real, measure_univ, ENNReal.toReal_one]; linarith

/-- Summary Proposition `propo:dotProduct` part (b) (`paper_appendix.tex:46-48`). -/
theorem propo_dotProduct_jl {k n q : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin n))
    (hp : ∀ i, p i ≠ 0) {ε δ : ℝ} (hε : ε ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1)
    (hq : 4 * ((1 + ε) / ε ^ 2) * Real.log ((k : ℝ) * ((k : ℝ) - 1) / δ) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q n).real {Q | ∀ i j : Fin k, i < j →
      |⟪gaussianProjectionLinearMap Q (p j), gaussianProjectionLinearMap Q (p i)⟫ -
        ⟪p j, p i⟫| < ε * ‖p j‖ * ‖p i‖} := by
  convert jlTheoremDotProd p hp hε hδ hq using 2; ext; simp only [Set.mem_ofPred_eq]
  refine forall₃_congr fun i j _ ↦ ?_
  have hn : 0 < ‖p j‖ * ‖p i‖ := mul_pos (norm_pos_iff.mpr (hp j)) (norm_pos_iff.mpr (hp i))
  rw [← sub_div, abs_div, abs_of_pos hn, div_lt_iff₀ hn, mul_assoc]

/-- Comparison with Kabán's dot-product tail bound (`paper_appendix.tex:652-659`). -/
theorem kaban_dotProduct_bound {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    let ρ := cosineSimilarity x y
    let Y : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖)
    (jlGaussianMatrixMeasure q n).real {Q | ε < Y Q - ρ} ≤ Real.exp (-(q : ℝ) * ε ^ 2 / 8) ∧
      (jlGaussianMatrixMeasure q n).real {Q | Y Q - ρ < -ε} ≤
        Real.exp (-(q : ℝ) * ε ^ 2 / 8) :=
  let ⟨hu, hl⟩ := propo_EstimatesNoRho hx hy hε.1.le
  have hc := exp_neg_div_add_le_exp_neg_div_eight (q := (q : ℝ)) hε (Nat.cast_nonneg q)
  ⟨hu.trans hc, hl.trans hc⟩

/-- Comparison with Kang (2021) / Achlioptas (2003) two-sided bound
(`paper_appendix.tex:662-668`). -/
theorem kang_dotProduct_bound {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    let ρ := cosineSimilarity x y
    let Y : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖)
    1 - 4 * Real.exp (-(q : ℝ) * (ε ^ 2 - ε ^ 3) / 4) ≤
        1 - 2 * Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))) ∧
      1 - 2 * Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))) ≤
        (jlGaussianMatrixMeasure q n).real {Q | |Y Q - ρ| ≤ ε} := by
  intro ρ Y; refine ⟨one_sub_four_exp_le_one_sub_two_exp hε (Nat.cast_nonneg q), ?_⟩
  obtain ⟨hu, hl⟩ := propo_EstimatesNoRho hx hy hε.1.le
  have hb : (jlGaussianMatrixMeasure q n).real {Q | ε < |Y Q - ρ|} ≤
      2 * Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))) := mr_mono (fun _ (hQ : ε < |Y _ - ρ|) ↦
      (lt_abs.mp hQ).elim Or.inl fun h ↦ Or.inr (lt_neg_of_lt_neg h))
    (Set.ofPred_or ▸ (measureReal_union_le _ _).trans (by linarith))
  have hm : MeasurableSet {Q : Fin q → Fin n → ℝ | ε < |Y Q - ρ|} := (continuous_abs.measurable
    |>.comp (((meas_gauss_inner q n x y).div_const _).sub_const _)) measurableSet_Ioi
  rw [← show {Q : Fin q → Fin n → ℝ | ε < |Y Q - ρ|}ᶜ = {Q | |Y Q - ρ| ≤ ε} from by
      ext; simp [not_lt], measureReal_compl hm, Measure.real, measure_univ, ENNReal.toReal_one]
  linarith
end ConcentrationAndJL

end Papers.arxiv_2404_10148
