module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edwin Fong, Andrew Yiu, "Asymptotics for
   parametric martingale posteriors", arXiv:2410.17692, https://arxiv.org/abs/2410.17692, DOI:
   https://doi.org/10.1093/biomet/asag007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17692.MultivariateBvMMain
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Fixed-Design Regression Extension (`Section 5.2`, `Appendix G`, `Theorem 6`)

This module formalizes the fixed-design regression extension from Section 5.2 and Appendix G of
Edwin Fong and Andrew Yiu, *"Asymptotics for parametric martingale posteriors"*
(`arXiv:2410.17692`):

* **Empirical Covariate Distribution (`empCovariateMeasure`)**: `p_n^x = n⁻¹ ∑_{i=1}^n δ_{X_i}`
  and reduction of a fixed-design regression family `RegressionParametricModel` at sample size `n`
  to a joint `MultivariateParametricModel` on `𝒴 × ℝ^q` (`toMultivariateModel`).
* **Corollary G.1 (`corr_Z4_reg`, `\ref{corr:Z4_reg}`)**: uniform fourth-moment polynomial bound
  `E_{θ, X ~ p_n^x}[‖Z(θ, Y; X)‖^4] ≤ B + C ‖θ‖^4` implies uniform integrability of the
  Cramér–Wold squared natural gradients (`SatisfiesUIReg`, `\ref{as:UI_reg}`).
* **Theorem G.1 (`th_pred_CLT_reg`, `\ref{th:pred_CLT_reg}`)**: predictive CLT for fixed-design
  regression with `\widehat{Σ}_N = r_N^2 \widehat{ℐ}_n(θ_N)⁻¹` (`\ref{eq:pred_as_cov_reg}`).
* **Proposition G.1 (`prop_Z4_reg`, `\ref{prop:Z4_reg}`)**: uniform fourth-moment boundedness and
  uniform integrability across `(n ≥ m, i ≥ 1)` for a convergent initial sequence `θ_n → θ^*`.
* **Theorem 6 (`th_bvm_reg`, `th_bvm_as_reg`, `\ref{th:bvm_as_reg}`)**: almost-sure regression
  Bernstein–von Mises theorem `r_n⁻¹ (θ_{n, ∞} - θ_n) → N_p(0, ℐ(θ^*)⁻¹)` under Assumptions G.3
  (`\ref{app:as:bvm_reg}`) and G.4 (`\ref{app:as:bvm_reg2}`).
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17692

/-! ### 1. Empirical Covariate Measure & Joint Regression Model (`Appendix G.1`) -/

section RegressionModel

/-- Empirical covariate probability distribution `p_n^x = n⁻¹ ∑_{i=1}^n δ_{X_i}` (`Appendix G.1`,
eq. 1641). -/
noncomputable def empCovariateMeasure {q : ℕ} (X_seq : ℕ → EuclideanSpace ℝ (Fin q))
    (n : ℕ) : Measure (EuclideanSpace ℝ (Fin q)) :=
  ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, Measure.dirac (X_seq i)

lemma isProbabilityMeasure_empCovariateMeasure {q : ℕ}
    (X_seq : ℕ → EuclideanSpace ℝ (Fin q)) {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (empCovariateMeasure X_seq n) := by
  refine ⟨?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum_univ (s : Finset ℕ) : (∑ i ∈ s, Measure.dirac (X_seq i)) Set.univ = s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, ih, add_comm]
  simp only [empCovariateMeasure, smul_apply, hsum_univ, Finset.card_range, smul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
    inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one]

lemma integral_empCovariateMeasure {q : ℕ} (X_seq : ℕ → EuclideanSpace ℝ (Fin q)) (n : ℕ)
    (f : EuclideanSpace ℝ (Fin q) → ℝ) :
    ∫ x, f x ∂(empCovariateMeasure X_seq n) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X_seq i) := by
  have hint : ∀ i ∈ Finset.range n, Integrable f (Measure.dirac (X_seq i)) :=
    fun i _ ↦ integrable_dirac (by simp)
  simp only [empCovariateMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)), smul_eq_mul]
  rw [integral_finsetSum_measure hint, Finset.sum_congr rfl fun i _ ↦ integral_dirac f (X_seq i)]

/-- Joint empirical-covariate / conditional-observation measure
`n⁻¹ ∑_{i=1}^n μ.map (y ↦ (y, X_i))` on `𝒴 × ℝ^q`. -/
noncomputable def regJointMeasure {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ) :
    Measure (𝒴 × EuclideanSpace ℝ (Fin q)) :=
  ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, M.μ.map (fun y ↦ (y, M.X_seq i))

lemma regJointMeasure_def {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ) :
    regJointMeasure M n =
      ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, M.μ.map (fun y ↦ (y, M.X_seq i)) := rfl

private lemma integrable_regJointMeasure {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ)
    {f : 𝒴 × EuclideanSpace ℝ (Fin q) → ℝ} (hf : Measurable f)
    (hint : ∀ i ∈ Finset.range n, Integrable (fun y ↦ f (y, M.X_seq i)) M.μ) :
    Integrable f (regJointMeasure M n) := by
  refine (integrable_finsetSum_measure.mpr fun i hi ↦ ?_).smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_id.prodMk measurable_const).aemeasurable).mpr (hint i hi)

private lemma integrable_of_regJointMeasure {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) {n : ℕ} (hn : 1 ≤ n)
    {f : 𝒴 × EuclideanSpace ℝ (Fin q) → ℝ} (hf : Measurable f)
    (hint : Integrable f (regJointMeasure M n)) :
    ∀ i ∈ Finset.range n, Integrable (fun y ↦ f (y, M.X_seq i)) M.μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hne : ENNReal.ofReal ((n : ℝ)⁻¹) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr (inv_pos.mpr hn_pos)]
  have hsum : Integrable f (∑ i ∈ Finset.range n, M.μ.map (fun y ↦ (y, M.X_seq i))) :=
    (integrable_smul_measure hne ENNReal.ofReal_ne_top).mp hint
  intro i hi
  have hmap := integrable_finsetSum_measure.mp hsum i hi
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_id.prodMk measurable_const).aemeasurable).mp hmap

private lemma integral_regJointMeasure {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ)
    {f : 𝒴 × EuclideanSpace ℝ (Fin q) → ℝ} (hf : Measurable f)
    (hint : ∀ i ∈ Finset.range n, Integrable (fun y ↦ f (y, M.X_seq i)) M.μ) :
    ∫ yx, f yx ∂(regJointMeasure M n) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ y, f (y, M.X_seq i) ∂M.μ := by
  have hint_map : ∀ i ∈ Finset.range n, Integrable f (M.μ.map (fun y ↦ (y, M.X_seq i))) :=
    fun i hi ↦ (integrable_map_measure hf.aestronglyMeasurable
      (measurable_id.prodMk measurable_const).aemeasurable).mpr (hint i hi)
  simp only [regJointMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)), smul_eq_mul]
  rw [integral_finsetSum_measure hint_map]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact integral_map (measurable_id.prodMk measurable_const).aemeasurable hf.aestronglyMeasurable

private lemma measurable_finset_ite_prod {𝒴 α β : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [Zero β]
    (S : Finset α) [DecidableEq α] (g : α → 𝒴 → β) (hg : ∀ x, Measurable (g x)) :
    Measurable (fun yx : 𝒴 × α ↦ if yx.2 ∈ S then g yx.2 yx.1 else 0) := by
  induction S using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s _ ih =>
      have heq : (fun yx : 𝒴 × α ↦ if yx.2 ∈ insert a s then g yx.2 yx.1 else 0) =
          fun yx : 𝒴 × α ↦
            if yx.2 = a then g a yx.1 else (if yx.2 ∈ s then g yx.2 yx.1 else 0) := by
        ext ⟨y, x⟩
        simp only [Finset.mem_insert]
        split_ifs with h1 h2 <;> simp_all
      rw [heq]
      exact Measurable.ite ((measurableSet_singleton a).preimage measurable_snd)
        ((hg a).comp measurable_fst) ih

/-- Fixed-design regression natural gradient
`Z_n(θ, y; x) = \widehat{ℐ}_n(θ)⁻¹ s(θ, y; x)` (`\ref{eq:sgd_reg}`). -/
noncomputable def RegressionParametricModel.naturalGrad {p q : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] (M : RegressionParametricModel p q 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) (y : 𝒴) (x : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin p) :=
  Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹ (M.score θ x y)

lemma RegressionParametricModel.naturalGrad_def {p q : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] (M : RegressionParametricModel p q 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) (y : 𝒴) (x : EuclideanSpace ℝ (Fin q)) :
    M.naturalGrad n θ y x = Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹ (M.score θ x y) := rfl

/-- Embedding a fixed-design regression family at sample size `n ≥ 1` into a joint
`MultivariateParametricModel` on `𝒴 × ℝ^q`. -/
noncomputable def RegressionParametricModel.toMultivariateModel {p q : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] (M : RegressionParametricModel p q 𝒴) (n : ℕ) (hn : 1 ≤ n) :
    MultivariateParametricModel p (𝒴 × EuclideanSpace ℝ (Fin q)) where
  Θ := M.Θ
  μ := regJointMeasure M n
  density := fun θ yx ↦ by
    classical
    exact if yx.2 ∈ (Finset.range n).image M.X_seq then M.density θ yx.2 yx.1 else 0
  score := fun θ yx ↦ by
    classical
    exact if yx.2 ∈ (Finset.range n).image M.X_seq then M.score θ yx.2 yx.1 else 0
  fisherInfo := M.estFisherInfo n
  measurable_density := fun θ ↦ by
    classical
    exact measurable_finset_ite_prod ((Finset.range n).image M.X_seq)
      (M.density θ) (M.measurable_density θ)
  measurable_score := fun θ ↦ by
    classical
    exact measurable_finset_ite_prod ((Finset.range n).image M.X_seq)
      (M.score θ) (M.measurable_score θ)
  density_nonneg := fun θ hθ ⟨y, x⟩ ↦ by
    classical
    dsimp only; split_ifs
    · exact M.density_nonneg θ hθ x y
    · exact le_rfl
  integral_density_eq_one := fun θ hθ ↦ by
    classical
    have hd_meas : Measurable (fun yx : 𝒴 × EuclideanSpace ℝ (Fin q) ↦
        if yx.2 ∈ (Finset.range n).image M.X_seq then M.density θ yx.2 yx.1 else 0) :=
      measurable_finset_ite_prod _ (M.density θ) (M.measurable_density θ)
    have hd_int : ∀ i ∈ Finset.range n,
        Integrable (fun y ↦ if M.X_seq i ∈ (Finset.range n).image M.X_seq then
          M.density θ (M.X_seq i) y else 0) M.μ := by
      intro i hi
      have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
      simp only [hmem, ↓reduceIte]
      by_contra hnot
      have h0 : ∫ y, M.density θ (M.X_seq i) y ∂M.μ = 0 := integral_undef hnot
      linarith [M.integral_density_eq_one θ hθ (M.X_seq i)]
    rw [integral_regJointMeasure M n hd_meas hd_int]
    have hsum : ∑ i ∈ Finset.range n,
        ∫ y, (if M.X_seq i ∈ (Finset.range n).image M.X_seq then
          M.density θ (M.X_seq i) y else 0) ∂M.μ = (n : ℝ) := by
      have hterm : ∀ i ∈ Finset.range n,
          ∫ y, (if M.X_seq i ∈ (Finset.range n).image M.X_seq then
            M.density θ (M.X_seq i) y else 0) ∂M.μ = 1 := by
        intro i hi
        have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
        simp only [hmem, ↓reduceIte]
        exact M.integral_density_eq_one θ hθ (M.X_seq i)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact inv_mul_cancel₀ hn0

lemma RegressionParametricModel.toMultivariateModel_def {p q : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] (M : RegressionParametricModel p q 𝒴) (n : ℕ) (hn : 1 ≤ n) :
    (M.toMultivariateModel n hn).Θ = M.Θ ∧
    (M.toMultivariateModel n hn).μ = regJointMeasure M n ∧
    (M.toMultivariateModel n hn).fisherInfo = M.estFisherInfo n := ⟨rfl, rfl, rfl⟩

lemma toMultivariateModel_density_of_mem {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ) (hn : 1 ≤ n)
    (θ : EuclideanSpace ℝ (Fin p)) (y : 𝒴) {x : EuclideanSpace ℝ (Fin q)}
    (hx : x ∈ (Finset.range n).image M.X_seq) :
    (M.toMultivariateModel n hn).density θ (y, x) = M.density θ x y := by
  dsimp only [RegressionParametricModel.toMultivariateModel]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot

lemma toMultivariateModel_score_of_mem {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ) (hn : 1 ≤ n)
    (θ : EuclideanSpace ℝ (Fin p)) (y : 𝒴) {x : EuclideanSpace ℝ (Fin q)}
    (hx : x ∈ (Finset.range n).image M.X_seq) :
    (M.toMultivariateModel n hn).score θ (y, x) = M.score θ x y := by
  dsimp only [RegressionParametricModel.toMultivariateModel]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot

lemma toMultivariateModel_naturalGrad_of_mem {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ) (hn : 1 ≤ n)
    (θ : EuclideanSpace ℝ (Fin p)) (y : 𝒴) {x : EuclideanSpace ℝ (Fin q)}
    (hx : x ∈ (Finset.range n).image M.X_seq) :
    (M.toMultivariateModel n hn).naturalGrad θ (y, x) = M.naturalGrad n θ y x := by
  change Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹
      ((M.toMultivariateModel n hn).score θ (y, x)) =
    Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹ (M.score θ x y)
  rw [toMultivariateModel_score_of_mem M n hn θ y hx]

lemma SatisfiesExistenceReg.toMultivariate {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {n : ℕ} (hn : 1 ≤ n)
    (hEx : SatisfiesExistenceReg M n) :
    SatisfiesExistenceMv (M.toMultivariateModel n hn) where
  integrable_score := fun θ hθ j ↦ by
    refine integrable_regJointMeasure M n ?_ fun i hi ↦ ?_
    · exact ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp
        ((M.toMultivariateModel n hn).measurable_score θ))).mul
        ((M.toMultivariateModel n hn).measurable_density θ)
    · have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
      simpa only [toMultivariateModel_score_of_mem M n hn θ _ hmem,
        toMultivariateModel_density_of_mem M n hn θ _ hmem] using
        hEx.integrable_score θ hθ (M.X_seq i) j
  integral_score_eq_zero := fun θ hθ j ↦ by
    have hmeas : Measurable (fun yx : 𝒴 × EuclideanSpace ℝ (Fin q) ↦
        (M.toMultivariateModel n hn).score θ yx j * (M.toMultivariateModel n hn).density θ yx) :=
      ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp
        ((M.toMultivariateModel n hn).measurable_score θ))).mul
        ((M.toMultivariateModel n hn).measurable_density θ)
    change ∫ yx, (M.toMultivariateModel n hn).score θ yx j *
      (M.toMultivariateModel n hn).density θ yx ∂(regJointMeasure M n) = 0
    rw [integral_regJointMeasure M n hmeas fun i hi ↦ by
      have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
      simpa only [toMultivariateModel_score_of_mem M n hn θ _ hmem,
        toMultivariateModel_density_of_mem M n hn θ _ hmem] using
        hEx.integrable_score θ hθ (M.X_seq i) j]
    have hsum : ∑ i ∈ Finset.range n,
        ∫ y, (M.toMultivariateModel n hn).score θ (y, M.X_seq i) j *
          (M.toMultivariateModel n hn).density θ (y, M.X_seq i) ∂M.μ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
      simpa only [toMultivariateModel_score_of_mem M n hn θ _ hmem,
        toMultivariateModel_density_of_mem M n hn θ _ hmem] using
        hEx.integral_score_eq_zero θ hθ (M.X_seq i) j
    rw [hsum, mul_zero]
  integrable_score_outer := fun θ hθ j k ↦ by
    refine integrable_regJointMeasure M n ?_ fun i hi ↦ ?_
    · exact (((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp
        ((M.toMultivariateModel n hn).measurable_score θ))).mul
        ((measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp
          ((M.toMultivariateModel n hn).measurable_score θ)))).mul
        ((M.toMultivariateModel n hn).measurable_density θ)
    · have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
      simpa only [toMultivariateModel_score_of_mem M n hn θ _ hmem,
        toMultivariateModel_density_of_mem M n hn θ _ hmem] using
        hEx.integrable_score_outer θ hθ (M.X_seq i) j k
  fisherInfo_eq := fun θ hθ j k ↦ by
    have hmeas : Measurable (fun yx : 𝒴 × EuclideanSpace ℝ (Fin q) ↦
        (M.toMultivariateModel n hn).score θ yx j * (M.toMultivariateModel n hn).score θ yx k *
          (M.toMultivariateModel n hn).density θ yx) :=
      (((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp
        ((M.toMultivariateModel n hn).measurable_score θ))).mul
        ((measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp
          ((M.toMultivariateModel n hn).measurable_score θ)))).mul
        ((M.toMultivariateModel n hn).measurable_density θ)
    change M.estFisherInfo n θ j k = ∫ yx,
      (M.toMultivariateModel n hn).score θ yx j * (M.toMultivariateModel n hn).score θ yx k *
        (M.toMultivariateModel n hn).density θ yx ∂(regJointMeasure M n)
    rw [integral_regJointMeasure M n hmeas fun i hi ↦ by
      have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
      simpa only [toMultivariateModel_score_of_mem M n hn θ _ hmem,
        toMultivariateModel_density_of_mem M n hn θ _ hmem] using
        hEx.integrable_score_outer θ hθ (M.X_seq i) j k]
    simp only [RegressionParametricModel.estFisherInfo_def, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
    simp only [toMultivariateModel_score_of_mem M n hn θ _ hmem,
      toMultivariateModel_density_of_mem M n hn θ _ hmem]
    exact hEx.fisherInfoAt_eq θ hθ (M.X_seq i) j k
  continuousAt_fisherInfo := hEx.continuousAt_estFisherInfo
  fisherInfo_posDef := hEx.estFisherInfo_posDef

end RegressionModel

/-! ### 2. Regression Predictive Resampling, Corollary G.1 & Theorem G.1 -/

section RegressionPredictiveCLT

/-- Fixed-design regression predictive resampling stochastic process (`\ref{eq:sgd_reg}`) with
sample size `n ≥ 1`, starting index `N₀`, and i.i.d. resampled covariates `X_N ~ p_n^x` and
observations `Y_N | X_N ~ p_{θ_{N-1}}(· | X_N)` for `N > N₀`. -/
structure RegressionResamplingProcess {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) {Ω : Type*} [MeasurableSpace Ω] where
  /-- Predictive resampling probability measure `P`. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Filtration `ℱ_N = σ((Y_{N₀+1}, X_{N₀+1}), ..., (Y_N, X_N))`. -/
  ℱ : Filtration ℕ ‹MeasurableSpace Ω›
  /-- Fixed design sample size `n ≥ 1`. -/
  n : ℕ
  /-- Positivity `1 ≤ n`. -/
  hn_pos : 1 ≤ n
  /-- Initial resampling index `N₀`. -/
  N₀ : ℕ
  /-- Initial parameter estimate `θ_{N₀} ∈ Θ`. -/
  θ_init : EuclideanSpace ℝ (Fin p)
  /-- Membership `θ_init ∈ Θ`. -/
  θ_init_mem : θ_init ∈ M.Θ
  /-- Learning-rate sequence `α_N`. -/
  α : ℕ → ℝ
  /-- Robbins–Monro condition `\ref{eq:alpha}`. -/
  robbinsMonro : RobbinsMonroSteps α N₀
  /-- Resampled covariate sequence `X_N`. -/
  X : ℕ → Ω → EuclideanSpace ℝ (Fin q)
  /-- Imputed response sequence `Y_N`. -/
  Y : ℕ → Ω → 𝒴
  /-- Parameter trajectory `θ_N`. -/
  θ : ℕ → Ω → EuclideanSpace ℝ (Fin p)
  /-- Adaptedness of `X_N` to `ℱ_N`. -/
  stronglyMeasurable_X : ∀ N, Measurable[ℱ N] (X N)
  /-- Adaptedness of `Y_N` to `ℱ_N`. -/
  stronglyMeasurable_Y : ∀ N, Measurable[ℱ N] (Y N)
  /-- Adaptedness of `θ_N` to `ℱ_N`. -/
  stronglyMeasurable_θ : ∀ N, StronglyMeasurable[ℱ N] (θ N)
  /-- Parameter trajectory stays in `Θ`. -/
  θ_mem : ∀ N ω, θ N ω ∈ M.Θ
  /-- Initial condition `θ_k = θ_{N₀}` for `k ≤ N₀`. -/
  θ_eq_init : ∀ k ≤ N₀, ∀ ω, θ k ω = θ_init
  /-- Recursive natural-gradient update `θ_N = θ_{N-1} + α_N Z_N` for `N > N₀`
  (`\ref{eq:sgd_reg}`). -/
  update_eq : ∀ N > N₀, ∀ ω,
    θ N ω = θ (N - 1) ω + α N • M.naturalGrad n (θ (N - 1) ω) (Y N ω) (X N ω)
  /-- Joint measurability of `(θ, y) ↦ s(θ, x, y)` for each `x`. -/
  measurable_score_uncurry : ∀ x, Measurable (Function.uncurry (fun θ y ↦ M.score θ x y))
  /-- Measurability of `θ ↦ \widehat{ℐ}_n(θ)`. -/
  measurable_estFisherInfo : Measurable (M.estFisherInfo n)
  /-- Two-stage predictive resampling law `X_{N+1} ~ p_n^x`, `Y_{N+1} | X_{N+1} ~ p_{θ_N}` for
  `N ≥ N₀` (`\ref{sec:app_reg}`). -/
  condExp_predictive : ∀ N ≥ N₀,
    ∀ g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → 𝒴 → ℝ,
      (∀ x, Measurable (Function.uncurry (fun θ y ↦ g θ x y))) →
      (∀ θ ∈ M.Θ, ∀ i ∈ Finset.range n,
        Integrable (fun y ↦ g θ (M.X_seq i) y * M.density θ (M.X_seq i) y) M.μ) →
      Integrable (fun ω ↦ g (θ N ω) (X (N + 1) ω) (Y (N + 1) ω)) P ∧
        P[fun ω ↦ g (θ N ω) (X (N + 1) ω) (Y (N + 1) ω) | ℱ N] =ᵐ[P]
          fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            ∫ y, g (θ N ω) (M.X_seq i) y * M.density (θ N ω) (M.X_seq i) y ∂M.μ
  /-- Resampled covariates lie in `{X_0, ..., X_{n-1}}` for `N > N₀`. -/
  X_mem_support : ∀ N > N₀, ∀ ω, X N ω ∈ (Finset.range n).image M.X_seq

attribute [instance] RegressionResamplingProcess.isProbabilityMeasure

/-- Regression natural gradient sequence `Z_N = \widehat{ℐ}_n(θ_{N-1})⁻¹ s(θ_{N-1}, Y_N; X_N)`. -/
noncomputable def RegressionResamplingProcess.naturalGradSeq {p q : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : RegressionParametricModel p q 𝒴}
    (proc : RegressionResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  M.naturalGrad proc.n (proc.θ (N - 1) ω) (proc.Y N ω) (proc.X N ω)

lemma RegressionResamplingProcess.naturalGradSeq_def {p q : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : RegressionParametricModel p q 𝒴}
    (proc : RegressionResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    proc.naturalGradSeq N ω =
      M.naturalGrad proc.n (proc.θ (N - 1) ω) (proc.Y N ω) (proc.X N ω) := rfl

/-- **Assumption G.2 (`\ref{as:UI_reg}`)**: for every `t ∈ ℝ^p`, `(⟨t, Z_N⟩^2)_{N > N₀}` is
uniformly integrable under fixed-design regression predictive resampling. -/
def SatisfiesUIReg {p q : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : RegressionParametricModel p q 𝒴}
    (proc : RegressionResamplingProcess M (Ω := Ω)) : Prop :=
  ∀ t : EuclideanSpace ℝ (Fin p),
    IsUnifIntegrable (fun k : ℕ ↦ fun ω ↦ ⟪t, proc.naturalGradSeq (proc.N₀ + 1 + k) ω⟫ ^ 2)
      (fun _ ↦ proc.P)

/-- Fourth-moment norm growth condition of **Corollary G.1 (`\ref{corr:Z4_reg}`)**:
`E_{θ, X ~ p_n^x}[‖Z(θ, Y; X)‖^4] ≤ B + C ‖θ‖^4`. -/
def SatisfiesFourthMomentPolyBoundReg {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ) : Prop :=
  ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ θ ∈ M.Θ,
      (∀ i ∈ Finset.range n,
        Integrable (fun y ↦ ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y)
          M.μ) ∧
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∫ y, ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y ∂M.μ ≤
          B + C * ‖θ‖ ^ 4

/-- Asymptotic regression predictive covariance matrix
`\widehat{Σ}_N = r_N^2 \widehat{ℐ}_n(θ_N)⁻¹` (`\ref{eq:pred_as_cov_reg}`). -/
noncomputable def approxPredCovReg {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ) (α : ℕ → ℝ)
    (θ_N : EuclideanSpace ℝ (Fin p)) (N : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  tailStepSqSum α N • (M.estFisherInfo n θ_N)⁻¹

/-- View a `RegressionResamplingProcess` as a `MultivariateResamplingProcess` on
`M.toMultivariateModel proc.n proc.hn_pos` with joint observations `YX_N = (Y_N, X_N)`. -/
noncomputable def RegressionResamplingProcess.toMultivariateProcess {p q : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : RegressionParametricModel p q 𝒴}
    (proc : RegressionResamplingProcess M (Ω := Ω)) :
    MultivariateResamplingProcess (M.toMultivariateModel proc.n proc.hn_pos) (Ω := Ω) where
  P := proc.P
  isProbabilityMeasure := proc.isProbabilityMeasure
  ℱ := proc.ℱ
  n := proc.N₀
  θ_init := proc.θ_init
  θ_init_mem := proc.θ_init_mem
  α := proc.α
  robbinsMonro := proc.robbinsMonro
  Y := fun N ω ↦ (proc.Y N ω, proc.X N ω)
  θ := proc.θ
  stronglyMeasurable_Y := fun N ↦ (proc.stronglyMeasurable_Y N).prodMk (proc.stronglyMeasurable_X N)
  stronglyMeasurable_θ := proc.stronglyMeasurable_θ
  θ_mem := proc.θ_mem
  θ_eq_init := proc.θ_eq_init
  update_eq := fun N hN ω ↦ by
    rw [proc.update_eq N hN ω,
      toMultivariateModel_naturalGrad_of_mem M proc.n proc.hn_pos _ _
        (proc.X_mem_support N hN ω)]
  measurable_score_uncurry := by
    classical
    have heq : Function.uncurry (M.toMultivariateModel proc.n proc.hn_pos).score =
        fun p : EuclideanSpace ℝ (Fin p) × (𝒴 × EuclideanSpace ℝ (Fin q)) ↦
          if p.2.2 ∈ (Finset.range proc.n).image M.X_seq then
            Function.uncurry (fun θ y ↦ M.score θ p.2.2 y) (p.1, p.2.1)
          else 0 := rfl
    rw [heq]
    induction ((Finset.range proc.n).image M.X_seq) using Finset.induction_on with
    | empty => simp [measurable_const]
    | @insert a s _ ih =>
        have hstep : (fun p : EuclideanSpace ℝ (Fin p) × (𝒴 × EuclideanSpace ℝ (Fin q)) ↦
            if p.2.2 ∈ insert a s then
              Function.uncurry (fun θ y ↦ M.score θ p.2.2 y) (p.1, p.2.1)
            else 0) =
            fun p : EuclideanSpace ℝ (Fin p) × (𝒴 × EuclideanSpace ℝ (Fin q)) ↦
              if p.2.2 = a then Function.uncurry (fun θ y ↦ M.score θ a y) (p.1, p.2.1)
              else if p.2.2 ∈ s then Function.uncurry (fun θ y ↦ M.score θ p.2.2 y) (p.1, p.2.1)
              else 0 := by
          ext ⟨θ, y, x⟩
          simp only [Finset.mem_insert]
          split_ifs with h1 h2 <;> simp_all
        rw [hstep]
        exact Measurable.ite
          ((measurableSet_singleton a).preimage (measurable_snd.comp measurable_snd))
          ((proc.measurable_score_uncurry a).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
          ih
  measurable_fisherInfo := proc.measurable_estFisherInfo
  condExp_predictive := fun N hN g hg_meas hg_int ↦ by
    let g_reg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → 𝒴 → ℝ :=
      fun θ x y ↦ g θ (y, x)
    have hg_reg_m : ∀ x, Measurable (Function.uncurry (fun θ y ↦ g_reg θ x y)) := fun x ↦
      hg_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hg_reg_int : ∀ θ ∈ M.Θ, ∀ i ∈ Finset.range proc.n,
        Integrable (fun y ↦ g_reg θ (M.X_seq i) y * M.density θ (M.X_seq i) y) M.μ := by
      intro θ hθ i hi
      have hmem : M.X_seq i ∈ (Finset.range proc.n).image M.X_seq := Finset.mem_image_of_mem _ hi
      have hf_meas : Measurable (fun yx : 𝒴 × EuclideanSpace ℝ (Fin q) ↦
          g θ yx * (M.toMultivariateModel proc.n proc.hn_pos).density θ yx) :=
        (hg_meas.comp (measurable_const.prodMk measurable_id)).mul
          ((M.toMultivariateModel proc.n proc.hn_pos).measurable_density θ)
      have h_i := integrable_of_regJointMeasure M proc.hn_pos hf_meas (hg_int θ hθ) i hi
      simpa only [g_reg, toMultivariateModel_density_of_mem M proc.n proc.hn_pos θ _ hmem] using h_i
    obtain ⟨hint_p, hce_p⟩ := proc.condExp_predictive N hN g_reg hg_reg_m hg_reg_int
    refine ⟨hint_p, ?_⟩
    filter_upwards [hce_p] with ω hω
    rw [hω]
    have hf_meas : Measurable (fun yx : 𝒴 × EuclideanSpace ℝ (Fin q) ↦
        g (proc.θ N ω) yx * (M.toMultivariateModel proc.n proc.hn_pos).density (proc.θ N ω) yx) :=
      (hg_meas.comp (measurable_const.prodMk measurable_id)).mul
        ((M.toMultivariateModel proc.n proc.hn_pos).measurable_density (proc.θ N ω))
    change (proc.n : ℝ)⁻¹ * ∑ i ∈ Finset.range proc.n,
        ∫ y, g_reg (proc.θ N ω) (M.X_seq i) y * M.density (proc.θ N ω) (M.X_seq i) y ∂M.μ =
      ∫ yx, g (proc.θ N ω) yx *
        (M.toMultivariateModel proc.n proc.hn_pos).density (proc.θ N ω) yx
        ∂(regJointMeasure M proc.n)
    rw [integral_regJointMeasure M proc.n hf_meas fun i hi ↦ by
      have hmem : M.X_seq i ∈ (Finset.range proc.n).image M.X_seq := Finset.mem_image_of_mem _ hi
      simpa only [g_reg,
        toMultivariateModel_density_of_mem M proc.n proc.hn_pos (proc.θ N ω) _ hmem]
        using hg_reg_int (proc.θ N ω) (proc.θ_mem N ω) i hi]
    refine congrArg ((proc.n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hmem : M.X_seq i ∈ (Finset.range proc.n).image M.X_seq := Finset.mem_image_of_mem _ hi
    simp only [g_reg, toMultivariateModel_density_of_mem M proc.n proc.hn_pos (proc.θ N ω) _ hmem]

lemma RegressionResamplingProcess.toMultivariateProcess_def {p q : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : RegressionParametricModel p q 𝒴}
    (proc : RegressionResamplingProcess M (Ω := Ω)) :
    proc.toMultivariateProcess.P = proc.P ∧
    proc.toMultivariateProcess.ℱ = proc.ℱ ∧
    proc.toMultivariateProcess.n = proc.N₀ ∧
    proc.toMultivariateProcess.θ_init = proc.θ_init ∧
    proc.toMultivariateProcess.α = proc.α ∧
    proc.toMultivariateProcess.θ = proc.θ ∧
    proc.toMultivariateProcess.Y = (fun N ω ↦ (proc.Y N ω, proc.X N ω)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma fourthMomentReg_toMultivariate_of_BC {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {n : ℕ} (hn : 1 ≤ n) {B C : ℝ}
    (hBC : ∀ θ ∈ M.Θ,
      (∀ i ∈ Finset.range n,
        Integrable (fun y ↦ ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y)
          M.μ) ∧
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∫ y, ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y ∂M.μ ≤
          B + C * ‖θ‖ ^ 4) :
    ∀ θ ∈ (M.toMultivariateModel n hn).Θ,
      Integrable (fun yx ↦ ‖(M.toMultivariateModel n hn).naturalGrad θ yx‖ ^ 4 *
        (M.toMultivariateModel n hn).density θ yx) (M.toMultivariateModel n hn).μ ∧
      ∫ yx, ‖(M.toMultivariateModel n hn).naturalGrad θ yx‖ ^ 4 *
        (M.toMultivariateModel n hn).density θ yx ∂(M.toMultivariateModel n hn).μ ≤
        B + C * ‖θ‖ ^ 4 := by
  intro θ hθ
  have hlin_cont : Continuous (Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹) := by
    have heq : (Matrix.toEuclideanLin (M.estFisherInfo n θ)⁻¹) =
        (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (M.estFisherInfo n θ)⁻¹).toLinearMap :=
      (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _).symm
    rw [heq]
    exact (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (M.estFisherInfo n θ)⁻¹).continuous
  have hmeas : Measurable (fun yx : 𝒴 × EuclideanSpace ℝ (Fin q) ↦
      ‖(M.toMultivariateModel n hn).naturalGrad θ yx‖ ^ 4 *
        (M.toMultivariateModel n hn).density θ yx) :=
    ((continuous_norm.measurable.comp
      (hlin_cont.measurable.comp
        ((M.toMultivariateModel n hn).measurable_score θ))).pow_const 4).mul
      ((M.toMultivariateModel n hn).measurable_density θ)
  have hint_i : ∀ i ∈ Finset.range n,
      Integrable (fun y ↦ ‖(M.toMultivariateModel n hn).naturalGrad θ (y, M.X_seq i)‖ ^ 4 *
        (M.toMultivariateModel n hn).density θ (y, M.X_seq i)) M.μ := by
    intro i hi
    have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
    simpa only [toMultivariateModel_naturalGrad_of_mem M n hn θ _ hmem,
      toMultivariateModel_density_of_mem M n hn θ _ hmem] using (hBC θ hθ).1 i hi
  refine ⟨integrable_regJointMeasure M n hmeas hint_i, ?_⟩
  change ∫ yx, ‖(M.toMultivariateModel n hn).naturalGrad θ yx‖ ^ 4 *
      (M.toMultivariateModel n hn).density θ yx ∂(regJointMeasure M n) ≤ B + C * ‖θ‖ ^ 4
  rw [integral_regJointMeasure M n hmeas hint_i]
  have hsum : ∑ i ∈ Finset.range n,
      ∫ y, ‖(M.toMultivariateModel n hn).naturalGrad θ (y, M.X_seq i)‖ ^ 4 *
        (M.toMultivariateModel n hn).density θ (y, M.X_seq i) ∂M.μ =
      ∑ i ∈ Finset.range n,
        ∫ y, ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y ∂M.μ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmem : M.X_seq i ∈ (Finset.range n).image M.X_seq := Finset.mem_image_of_mem _ hi
    simp only [toMultivariateModel_naturalGrad_of_mem M n hn θ _ hmem,
      toMultivariateModel_density_of_mem M n hn θ _ hmem]
  rw [hsum]
  exact (hBC θ hθ).2

private lemma fourthMomentReg_toMultivariate {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {n : ℕ} (hn : 1 ≤ n)
    (hZ4 : SatisfiesFourthMomentPolyBoundReg M n) :
    SatisfiesFourthMomentPolyBoundMv (M.toMultivariateModel n hn) := by
  obtain ⟨B, C, hB, hC, hBC⟩ := hZ4
  exact ⟨B, C, hB, hC, fourthMomentReg_toMultivariate_of_BC hn hBC⟩

/-- **Corollary G.1 (`\ref{corr:Z4_reg}`)**: if `E_{θ, X ~ p_n^x}[‖Z(θ, Y; X)‖^4] ≤ B + C ‖θ‖^4`,
then `(⟨t, Z_N⟩^2)_{N > N₀}` is uniformly integrable for every `t ∈ ℝ^p` (`SatisfiesUIReg`). -/
theorem corr_Z4_reg {p q : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : RegressionParametricModel p q 𝒴} {proc : RegressionResamplingProcess M (Ω := Ω)}
    (hEx : SatisfiesExistenceReg M proc.n)
    (hZ4 : SatisfiesFourthMomentPolyBoundReg M proc.n) :
    SatisfiesUIReg proc := by
  have hui := prop_Z4_mv_satisfiesUI (hEx.toMultivariate proc.hn_pos)
    (fourthMomentReg_toMultivariate proc.hn_pos hZ4) proc.toMultivariateProcess
  intro t
  refine (hui t).congr_ae fun k ↦ Eventually.of_forall fun ω ↦ ?_
  have hgt : proc.N₀ < proc.N₀ + 1 + k := by omega
  have hmem := proc.X_mem_support (proc.N₀ + 1 + k) hgt ω
  dsimp only
  rw [MultivariateResamplingProcess.naturalGradSeq_def]
  dsimp only [RegressionResamplingProcess.toMultivariateProcess]
  rw [toMultivariateModel_naturalGrad_of_mem M proc.n proc.hn_pos _ _ hmem,
    RegressionResamplingProcess.naturalGradSeq_def]

/-- **Theorem G.1 (`\ref{th:pred_CLT_reg}`, Regression Predictive CLT)**:
under Assumptions G.1 (`\ref{as:existence_reg}`) and G.2 (`\ref{as:UI_reg}`) with step sizes
`α_N = N⁻¹`,
1. `r_N⁻¹ (θ_∞ - θ_N) → N(0, \widehat{ℐ}_n(θ_∞)⁻¹)` `(⨆ m, ℱ m)`-stably, and
2. `\widehat{Σ}_N^{-1/2} (θ_∞ - θ_N) = r_N⁻¹ \widehat{ℐ}_n(θ_N)^{1/2} (θ_∞ - θ_N) → N(0, I_p)`
   `(⨆ m, ℱ m)`-mixing (and in distribution), where `\widehat{Σ}_N = r_N^2 \widehat{ℐ}_n(θ_N)⁻¹`
   (`\ref{eq:pred_as_cov_reg}`). -/
theorem th_pred_CLT_reg {p q : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : RegressionParametricModel p q 𝒴} {proc : RegressionResamplingProcess M (Ω := Ω)}
    (hEx : SatisfiesExistenceReg M proc.n) (hUI : SatisfiesUIReg proc)
    (hα : proc.α = invStep) (hΘ_meas : MeasurableSet M.Θ)
    (hlim_mem : ∀ᵐ ω ∂proc.P, proc.toMultivariateProcess.thetaLimit ω ∈ M.Θ) :
    let invFisherLim : Ω → Matrix (Fin p) (Fin p) ℝ :=
      fun ω ↦ by
        classical
        exact if proc.toMultivariateProcess.thetaLimit ω ∈ M.Θ then
          (M.estFisherInfo proc.n (proc.toMultivariateProcess.thetaLimit ω))⁻¹
        else 1
    TendstoStablyKernel
      (fun k ω ↦ (Real.sqrt (tailInvSqSum (proc.N₀ + k)))⁻¹ •
        (proc.toMultivariateProcess.thetaLimit ω - proc.θ (proc.N₀ + k) ω))
      atTop (fun ω ↦ multivariateGaussian 0 (invFisherLim ω))
      (⨆ m, tailShiftFiltration proc.ℱ proc.N₀ m) (m₀ := ‹MeasurableSpace Ω›) proc.P ∧
    @TendstoMixing ℕ Ω (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p)) _ _
      (fun k ω ↦ (CFC.sqrt (M.estFisherInfo proc.n (proc.θ (proc.N₀ + k) ω))).toEuclideanLin
        ((Real.sqrt (tailInvSqSum (proc.N₀ + k)))⁻¹ •
          (proc.toMultivariateProcess.thetaLimit ω - proc.θ (proc.N₀ + k) ω)))
      atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (⨆ m, tailShiftFiltration proc.ℱ proc.N₀ m) ‹MeasurableSpace Ω› inferInstance proc.P
      (multivariateGaussian 0 1) := by
  have hui_mv : SatisfiesUIMv proc.toMultivariateProcess := by
    intro t
    refine (hUI t).congr_ae fun k ↦ Eventually.of_forall fun ω ↦ ?_
    have hgt : proc.N₀ < proc.N₀ + 1 + k := by omega
    have hmem := proc.X_mem_support (proc.N₀ + 1 + k) hgt ω
    dsimp only
    rw [MultivariateResamplingProcess.naturalGradSeq_def]
    dsimp only [RegressionResamplingProcess.toMultivariateProcess]
    rw [toMultivariateModel_naturalGrad_of_mem M proc.n proc.hn_pos _ _ hmem,
      ← RegressionResamplingProcess.naturalGradSeq_def]
  have hclt := th_pred_CLT_mv (hEx.toMultivariate proc.hn_pos) hui_mv hα hΘ_meas hlim_mem
  exact hclt

end RegressionPredictiveCLT

/-! ### 3. Regression Bernstein–von Mises (`Proposition G.1` & `Theorem 6`) -/

section RegressionBvM

/-- Double-indexed fixed-design regression predictive resampling family (`Appendix G.3`, eq. 1722):
for each sample size `n ≥ m`, a regression predictive resampling process `row n hn` starting at
`θ_{n, 0} = θ_init n` with step sizes `(n + i)⁻¹` (`i ≥ 1`). -/
structure DoubleIndexedRegressionArray {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (m : ℕ) where
  /-- Row-dependent probability spaces `(Ω_n, ℱ_{n, ·}, P_n)`. -/
  Ω : ℕ → Type*
  /-- Measurable space structure on `Ω_n`. -/
  instMeas : ∀ n, MeasurableSpace (Ω n)
  /-- Initial estimator sequence `θ_n ∈ ℝ^p` at sample size `n`. -/
  θ_init : ℕ → EuclideanSpace ℝ (Fin p)
  /-- Regression predictive resampling process at sample size `n ≥ m`. -/
  row : ∀ n, m ≤ n → RegressionResamplingProcess M (Ω := Ω n)
  /-- Row `n` uses sample size `n`. -/
  row_sample_size : ∀ n (hn : m ≤ n), (row n hn).n = n
  /-- Row `n` starts resampling at index `N₀ = 0`. -/
  row_N0_eq_zero : ∀ n (hn : m ≤ n), (row n hn).N₀ = 0
  /-- Row `n` starts at `θ_init n`. -/
  row_init_eq : ∀ n (hn : m ≤ n), (row n hn).θ_init = θ_init n
  /-- Row `n` uses step sizes `(n + i)⁻¹` (`i ≥ 1`). -/
  row_step_eq : ∀ n (hn : m ≤ n) (i : ℕ), (row n hn).α i = ((n + i : ℕ) : ℝ)⁻¹

attribute [instance] DoubleIndexedRegressionArray.instMeas

/-- **Assumption G.3 (`\ref{app:as:bvm_reg}`)**: there exists `m` such that Assumption G.1 holds
for all `n ≥ m`, and `ℐ(θ^*) = lim_{n → ∞} \widehat{ℐ}_n(θ_n)` exists and is positive definite. -/
def SatisfiesBvMReg1 {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (m : ℕ)
    (θ_init : ℕ → EuclideanSpace ℝ (Fin p))
    (fisherInfoLim : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (θ_star : EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ n ≥ m, SatisfiesExistenceReg M n) ∧
  Tendsto (fun n ↦ M.estFisherInfo n (θ_init n)) atTop (𝓝 (fisherInfoLim θ_star)) ∧
  (fisherInfoLim θ_star).PosDef

/-- **Proposition G.1 (`\ref{prop:Z4_reg}`)**: if `E_{θ, X ~ p_n^x}[‖Z_n(θ, Y; X)‖^4] ≤ B + C ‖θ‖^4`
with `B, C` independent of `n ≥ m` and `θ_n → θ^*`, then `sup_{n ≥ m, i ≥ 1} E[‖Z_{n, i}‖^4] < ∞`
and `(⟨t, Z_{n, i}⟩^2)_{n ≥ m, i ≥ 1}` is uniformly integrable for every `t ∈ ℝ^p`. -/
theorem prop_Z4_reg {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    (hEx : ∀ n ≥ m, SatisfiesExistenceReg M n)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : ∀ n ≥ m, ∀ θ ∈ M.Θ,
      (∀ i ∈ Finset.range n,
        Integrable (fun y ↦ ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y)
          M.μ) ∧
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∫ y, ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y ∂M.μ ≤
          B + C * ‖θ‖ ^ 4)
    {θ_star : EuclideanSpace ℝ (Fin p)}
    (arr : DoubleIndexedRegressionArray M m)
    (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    (∃ M₄ : ℝ, 0 ≤ M₄ ∧ ∀ (k i : ℕ),
      let n := k + m
      let hn : m ≤ n := Nat.le_add_left m k
      Integrable (fun ω ↦ ‖(arr.row n hn).naturalGradSeq (i + 1) ω‖ ^ 4) (arr.row n hn).P ∧
      ∫ ω, ‖(arr.row n hn).naturalGradSeq (i + 1) ω‖ ^ 4 ∂(arr.row n hn).P ≤ M₄) ∧
    (∀ t : EuclideanSpace ℝ (Fin p),
      IsUnifIntegrable
        (fun q : ℕ × ℕ ↦ fun ω ↦
          ⟪t, (arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω⟫ ^ 2)
        (fun q ↦ (arr.row (q.1 + m) (Nat.le_add_left m q.1)).P)) := by
  obtain ⟨K_init, hK_init⟩ := (hconv.norm.isBoundedUnder_le)
  rw [Filter.eventually_map] at hK_init
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hK_init
  let R_init : ℝ := max 0 (max K_init
    ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₁)⟩
      fun n ↦ ‖arr.θ_init n‖))
  have hθ_init_bdd (n : ℕ) : ‖arr.θ_init n‖ ≤ R_init := by
    by_cases hn : N₁ ≤ n
    · exact (hN₁ n hn).trans ((le_max_left _ _).trans (le_max_right _ _))
    · push Not at hn
      have hmem : n ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' (fun k ↦ ‖arr.θ_init k‖) hmem).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  let α_sup : ℝ := Real.sqrt (tailInvSqSum 0)
  let S_max : ℝ := tailInvSqSum 0
  let D₃ : ℝ := z4MvBoundD3 C α_sup S_max
  let D₄ : ℝ := z4MvBoundD4 B C α_sup S_max
  let M₄ : ℝ := B + C * (D₃ * R_init ^ 4 + D₄)
  have hrow_bd (k i : ℕ) :
      let n := k + m
      let hn : m ≤ n := Nat.le_add_left m k
      Integrable (fun ω ↦ ‖(arr.row n hn).naturalGradSeq (i + 1) ω‖ ^ 4) (arr.row n hn).P ∧
      ∫ ω, ‖(arr.row n hn).naturalGradSeq (i + 1) ω‖ ^ 4 ∂(arr.row n hn).P ≤ M₄ := by
    intro n hn
    let proc_mv := (arr.row n hn).toMultivariateProcess
    have hBC_mv := fourthMomentReg_toMultivariate_of_BC (arr.row n hn).hn_pos (B := B) (C := C)
      (by rw [arr.row_sample_size n hn]; exact hBC n hn)
    have hα_le (j : ℕ) : proc_mv.α (proc_mv.n + 1 + j) ≤ α_sup := by
      dsimp only [proc_mv, RegressionResamplingProcess.toMultivariateProcess]
      rw [arr.row_N0_eq_zero n hn, arr.row_step_eq n hn]
      have hge : (1 : ℝ) ≤ ((n + (0 + 1 + j) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n + (0 + 1 + j))
      calc (((n + (0 + 1 + j) : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
        _ ≤ α_sup := by
            have h1_le : (1 : ℝ) ≤ tailInvSqSum 0 := by
              have h0 : ((0 + 1 + 0 : ℕ) : ℝ)⁻¹ ^ 2 ≤ tailInvSqSum 0 :=
                (summable_tailInvSqSum 0).le_tsum 0 fun _ _ ↦ sq_nonneg _
              simpa using h0
            simpa [α_sup] using Real.sqrt_le_sqrt h1_le
    have hn_ge : m ≤ (arr.row n hn).n := by rw [arr.row_sample_size n hn]; exact hn
    have hmain := (z4_mv_fourth_moment_bdd_of_step_le
      ((hEx _ hn_ge).toMultivariate (arr.row n hn).hn_pos)
      proc_mv hB hC (Real.sqrt_nonneg _) hBC_mv hα_le).2 i
    have hS_le : tailStepSqSum proc_mv.α proc_mv.n ≤ S_max := by
      rw [tailStepSqSum_def]
      dsimp only [proc_mv, RegressionResamplingProcess.toMultivariateProcess, S_max]
      rw [tailInvSqSum_def, arr.row_N0_eq_zero n hn]
      refine Summable.tsum_le_tsum (fun j ↦ ?_) (by
        have hrm := (arr.row n hn).robbinsMonro.summable_sq
        rwa [arr.row_N0_eq_zero n hn] at hrm) (summable_tailInvSqSum 0)
      rw [arr.row_step_eq n hn]
      have hge : ((0 + 1 + j : ℕ) : ℝ) ≤ ((n + (0 + 1 + j) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 + 1 + j ≤ n + (0 + 1 + j))
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) 2
    have heq_z : proc_mv.naturalGradSeq (proc_mv.n + 1 + i) =
        (arr.row n hn).naturalGradSeq (i + 1) := by
      ext ω
      have hidx : (arr.row n hn).N₀ + 1 + i = i + 1 := by
        rw [arr.row_N0_eq_zero n hn]; omega
      have hgt : (arr.row n hn).N₀ < i + 1 := by rw [arr.row_N0_eq_zero n hn]; omega
      have hmem := (arr.row n hn).X_mem_support (i + 1) hgt ω
      rw [MultivariateResamplingProcess.naturalGradSeq_def,
        RegressionResamplingProcess.naturalGradSeq_def]
      dsimp only [proc_mv, RegressionResamplingProcess.toMultivariateProcess]
      rw [hidx, toMultivariateModel_naturalGrad_of_mem M (arr.row n hn).n (arr.row n hn).hn_pos
        _ _ hmem]
    rw [heq_z] at hmain
    refine ⟨hmain.1, hmain.2.trans ?_⟩
    have hD3_le : z4MvBoundD3 C α_sup (tailStepSqSum proc_mv.α proc_mv.n) ≤ D₃ :=
      z4MvBoundD3_mono_S hC (Real.sqrt_nonneg _) hS_le
    have hD4_le : z4MvBoundD4 B C α_sup (tailStepSqSum proc_mv.α proc_mv.n) ≤ D₄ :=
      z4MvBoundD4_mono_S hB hC (Real.sqrt_nonneg _) (tsum_nonneg fun (_ : ℕ) ↦ sq_nonneg _) hS_le
    have hinit_pow : ‖proc_mv.θ_init‖ ^ 4 ≤ R_init ^ 4 := by
      have h1 : ‖proc_mv.θ_init‖ ≤ R_init := by
        dsimp only [proc_mv, RegressionResamplingProcess.toMultivariateProcess]
        rw [arr.row_init_eq n hn]; exact hθ_init_bdd n
      exact pow_le_pow_left₀ (norm_nonneg _) h1 4
    have hα_nn : 0 ≤ α_sup := Real.sqrt_nonneg _
    have hS_nn : 0 ≤ S_max := (tailInvSqSum_pos 0).le
    have hM4_nn : 0 ≤ M₄ := by
      dsimp only [M₄]
      have hD3_nn := z4MvBoundD3_nonneg C α_sup S_max
      have hD4_nn := z4MvBoundD4_nonneg hB hα_nn hS_nn C
      positivity
    dsimp only [M₄]
    have h1 : z4MvBoundD3 C α_sup (tailStepSqSum proc_mv.α proc_mv.n) * ‖proc_mv.θ_init‖ ^ 4 ≤
        D₃ * R_init ^ 4 :=
      mul_le_mul hD3_le hinit_pow (by positivity) (z4MvBoundD3_nonneg _ _ _)
    nlinarith
  have hα_nn : 0 ≤ α_sup := Real.sqrt_nonneg _
  have hS_nn : 0 ≤ S_max := (tailInvSqSum_pos 0).le
  have hM4_nonneg : 0 ≤ M₄ := by
    dsimp only [M₄]
    have hD3_nn := z4MvBoundD3_nonneg C α_sup S_max
    have hD4_nn := z4MvBoundD4_nonneg hB hα_nn hS_nn C
    positivity
  refine ⟨⟨M₄, hM4_nonneg, hrow_bd⟩, fun t ↦ ?_⟩
  let K_t : ℝ := ‖t‖ ^ 4 * M₄
  have hmeas_t (q : ℕ × ℕ) :
      AEStronglyMeasurable (fun ω ↦
        ⟪t, (arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω⟫)
        (arr.row (q.1 + m) (Nat.le_add_left m q.1)).P := by
    let proc_mv := (arr.row (q.1 + m) (Nat.le_add_left m q.1)).toMultivariateProcess
    have hn_ge_q : m ≤ (arr.row (q.1 + m) (Nat.le_add_left m q.1)).n := by
      rw [arr.row_sample_size]; exact Nat.le_add_left m q.1
    have hEx_q :
        SatisfiesExistenceMv
          (M.toMultivariateModel (arr.row (q.1 + m) _).n (arr.row (q.1 + m) _).hn_pos) :=
      (hEx _ hn_ge_q).toMultivariate (arr.row (q.1 + m) _).hn_pos
    have h1 := (proc_mv.integrable_and_condExp_inner_naturalGrad_eq_zero hEx_q
      (m := q.2) (by
        dsimp only [proc_mv, RegressionResamplingProcess.toMultivariateProcess]
        rw [arr.row_N0_eq_zero]; exact Nat.zero_le _) t).1.aestronglyMeasurable
    have heq : (fun ω ↦ ⟪t, proc_mv.naturalGradSeq (q.2 + 1) ω⟫) =
        fun ω ↦ ⟪t, (arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω⟫ := by
      ext ω
      have hgt : (arr.row (q.1 + m) (Nat.le_add_left m q.1)).N₀ < q.2 + 1 := by
        rw [arr.row_N0_eq_zero]; omega
      have hmem := (arr.row (q.1 + m) (Nat.le_add_left m q.1)).X_mem_support (q.2 + 1) hgt ω
      rw [MultivariateResamplingProcess.naturalGradSeq_def,
        RegressionResamplingProcess.naturalGradSeq_def]
      dsimp only [proc_mv, RegressionResamplingProcess.toMultivariateProcess]
      rw [toMultivariateModel_naturalGrad_of_mem M _ _ _ _ hmem]
    rwa [← heq]
  have hpt (q : ℕ × ℕ) (ω) :
      ⟪t, (arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω⟫ ^ 4 ≤
        ‖t‖ ^ 4 * ‖(arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω‖ ^ 4 := by
    have h1 : |⟪t, (arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω⟫| ≤
        ‖t‖ * ‖(arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω‖ :=
      abs_real_inner_le_norm _ _
    calc ⟪t, (arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω⟫ ^ 4
        = |⟪t, (arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω⟫| ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      _ ≤ (‖t‖ * ‖(arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω‖) ^ 4 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 4
      _ = ‖t‖ ^ 4 * ‖(arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω‖ ^ 4 :=
            by ring
  have hint4 (q : ℕ × ℕ) :
      Integrable (fun ω ↦
        ⟪t, (arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω⟫ ^ 4)
        (arr.row (q.1 + m) (Nat.le_add_left m q.1)).P :=
    ((hrow_bd q.1 q.2).1.const_mul (‖t‖ ^ 4)).mono' ((hmeas_t q).pow 4) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt q ω)
  refine isUnifIntegrable_sq_of_pow_four_bdd (C := K_t) hmeas_t hint4 fun q ↦ ?_
  calc ∫ ω, ⟪t, (arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω⟫ ^ 4
        ∂(arr.row (q.1 + m) (Nat.le_add_left m q.1)).P
      ≤ ∫ ω, ‖t‖ ^ 4 *
          ‖(arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω‖ ^ 4
          ∂(arr.row (q.1 + m) (Nat.le_add_left m q.1)).P :=
        integral_mono (hint4 q) ((hrow_bd q.1 q.2).1.const_mul _) (hpt q)
    _ = ‖t‖ ^ 4 * ∫ ω,
          ‖(arr.row (q.1 + m) (Nat.le_add_left m q.1)).naturalGradSeq (q.2 + 1) ω‖ ^ 4
          ∂(arr.row (q.1 + m) (Nat.le_add_left m q.1)).P := integral_const_mul _ _
    _ ≤ K_t := mul_le_mul_of_nonneg_left (hrow_bd q.1 q.2).2 (by positivity)

/-- **Assumption G.4 (`\ref{app:as:bvm_reg2}`)**: on a neighborhood `B(θ^*, r) ⊆ Θ`,
`ℐ(θ)` is positive definite, `θ ↦ ℐ(θ)⁻¹` is `C¹`, the spectral radius
`ρ(\widehat{ℐ}_n(θ)⁻¹ - ℐ(θ)⁻¹) → 0` uniformly on `B(θ^*, r)` as `n → ∞`, and the uniform
fourth-moment condition of Proposition G.1 holds. -/
def SatisfiesBvMReg2 {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (m : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin p))
    (fisherInfoLim : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (∃ r > 0, Metric.ball θ_star r ⊆ M.Θ ∧
    (∀ θ ∈ Metric.ball θ_star r, (fisherInfoLim θ).PosDef) ∧
    (∀ j k : Fin p, ContDiffOn ℝ 1 (fun θ ↦ (fisherInfoLim θ)⁻¹ j k) (Metric.ball θ_star r)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Metric.ball θ_star r,
      spectralRadius ℝ (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        ((M.estFisherInfo n θ)⁻¹ - (fisherInfoLim θ)⁻¹)) < ENNReal.ofReal ε)) ∧
  (∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ n ≥ m, ∀ θ ∈ M.Θ,
      (∀ i ∈ Finset.range n,
        Integrable (fun y ↦ ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y)
          M.μ) ∧
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∫ y, ‖M.naturalGrad n θ y (M.X_seq i)‖ ^ 4 * M.density θ (M.X_seq i) y ∂M.μ ≤
          B + C * ‖θ‖ ^ 4)

/-- Rayleigh quotient bound (`Appendix G.3`, eq. 1833): for a symmetric real matrix `A` with
`ρ(A) < ε` (`ε > 0`), `|u^T A u| ≤ ε ‖u‖^2`. -/
lemma rayleigh_abs_inner_le_of_spectralRadius_lt {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    {ε : ℝ} (hε : 0 < ε)
    (hrho : spectralRadius ℝ (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) A) < ENNReal.ofReal ε)
    (u : EuclideanSpace ℝ (Fin p)) :
    |u.ofLp ⬝ᵥ A.mulVec u.ofLp| ≤ ε * ‖u‖ ^ 2 := by
  let T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) A
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪Matrix.toEuclideanLin A x, y⟫ = ⟪x, Matrix.toEuclideanLin A y⟫
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hA.eq]
  have hspec : spectralRadius ℝ T = (‖T‖₊ : ℝ≥0∞) :=
    ContinuousLinearMap.spectralRadius_eq_nnNorm T hT_sa
  rw [hspec, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hε] at hrho
  have hinner : u.ofLp ⬝ᵥ A.mulVec u.ofLp = ⟪u, T u⟫ := by
    rw [real_inner_comm]
    rfl
  rw [hinner]
  calc |⟪u, T u⟫| ≤ ‖u‖ * ‖T u‖ := abs_real_inner_le_norm u (T u)
    _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg u)
    _ = ‖T‖ * ‖u‖ ^ 2 := by ring
    _ ≤ ε * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hrho.le (sq_nonneg ‖u‖)

end RegressionBvM

end Papers.arxiv_2410_17692
