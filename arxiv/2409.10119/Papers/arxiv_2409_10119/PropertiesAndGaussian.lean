module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Paolo Giudici, Giuseppe
   Toscani, "Extending the Gini Index to Higher Dimensions via Whitening Processes",
   arXiv:2409.10119, https://arxiv.org/abs/2409.10119, DOI: https://doi.org/10.4171/rlm/1050.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10119.MultivariateGini
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Properties of $G_1$, Gaussian Closed Form, and Empirical Correlation Matrix

Extreme-value witnesses ($G_1(\mu_\varepsilon) \le \varepsilon$ and
$G_1(\mu_\varepsilon) \ge 1 - \varepsilon$), scale invariance, repaired Rising Tide theorems and a
four-dimensional strictly positive counterexample, asymptotic single-coordinate dominance, the
closed-form $G_1$ formula for multivariate Gaussian distributions, and positive definiteness of
the Table 2 empirical market correlation matrix.

## Main declarations

- `Papers.arxiv_2409_10119.twoPointCoordLaw`, `Papers.arxiv_2409_10119.twoPointProductLaw`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_twoPointProductLaw`,
  `Papers.arxiv_2409_10119.pointOneShiftLaw`,
  `Papers.arxiv_2409_10119.exists_multivariateGiniOne_le`,
  `Papers.arxiv_2409_10119.pointTwoPaperLaw`,
  `Papers.arxiv_2409_10119.pointTwoUnitVarLaw`,
  `Papers.arxiv_2409_10119.exists_one_sub_le_multivariateGiniOne`: independent two-point product
  laws and Corollary 1 Points 1 and 2 ($G_1(\mu_\varepsilon) \le \varepsilon$ and
  $G_1(\mu_\varepsilon) \ge 1 - \varepsilon$).
- `Papers.arxiv_2409_10119.multivariateGiniOne_scale`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_map_add_const_le_of_zcaCorrWhiten_nonneg`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_map_add_const_le_of_posDefInvSqrt_nonneg`,
  `Papers.arxiv_2409_10119.multivariateGiniOne_map_add_const_le_of_covToCorr_offDiag_nonpos`,
  `Papers.arxiv_2409_10119.risingTideCorrMatrix`,
  `Papers.arxiv_2409_10119.risingTideCounterLaw`,
  `Papers.arxiv_2409_10119.risingTideShiftVec`,
  `Papers.arxiv_2409_10119.risingTide_counterexample`: scale invariance, repaired Rising Tide
  theorems, and a strictly positive four-dimensional counterexample with
  $G_1(\mathbf{X}) < G_1(\mathbf{X} + \mathbf{c})$.
- `Papers.arxiv_2409_10119.abs_multivariateGiniOne_sub_univariateGini_le`,
  `Papers.arxiv_2409_10119.tendsto_multivariateGiniOne_sub_univariateGini_add_smul`: finite-sample
  dominance bound and asymptotic convergence
  $G_1(\mathbf{X} + t\mathbf{v}) - G(X_{i_0}^* + t) \to 0$ (Corollary 1 Point 4).
- `Papers.arxiv_2409_10119.multivariateGiniOne_multivariateGaussian`: closed-form $G_1$ for
  multivariate Gaussian laws (Theorem 5).
- `Papers.arxiv_2409_10119.empiricalMarketCorrMatrix`,
  `Papers.arxiv_2409_10119.posDef_empiricalMarketCorrMatrix`: positive definiteness of the
  $3 \times 3$ market correlation matrix in Table 2.

## Source correspondence

- `main.tex` (`arXiv:2409.10119v1`, Sections 3–4, lines 656–887):
  `\label{crr:properties}`, and
  `\label{results}`.

## Formalization Notes

- `arXiv:2409.10119v1`, Section 3, lines 706–760:
  1. Line 706 writes $G_1(\mathbf{X}) = G(X_1) = 1$ and line 712 writes
     $G_1(\mathbf{X}_M) = 1 / (1 + M)$ for independent $X_i \in \{0, 2\}$ with probability $1/2$
     each; the exact values are $1 / 2$ and $1 / (2(1 + M))$, which still satisfy
     $G_1(\mathbf{X}_M) \le \varepsilon$ for $M > 1 / (2\varepsilon)$.
  2. Line 730 states that $X_i \in \{0, (\sqrt{p}(1 - p))^{-1}\}$ with probabilities $(1 - p, p)$
     has identity covariance matrix; its variance is $(1 - p)^{-1}$, so $\Sigma = (1 - p)^{-1} I_n$
     and $W_\mu^{\mathrm{ZCA}} = \sqrt{1 - p}\, I_n$, while scale invariance of $G_1$ still yields
     $G_1(\mathbf{X}) = 1 - p$.
  3. Line 759 invokes Theorem 3 to assert
     $W_\mu^{\mathrm{ZCA}} \mathbf{c} \ge 0$ for $\mathbf{c} \ge 0$ in the proof of the Rising Tide
     inequality $G_1(\mathbf{X} + \mathbf{c}) \le G_1(\mathbf{X})$. On
     `Papers.arxiv_2409_10119.risingTideCounterLaw` (supported strictly in $(0, \infty)^4$,
     positive-definite correlation covariance $(1/4) P$ with $P =$
     `Papers.arxiv_2409_10119.risingTideCorrMatrix`, whitened mean $(16, 10, 10, 10) > 0$) and
     $\mathbf{c} = (1, 1/100, 1/100, 1/100) \in (0, \infty)^4$,
     $G_1(\mathbf{X}) < G_1(\mathbf{X} + \mathbf{c})$. Under the repaired hypothesis
     $W_\mu^{\mathrm{ZCA}} \mathbf{m} \ge 0$ and $W_\mu^{\mathrm{ZCA}} \mathbf{c} \ge 0$ (which
     holds for $\mathbf{X} \ge 0$ a.s. and $\mathbf{c} \ge 0$ whenever $(P^{-1/2})_{ij} \ge 0$ or
     $P_{ij} \le 0$ for $i \ne j$), $G_1(\mathbf{X} + \mathbf{c}) \le G_1(\mathbf{X})$ holds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix MatrixOrder ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2409_10119

/-! ### 1. Independent two-point product laws and Corollary 1 Points 1 & 2 -/

section TwoPointLaws

/-- Univariate two-point measure `(1 - p) • δ_a + p • δ_b` on `ℝ`. -/
noncomputable def twoPointCoordLaw (a b p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b

/-- Explicit formula for `twoPointCoordLaw`. -/
theorem twoPointCoordLaw_def (a b p : ℝ) :
    twoPointCoordLaw a b p =
      ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b := rfl

/-- `twoPointCoordLaw a b p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_twoPointCoordLaw (a b : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointCoordLaw a b p) := by
  refine ⟨?_⟩
  rw [twoPointCoordLaw_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
  simp

/-- Every normed-group-valued function on `ℝ` is integrable under `twoPointCoordLaw a b p`. -/
theorem integrable_twoPointCoordLaw {E : Type*} [NormedAddCommGroup E] (a b p : ℝ)
    (f : ℝ → E) : Integrable f (twoPointCoordLaw a b p) := by
  rw [twoPointCoordLaw_def]
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top |>.add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- `twoPointCoordLaw a b p` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_id_twoPointCoordLaw (a b p : ℝ) : MemLp id 2 (twoPointCoordLaw a b p) := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  exact integrable_twoPointCoordLaw a b p _

/-- Closed-form Bochner integral under `twoPointCoordLaw a b p` for `0 ≤ p ≤ 1`. -/
theorem integral_twoPointCoordLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → E) :
    ∫ x, f x ∂twoPointCoordLaw a b p = (1 - p) • f a + p • f b := by
  rw [twoPointCoordLaw_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]

/-- Mean of `twoPointCoordLaw a b p`: `(1 - p) * a + p * b`. -/
@[simp, grind =]
theorem integral_id_twoPointCoordLaw {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x, x ∂twoPointCoordLaw a b p = (1 - p) * a + p * b := by
  simpa [smul_eq_mul] using integral_twoPointCoordLaw hp0 hp1 (id : ℝ → ℝ)

/-- Variance of `twoPointCoordLaw a b p`: `p * (1 - p) * (b - a) ^ 2`. -/
@[simp, grind =]
theorem variance_id_twoPointCoordLaw {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Var[id; twoPointCoordLaw a b p] = p * (1 - p) * (b - a) ^ 2 := by
  have := isProbabilityMeasure_twoPointCoordLaw a b hp0 hp1
  rw [variance_eq_integral aemeasurable_id]
  dsimp [id]
  rw [integral_twoPointCoordLaw hp0 hp1, integral_id_twoPointCoordLaw hp0 hp1]
  simp only [smul_eq_mul]; ring

/-- Expected pairwise absolute difference of `twoPointCoordLaw a b p`: `2 * p * (1 - p) * |b - a|`.
-/
theorem integral_prod_abs_sub_twoPointCoordLaw {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u, |u.1 - u.2| ∂((twoPointCoordLaw a b p).prod (twoPointCoordLaw a b p)) =
      2 * p * (1 - p) * |b - a| := by
  have := isProbabilityMeasure_twoPointCoordLaw a b hp0 hp1
  rw [integral_prod _
    (integrable_prod_abs_sub ((memLp_two_id_twoPointCoordLaw a b p).integrable one_le_two))]
  simp_rw [integral_twoPointCoordLaw hp0 hp1]
  simp only [smul_eq_mul, sub_self, abs_zero, mul_zero, zero_add, add_zero, abs_sub_comm b a]
  ring

/-- Independent product two-point law on `EuclideanSpace ℝ ι` with coordinate marginal
`twoPointCoordLaw a b p`. -/
noncomputable def twoPointProductLaw (ι : Type*) [Fintype ι] (a b p : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  (Measure.pi fun _ : ι ↦ twoPointCoordLaw a b p).map (WithLp.equiv 2 (ι → ℝ)).symm

/-- Explicit formula for `twoPointProductLaw`. -/
theorem twoPointProductLaw_def (ι : Type*) [Fintype ι] (a b p : ℝ) :
    twoPointProductLaw ι a b p =
      (Measure.pi fun _ : ι ↦ twoPointCoordLaw a b p).map (WithLp.equiv 2 (ι → ℝ)).symm := rfl

private lemma measurable_withLp_equiv_symm (ι : Type*) [Finite ι] :
    Measurable (⇑(WithLp.equiv 2 (ι → ℝ)).symm : (ι → ℝ) → EuclideanSpace ℝ ι) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  exact (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearMap.measurable

private lemma measurable_euclidean_eval {ι : Type*} [Finite ι] (i : ι) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ x i) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  exact (measurable_pi_apply i).comp
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearMap.measurable

/-- `twoPointProductLaw ι a b p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_twoPointProductLaw (ι : Type*) [Fintype ι]
    (a b : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointProductLaw ι a b p) := by
  have := isProbabilityMeasure_twoPointCoordLaw a b hp0 hp1
  refine ⟨?_⟩
  rw [twoPointProductLaw_def, Measure.map_apply (measurable_withLp_equiv_symm ι) MeasurableSet.univ]
  simp

/-- Every coordinate `x ↦ x i` under `twoPointProductLaw ι a b p` has marginal law
`twoPointCoordLaw a b p` when `0 ≤ p ≤ 1`. -/
theorem map_eval_twoPointProductLaw {ι : Type*} [Fintype ι] {a b p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : ι) :
    (twoPointProductLaw ι a b p).map (fun x : EuclideanSpace ℝ ι ↦ x i) =
      twoPointCoordLaw a b p := by
  have := isProbabilityMeasure_twoPointCoordLaw a b hp0 hp1
  rw [twoPointProductLaw_def,
    Measure.map_map (measurable_euclidean_eval i) (measurable_withLp_equiv_symm ι)]
  exact (measurePreserving_eval (fun _ : ι ↦ twoPointCoordLaw a b p) i).map_eq

/-- Coordinates of `twoPointProductLaw ι a b p` are mutually independent for `0 ≤ p ≤ 1`. -/
theorem iIndepFun_eval_twoPointProductLaw {ι : Type*} [Fintype ι] {a b p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iIndepFun (fun (i : ι) (x : EuclideanSpace ℝ ι) ↦ x i) (twoPointProductLaw ι a b p) := by
  have := isProbabilityMeasure_twoPointProductLaw ι a b hp0 hp1
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ (measurable_euclidean_eval i).aemeasurable)).mpr ?_
  simp_rw [map_eval_twoPointProductLaw hp0 hp1]
  rw [twoPointProductLaw_def, Measure.map_map (by fun_prop) (measurable_withLp_equiv_symm ι)]
  have hid : ((fun (ω : EuclideanSpace ℝ ι) (i : ι) ↦ ω i) ∘
      ⇑(WithLp.equiv 2 (ι → ℝ)).symm) = id := rfl
  rw [hid, Measure.map_id]

/-- `twoPointProductLaw ι a b p` has finite second moment (`MemLp id 2`) for `0 ≤ p ≤ 1`. -/
theorem memLp_two_id_twoPointProductLaw {ι : Type*} [Fintype ι] {a b p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : MemLp id 2 (twoPointProductLaw ι a b p) := by
  classical
  have := isProbabilityMeasure_twoPointProductLaw ι a b hp0 hp1
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  have hcoord : ∀ i : ι, Integrable (fun x : EuclideanSpace ℝ ι ↦ (x i) ^ 2)
      (twoPointProductLaw ι a b p) := fun i ↦ by
    have hmap : Integrable (fun u : ℝ ↦ u ^ 2)
        ((twoPointProductLaw ι a b p).map (fun x : EuclideanSpace ℝ ι ↦ x i)) := by
      rw [map_eval_twoPointProductLaw hp0 hp1 i]
      exact integrable_twoPointCoordLaw a b p _
    exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (measurable_euclidean_eval i).aemeasurable).mp hmap
  have hsum_finset : ∀ s : Finset ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ ∑ i ∈ s, (x i) ^ 2)
        (twoPointProductLaw ι a b p) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hcoord i).add ih
  refine (hsum_finset Finset.univ).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [id]
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma ae_ofReal_smul_dirac_iff' {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {c : ℝ} (hc : 0 < c) {x₀ : α} {p : α → Prop} :
    (∀ᵐ x ∂(ENNReal.ofReal c • Measure.dirac x₀), p x) ↔ p x₀ := by
  by_cases hpx : p x₀
  · rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero,
      Measure.dirac_apply, Set.indicator_of_notMem (not_not.mpr hpx)]
    simp [hpx]
  · simp [ENNReal.ofReal_eq_zero, not_le.mpr hc, hpx]

/-- Almost-sure support characterization for `twoPointProductLaw ι a b p` (`0 ≤ p ≤ 1`): every
coordinate lies in `{a, b}` almost surely. -/
theorem ae_twoPointProductLaw {ι : Type*} [Fintype ι] {a b p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂twoPointProductLaw ι a b p, ∀ i : ι, x i = a ∨ x i = b := by
  have := isProbabilityMeasure_twoPointProductLaw ι a b hp0 hp1
  rw [ae_all_iff]
  intro i
  have hmset : MeasurableSet ({a, b} : Set ℝ) := by simp
  have hmap : ∀ᵐ u ∂((twoPointProductLaw ι a b p).map (fun x : EuclideanSpace ℝ ι ↦ x i)),
      u ∈ ({a, b} : Set ℝ) := by
    rw [map_eval_twoPointProductLaw hp0 hp1 i, twoPointCoordLaw_def]
    rcases eq_or_lt_of_le hp0 with rfl | hp0'
    · simp only [sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero]
      rw [ae_dirac_iff (by exact hmset)]
      simp
    · rcases eq_or_lt_of_le hp1 with rfl | hp1'
      · simp only [sub_self, ENNReal.ofReal_zero, zero_smul, zero_add, ENNReal.ofReal_one, one_smul]
        rw [ae_dirac_iff (by exact hmset)]
        simp
      · simp [ae_add_measure_iff, ae_ofReal_smul_dirac_iff' (sub_pos.mpr hp1'),
          ae_ofReal_smul_dirac_iff' hp0']
  exact (ae_map_iff (measurable_euclidean_eval i).aemeasurable hmset).mp hmap

/-- Mean of `twoPointProductLaw ι a b p`: constant vector `(1 - p) * a + p * b`. -/
@[simp, grind =]
theorem integral_id_twoPointProductLaw {ι : Type*} [Fintype ι] {a b p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x, x ∂twoPointProductLaw ι a b p = WithLp.toLp 2 fun _ : ι ↦ (1 - p) * a + p * b := by
  have := isProbabilityMeasure_twoPointProductLaw ι a b hp0 hp1
  have hint := (memLp_two_id_twoPointProductLaw (ι := ι) (a := a) (b := b) hp0 hp1).integrable
    one_le_two
  ext i
  have hproj_comm : ∫ x, (EuclideanSpace.proj (𝕜 := ℝ) i) (id x) ∂twoPointProductLaw ι a b p =
      (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ x, id x ∂twoPointProductLaw ι a b p) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  dsimp only [id] at hproj_comm
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ x, x ∂twoPointProductLaw ι a b p) = _
  rw [← hproj_comm]
  have hmap : ∫ u, u ∂((twoPointProductLaw ι a b p).map (fun x : EuclideanSpace ℝ ι ↦ x i)) =
      ∫ x, (EuclideanSpace.proj (𝕜 := ℝ) i) x ∂twoPointProductLaw ι a b p :=
    integral_map (measurable_euclidean_eval i).aemeasurable aestronglyMeasurable_id
  rw [← hmap, map_eval_twoPointProductLaw hp0 hp1 i, integral_id_twoPointCoordLaw hp0 hp1]

/-- Covariance matrix of `twoPointProductLaw ι a b p`: `(p * (1 - p) * (b - a) ^ 2) • 1`. -/
@[simp, grind =]
theorem covMatrix_twoPointProductLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {a b p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    TauCeti.covMatrix (twoPointProductLaw ι a b p) =
      (p * (1 - p) * (b - a) ^ 2) • (1 : Matrix ι ι ℝ) := by
  have := isProbabilityMeasure_twoPointProductLaw ι a b hp0 hp1
  have heval :
      ∀ i : ι, MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 (twoPointProductLaw ι a b p) := by
    intro i
    rw [memLp_two_iff_integrable_sq_norm (measurable_euclidean_eval i).aestronglyMeasurable]
    have hmap : Integrable (fun u : ℝ ↦ u ^ 2)
        ((twoPointProductLaw ι a b p).map (fun x : EuclideanSpace ℝ ι ↦ x i)) := by
      rw [map_eval_twoPointProductLaw hp0 hp1 i]
      exact integrable_twoPointCoordLaw a b p _
    have hint := (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (measurable_euclidean_eval i).aemeasurable).mp hmap
    exact hint.congr (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hind := iIndepFun_eval_twoPointProductLaw (ι := ι) (a := a) (b := b) hp0 hp1
  ext i j
  rw [TauCeti.covMatrix_apply, Matrix.smul_apply]
  by_cases hij : i = j
  · subst hij
    have hm : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i) (twoPointProductLaw ι a b p) :=
      (measurable_euclidean_eval i).aemeasurable
    rw [covariance_self hm, ← variance_id_map hm, map_eval_twoPointProductLaw hp0 hp1 i,
      variance_id_twoPointCoordLaw hp0 hp1, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  · rw [(hind.indepFun hij).covariance_eq_zero (heval i) (heval j),
      Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]

/-- `covMatrix (twoPointProductLaw ι a b p)` is positive definite for `0 < p < 1` and `a ≠ b`. -/
theorem posDef_covMatrix_twoPointProductLaw {ι : Type*} [Fintype ι] {a b p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hab : a ≠ b) :
    (TauCeti.covMatrix (twoPointProductLaw ι a b p)).PosDef := by
  classical
  rw [covMatrix_twoPointProductLaw hp0.le hp1.le]
  have hc : 0 < p * (1 - p) * (b - a) ^ 2 :=
    mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm))
  exact (Matrix.PosDef.one (n := ι)).smul hc

/-- Canonical ZCA-cor whitening matrix of `twoPointProductLaw ι a b p` for `0 < p < 1`, `a ≠ b`. -/
theorem zcaCorrWhiten_covMatrix_twoPointProductLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hab : a ≠ b) :
    Matrix.zcaCorrWhiten (TauCeti.covMatrix (twoPointProductLaw ι a b p)) =
      (Real.sqrt (p * (1 - p) * (b - a) ^ 2))⁻¹ • (1 : Matrix ι ι ℝ) := by
  have hc : 0 < p * (1 - p) * (b - a) ^ 2 :=
    mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm))
  rw [covMatrix_twoPointProductLaw hp0.le hp1.le, Matrix.zcaCorrWhiten_def]
  have hvar : Matrix.varDiagInvSqrt ((p * (1 - p) * (b - a) ^ 2) • (1 : Matrix ι ι ℝ)) =
      (Real.sqrt (p * (1 - p) * (b - a) ^ 2))⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.varDiagInvSqrt_def]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hcorr : Matrix.covToCorr ((p * (1 - p) * (b - a) ^ 2) • (1 : Matrix ι ι ℝ)) = 1 := by
    rw [Matrix.covToCorr_def, hvar]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul]
    have hsc : (Real.sqrt (p * (1 - p) * (b - a) ^ 2))⁻¹ *
        (p * (1 - p) * (b - a) ^ 2 * (Real.sqrt (p * (1 - p) * (b - a) ^ 2))⁻¹) = 1 := by
      have hsq : Real.sqrt (p * (1 - p) * (b - a) ^ 2) ^ 2 = p * (1 - p) * (b - a) ^ 2 :=
        Real.sq_sqrt hc.le
      calc (Real.sqrt (p * (1 - p) * (b - a) ^ 2))⁻¹ *
            (p * (1 - p) * (b - a) ^ 2 * (Real.sqrt (p * (1 - p) * (b - a) ^ 2))⁻¹)
        _ = (p * (1 - p) * (b - a) ^ 2) / Real.sqrt (p * (1 - p) * (b - a) ^ 2) ^ 2 := by ring
        _ = (p * (1 - p) * (b - a) ^ 2) / (p * (1 - p) * (b - a) ^ 2) := by rw [hsq]
        _ = 1 := div_self hc.ne'
    rw [hsc, one_smul]
  rw [hcorr, posDefInvSqrt_one, one_mul, hvar]

/-- Each whitened coordinate law of `twoPointProductLaw ι a b p` is the rescaled `twoPointCoordLaw`
when `0 < p < 1` and `a ≠ b`. -/
theorem whitenedComponentLaw_twoPointProductLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hab : a ≠ b) (i : ι) :
    whitenedComponentLaw (twoPointProductLaw ι a b p) i =
      (twoPointCoordLaw a b p).map (fun u : ℝ ↦ (Real.sqrt (p * (1 - p) * (b - a) ^ 2))⁻¹ * u) := by
  rw [whitenedComponentLaw_eq_map, zcaCorrWhiten_covMatrix_twoPointProductLaw hp0 hp1 hab,
    ← map_eval_twoPointProductLaw hp0.le hp1.le i, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp

/-- Closed-form $\ell_1$ ZCA-cor Gini index of `twoPointProductLaw ι a b p` for non-empty `ι`,
`0 < p < 1`, `a ≠ b`, and `(1 - p) * a + p * b ≠ 0`. -/
theorem multivariateGiniOne_twoPointProductLaw {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι]
    {a b p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hab : a ≠ b)
    (hm : (1 - p) * a + p * b ≠ 0) :
    multivariateGiniOne (twoPointProductLaw ι a b p) =
      (p * (1 - p) * |b - a|) / |(1 - p) * a + p * b| := by
  have := isProbabilityMeasure_twoPointProductLaw ι a b hp0.le hp1.le
  have := isProbabilityMeasure_twoPointCoordLaw a b hp0.le hp1.le
  have hlp := memLp_two_id_twoPointProductLaw (ι := ι) (a := a) (b := b) hp0.le hp1.le
  have hc : 0 < p * (1 - p) * (b - a) ^ 2 :=
    mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm))
  have hs_pos : 0 < (Real.sqrt (p * (1 - p) * (b - a) ^ 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hc)
  have hmStar : ∀ i : ι,
      ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (twoPointProductLaw ι a b p))).toEuclideanLin
        (∫ x, x ∂twoPointProductLaw ι a b p)) i ≠ 0 := fun i ↦ by
    rw [zcaCorrWhiten_covMatrix_twoPointProductLaw hp0 hp1 hab,
      integral_id_twoPointProductLaw hp0.le hp1.le]
    simp [hs_pos.ne', hm]
  rcases multivariateGiniOne_eq_convex_combination hlp hmStar with ⟨_, hw_sum, hdec⟩
  have hcomp : ∀ i : ι, univariateGini (whitenedComponentLaw (twoPointProductLaw ι a b p) i) =
      (p * (1 - p) * |b - a|) / |(1 - p) * a + p * b| := fun i ↦ by
    rw [whitenedComponentLaw_twoPointProductLaw hp0 hp1 hab i,
      univariateGini_map_pos_mul hs_pos, univariateGini_def,
      integral_prod_abs_sub_twoPointCoordLaw hp0.le hp1.le,
      integral_id_twoPointCoordLaw hp0.le hp1.le]
    field_simp
  rw [hdec]
  simp_rw [hcomp]
  rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Shifted Bernoulli product law `X_i ∈ {M, 2 + M}` with equal probability `1 / 2` (Corollary 1
Point 1). -/
noncomputable def pointOneShiftLaw (ι : Type*) [Fintype ι] (M : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  twoPointProductLaw ι M (2 + M) (1 / 2)

/-- Exact properties of `pointOneShiftLaw ι M` for `0 < M`: almost surely supported in `(0, ∞)^ι`,
identity covariance matrix, and `G_1(pointOneShiftLaw ι M) = 1 / (2 * (1 + M))`. -/
theorem pointOneShiftLaw_spec {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι] {M : ℝ}
    (hM : 0 < M) :
    IsProbabilityMeasure (pointOneShiftLaw ι M) ∧
    MemLp id 2 (pointOneShiftLaw ι M) ∧
    (∀ᵐ x ∂pointOneShiftLaw ι M, ∀ i : ι, 0 < x i) ∧
    TauCeti.covMatrix (pointOneShiftLaw ι M) = 1 ∧
    multivariateGiniOne (pointOneShiftLaw ι M) = 1 / (2 * (1 + M)) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hab : M ≠ 2 + M := by linarith
  have hm : (1 - (1 / 2 : ℝ)) * M + (1 / 2 : ℝ) * (2 + M) ≠ 0 := by linarith
  refine ⟨isProbabilityMeasure_twoPointProductLaw ι M (2 + M) hp0.le hp1.le,
    memLp_two_id_twoPointProductLaw hp0.le hp1.le, ?_, ?_, ?_⟩
  · refine (ae_twoPointProductLaw (ι := ι) hp0.le hp1.le).mono fun x hx i ↦ ?_
    rcases hx i with h | h <;> linarith
  · rw [pointOneShiftLaw, covMatrix_twoPointProductLaw hp0.le hp1.le]
    norm_num
  · rw [pointOneShiftLaw, multivariateGiniOne_twoPointProductLaw hp0 hp1 hab hm]
    have h1 : |2 + M - M| = 2 := by
      rw [show 2 + M - M = (2 : ℝ) by ring, abs_of_pos two_pos]
    have h2 : |(1 - (1 / 2 : ℝ)) * M + (1 / 2 : ℝ) * (2 + M)| = 1 + M := by
      rw [show (1 - (1 / 2 : ℝ)) * M + (1 / 2 : ℝ) * (2 + M) = 1 + M by ring,
        abs_of_pos (by linarith)]
    rw [h1, h2]
    field_simp
    ring

/-- **Corollary 1 Point 1**: for every `ε > 0` and non-empty finite index type
`ι`, there exists a Borel probability measure `μ` supported strictly in `(0, ∞)^ι` with identity
covariance matrix and `0 < multivariateGiniOne μ ≤ ε`. -/
theorem exists_multivariateGiniOne_le {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ (∀ᵐ x ∂μ, ∀ i : ι, 0 < x i) ∧
      TauCeti.covMatrix μ = 1 ∧ 0 < multivariateGiniOne μ ∧ multivariateGiniOne μ ≤ ε := by
  let M : ℝ := max 1 ε⁻¹
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 ε⁻¹)
  rcases pointOneShiftLaw_spec (ι := ι) hM with ⟨hprob, hlp, hpos, hcov, hg⟩
  refine ⟨pointOneShiftLaw ι M, hprob, hlp, hpos, hcov, ?_, ?_⟩
  · rw [hg]; positivity
  · rw [hg]
    have hM_ge : ε⁻¹ ≤ M := le_max_right 1 ε⁻¹
    have hden : ε⁻¹ ≤ 2 * (1 + M) := by linarith
    calc 1 / (2 * (1 + M)) ≤ 1 / ε⁻¹ := one_div_le_one_div_of_le (inv_pos.mpr hε) hden
      _ = ε := by rw [one_div, inv_inv]

/-- Paper's two-point law `X_i ∈ {0, (√p (1 - p))⁻¹}` with probabilities `(1 - p, p)` (lines
721–735). -/
noncomputable def pointTwoPaperLaw (ι : Type*) [Fintype ι] (p : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  twoPointProductLaw ι 0 (Real.sqrt p * (1 - p))⁻¹ p

/-- Unit-variance two-point law `X_i ∈ {0, (√(p (1 - p)))⁻¹}` with probabilities `(1 - p, p)`,
having exact identity covariance matrix `1`. -/
noncomputable def pointTwoUnitVarLaw (ι : Type*) [Fintype ι] (p : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  twoPointProductLaw ι 0 (Real.sqrt (p * (1 - p)))⁻¹ p

/-- Both `pointTwoPaperLaw ι p` (covariance `(1 - p)⁻¹ • 1`) and `pointTwoUnitVarLaw ι p`
(covariance `1`) satisfy `multivariateGiniOne = 1 - p` for all `p ∈ (0, 1)`. -/
theorem pointTwoLaws_spec {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    (IsProbabilityMeasure (pointTwoPaperLaw ι p) ∧ MemLp id 2 (pointTwoPaperLaw ι p) ∧
      (∀ᵐ x ∂pointTwoPaperLaw ι p, ∀ i : ι, 0 ≤ x i) ∧
      TauCeti.covMatrix (pointTwoPaperLaw ι p) = (1 - p)⁻¹ • (1 : Matrix ι ι ℝ) ∧
      multivariateGiniOne (pointTwoPaperLaw ι p) = 1 - p) ∧
    (IsProbabilityMeasure (pointTwoUnitVarLaw ι p) ∧ MemLp id 2 (pointTwoUnitVarLaw ι p) ∧
      (∀ᵐ x ∂pointTwoUnitVarLaw ι p, ∀ i : ι, 0 ≤ x i) ∧
      TauCeti.covMatrix (pointTwoUnitVarLaw ι p) = 1 ∧
      multivariateGiniOne (pointTwoUnitVarLaw ι p) = 1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hb1_pos : 0 < (Real.sqrt p * (1 - p))⁻¹ := inv_pos.mpr (mul_pos hsp h1p)
  have hb2_pos : 0 < (Real.sqrt (p * (1 - p)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hp0 h1p))
  have hm1 : (1 - p) * 0 + p * (Real.sqrt p * (1 - p))⁻¹ ≠ 0 := by positivity
  have hm2 : (1 - p) * 0 + p * (Real.sqrt (p * (1 - p)))⁻¹ ≠ 0 := by positivity
  refine ⟨⟨isProbabilityMeasure_twoPointProductLaw ι 0 (Real.sqrt p * (1 - p))⁻¹ hp0.le hp1.le,
      memLp_two_id_twoPointProductLaw hp0.le hp1.le, ?_, ?_, ?_⟩,
    ⟨isProbabilityMeasure_twoPointProductLaw ι 0 (Real.sqrt (p * (1 - p)))⁻¹ hp0.le hp1.le,
      memLp_two_id_twoPointProductLaw hp0.le hp1.le, ?_, ?_, ?_⟩⟩
  · refine (ae_twoPointProductLaw (ι := ι) hp0.le hp1.le).mono fun x hx i ↦ ?_
    rcases hx i with h | h
    · rw [h]
    · rw [h]; exact hb1_pos.le
  · rw [pointTwoPaperLaw, covMatrix_twoPointProductLaw hp0.le hp1.le]
    congr 1
    simp only [sub_zero, mul_inv, mul_pow, inv_pow]
    rw [Real.sq_sqrt hp0.le]
    field_simp [hp0.ne', h1p.ne']
  · rw [pointTwoPaperLaw, multivariateGiniOne_twoPointProductLaw hp0 hp1 hb1_pos.ne hm1]
    simp only [sub_zero, abs_of_pos hb1_pos, mul_zero, zero_add]
    rw [abs_of_pos (mul_pos hp0 hb1_pos)]
    field_simp [hp0.ne', h1p.ne', hsp.ne']
  · refine (ae_twoPointProductLaw (ι := ι) hp0.le hp1.le).mono fun x hx i ↦ ?_
    rcases hx i with h | h
    · rw [h]
    · rw [h]; exact hb2_pos.le
  · rw [pointTwoUnitVarLaw, covMatrix_twoPointProductLaw hp0.le hp1.le]
    have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_pos hp0 h1p).le
    have hc : p * (1 - p) * ((Real.sqrt (p * (1 - p)))⁻¹ - 0) ^ 2 = 1 := by
      calc p * (1 - p) * ((Real.sqrt (p * (1 - p)))⁻¹ - 0) ^ 2
        _ = p * (1 - p) / Real.sqrt (p * (1 - p)) ^ 2 := by ring
        _ = p * (1 - p) / (p * (1 - p)) := by rw [hsq]
        _ = 1 := div_self (mul_pos hp0 h1p).ne'
    rw [hc, one_smul]
  · rw [pointTwoUnitVarLaw, multivariateGiniOne_twoPointProductLaw hp0 hp1 hb2_pos.ne hm2]
    have hsp12 : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (mul_pos hp0 h1p)
    simp only [sub_zero, abs_of_pos hb2_pos, mul_zero, zero_add]
    rw [abs_of_pos (mul_pos hp0 hb2_pos)]
    field_simp [hp0.ne', hsp12.ne']

/-- **Corollary 1 Point 2**: for every `ε > 0` and non-empty finite index type
`ι`, there exists a Borel probability measure `μ` supported in `[0, ∞)^ι` with identity covariance
matrix and `1 - ε ≤ multivariateGiniOne μ ≤ 1`. -/
theorem exists_one_sub_le_multivariateGiniOne {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ (∀ᵐ x ∂μ, ∀ i : ι, 0 ≤ x i) ∧
      TauCeti.covMatrix μ = 1 ∧ 1 - ε ≤ multivariateGiniOne μ ∧ multivariateGiniOne μ ≤ 1 := by
  let p : ℝ := min ε (1 / 2)
  have hp0 : 0 < p := lt_min hε (by norm_num)
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_right ε (1 / 2)) (by norm_num)
  rcases (pointTwoLaws_spec (ι := ι) hp0 hp1).2 with ⟨hprob, hlp, hnn, hcov, hg⟩
  refine ⟨pointTwoUnitVarLaw ι p, hprob, hlp, hnn, hcov, ?_, ?_⟩
  · rw [hg]; linarith [min_le_left ε (1 / 2)]
  · rw [hg]; linarith

end TwoPointLaws

/-! ### 2. Scale invariance, repaired Rising Tide, and 4D counterexample -/

section ScaleInvarianceAndRisingTide

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Corollary 1 Point 3 (Scale Invariance)**: `multivariateGiniOne` is
invariant under positive diagonal coordinate rescaling. -/
theorem multivariateGiniOne_scale {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hS : (TauCeti.covMatrix μ).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    multivariateGiniOne (μ.map (Matrix.diagonal q).toEuclideanLin) = multivariateGiniOne μ := by
  have hmap_lp : MemLp id 2 (μ.map (Matrix.diagonal q).toEuclideanLin) :=
    memLp_two_map_toEuclideanLin hμ (Matrix.diagonal q)
  rw [multivariateGiniOne_eq_multivariateGiniLp_one hmap_lp,
    multivariateGiniOne_eq_multivariateGiniLp_one hμ,
    multivariateGiniLp_scale 1 hμ hS hq]

private lemma isUnit_det_zcaCorrWhiten_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsUnit (Matrix.zcaCorrWhiten S).det := by
  have hW : Matrix.zcaCorrWhiten S * S * (Matrix.zcaCorrWhiten S)ᵀ = 1 :=
    Matrix.isWhiteningMatrix_iff.mp hS.zcaCorrWhiten_spec.1
  refine IsUnit.of_mul_eq_one (S * (Matrix.zcaCorrWhiten S)ᵀ).det ?_
  rw [← Matrix.det_mul, ← Matrix.mul_assoc, hW, Matrix.det_one]

/-- **Repaired Rising Tide theorem (general whitened-non-negativity form)**: whenever `covMatrix μ`
is positive definite, `∫ x, x ∂μ ≠ 0`, and every coordinate of both the whitened mean
`W_μ^{ZCA} m` and the whitened shift `W_μ^{ZCA} c` is non-negative,
`multivariateGiniOne (μ.map (· + c)) ≤ multivariateGiniOne μ`. -/
theorem multivariateGiniOne_map_add_const_le_of_zcaCorrWhiten_nonneg
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef) (hmean : ∫ x, x ∂μ ≠ 0) (c : EuclideanSpace ℝ ι)
    (hm_nn : ∀ i : ι, 0 ≤ ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin
      (∫ x, x ∂μ)) i)
    (hc_nn : ∀ i : ι, 0 ≤ ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin c) i) :
    multivariateGiniOne (μ.map (· + c)) ≤ multivariateGiniOne μ := by
  have hint : Integrable id μ := hμ.integrable one_le_two
  let W := Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)
  have hWm_ne : W.toEuclideanLin (∫ x, x ∂μ) ≠ 0 := by
    intro h0
    apply hmean
    have hmul : (W⁻¹ * W).toEuclideanLin (∫ x, x ∂μ) =
        W⁻¹.toEuclideanLin (W.toEuclideanLin (∫ x, x ∂μ)) := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [h0, map_zero, Matrix.nonsing_inv_mul _ (isUnit_det_zcaCorrWhiten_of_posDef hS),
      Matrix.toLpLin_one, LinearMap.id_apply] at hmul
    exact hmul
  have hex : ∃ i : ι, 0 < (W.toEuclideanLin (∫ x, x ∂μ)) i := by
    by_contra hall
    push Not at hall
    apply hWm_ne
    ext i
    exact le_antisymm (hall i) (hm_nn i)
  have hden_pos : 0 < ∑ i : ι, |(W.toEuclideanLin (∫ x, x ∂μ)) i| := by
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀.ne'⟩
  have hden : ∑ i : ι, |(W.toEuclideanLin (∫ x, x ∂μ)) i| ≤
      ∑ i : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + c)))).toEuclideanLin
        (∫ x, x ∂(μ.map (· + c)))) i| := by
    rw [covMatrix_map_add_const hμ c, integral_map_add_const hint c, map_add]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.add_apply, abs_of_nonneg (hm_nn i), abs_of_nonneg (add_nonneg (hm_nn i) (hc_nn i))]
    linarith [hc_nn i]
  rw [multivariateGiniOne_def, multivariateGiniOne_def,
    integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_prod_abs_zcaCorrWhiten_sub (memLp_two_map_add_const hμ c) i),
    integral_finsetSum Finset.univ (fun i _ ↦ integrable_prod_abs_zcaCorrWhiten_sub hμ i)]
  simp_rw [integral_prod_abs_zcaCorrWhiten_sub_map_add_const hμ c]
  exact div_le_div_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (mul_pos two_pos hden_pos) (mul_le_mul_of_nonneg_left hden zero_le_two)

/-- **Repaired Rising Tide theorem under entrywise non-negative `P^{-1/2}`**: for a non-negative
distribution with non-zero mean, positive-definite covariance, and entrywise non-negative
`P^{-1/2}`, shifting by any non-negative vector `c` does not increase `G_1`. -/
theorem multivariateGiniOne_map_add_const_le_of_posDefInvSqrt_nonneg
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef) (hnn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i) (hmean : ∫ x, x ∂μ ≠ 0)
    (hP : ∀ i j, 0 ≤ Matrix.posDefInvSqrt (Matrix.covToCorr (TauCeti.covMatrix μ)) i j)
    {c : EuclideanSpace ℝ ι} (hc : ∀ i, 0 ≤ c i) :
    multivariateGiniOne (μ.map (· + c)) ≤ multivariateGiniOne μ := by
  have hint : Integrable id μ := hμ.integrable one_le_two
  have hm_vec : ∀ i : ι, 0 ≤ (∫ x, x ∂μ) i := fun i ↦ by
    have hproj : (∫ x, x ∂μ) i = ∫ x, x i ∂μ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
    rw [hproj]
    exact integral_nonneg_of_ae (hnn.mono fun x hx ↦ hx i)
  have hW_nn : ∀ i j, 0 ≤ Matrix.zcaCorrWhiten (TauCeti.covMatrix μ) i j :=
    (PosDef.zcaCorrWhiten_nonneg_iff hS).mpr hP
  have hmap_nn : ∀ v : EuclideanSpace ℝ ι, (∀ i, 0 ≤ v i) →
      ∀ i, 0 ≤ ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin v) i := fun v hv i ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW_nn i j) (hv j)
  exact multivariateGiniOne_map_add_const_le_of_zcaCorrWhiten_nonneg hμ hS hmean c
    (hmap_nn _ hm_vec) (hmap_nn c hc)

/-- **Repaired Rising Tide theorem under non-positive off-diagonal correlations**: covers all
positive-definite covariance matrices with `covToCorr (covMatrix μ) i j ≤ 0` (`i ≠ j`), including
diagonal and identity covariances. -/
theorem multivariateGiniOne_map_add_const_le_of_covToCorr_offDiag_nonpos
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef) (hnn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i) (hmean : ∫ x, x ∂μ ≠ 0)
    (hoff : ∀ i j, i ≠ j → Matrix.covToCorr (TauCeti.covMatrix μ) i j ≤ 0)
    {c : EuclideanSpace ℝ ι} (hc : ∀ i, 0 ≤ c i) :
    multivariateGiniOne (μ.map (· + c)) ≤ multivariateGiniOne μ :=
  multivariateGiniOne_map_add_const_le_of_posDefInvSqrt_nonneg hμ hS hnn hmean
    (posDefInvSqrt_nonneg_of_nonpos_offDiag hS.posDef_covToCorr hS.covToCorr_apply_same hoff) hc

end ScaleInvarianceAndRisingTide

/-! #### 2.1 Four-dimensional strictly positive Rising Tide counterexample -/

section RisingTideCounterexample

/-- Symmetric rational matrix `A = P^{1/2}` on `Fin 4` with `(a, b, c, d) = (13/19, 8/19, 17/19,
2/19)`. -/
noncomputable def risingTideSqrtMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![13 / 19, 8 / 19, 8 / 19, 8 / 19],
              ![8 / 19, 17 / 19, 2 / 19, 2 / 19],
              ![8 / 19, 2 / 19, 17 / 19, 2 / 19],
              ![8 / 19, 2 / 19, 2 / 19, 17 / 19]]

/-- Rational $4 \times 4$ positive-definite correlation matrix `P = risingTideSqrtMatrix ^ 2` with
diagonal `1`, `P 0 j = 272 / 361` (`j ≠ 0`), and `P i j = 136 / 361` (`1 ≤ i ≠ j ≤ 3`). -/
noncomputable def risingTideCorrMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 272 / 361, 272 / 361, 272 / 361],
              ![272 / 361, 1, 136 / 361, 136 / 361],
              ![272 / 361, 136 / 361, 1, 136 / 361],
              ![272 / 361, 136 / 361, 136 / 361, 1]]

/-- Exact rational inverse square root `R = P^{-1/2}` of `risingTideCorrMatrix`. -/
noncomputable def risingTideInvSqrtMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![133 / 27, -152 / 81, -152 / 81, -152 / 81],
              ![-152 / 81, 2261 / 1215, 722 / 1215, 722 / 1215],
              ![-152 / 81, 722 / 1215, 2261 / 1215, 722 / 1215],
              ![-152 / 81, 722 / 1215, 722 / 1215, 2261 / 1215]]

private lemma risingTideSqrtMatrix_isHermitian : risingTideSqrtMatrix.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [risingTideSqrtMatrix]

private lemma risingTideSqrtMatrix_posDef : risingTideSqrtMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos risingTideSqrtMatrix_isHermitian fun x hx ↦ ?_
  have hsum :
      star x ⬝ᵥ risingTideSqrtMatrix.mulVec x =
        (13 / 19 : ℝ) * (x 0 + (8 / 13 : ℝ) * (x 1 + x 2 + x 3)) ^ 2 +
        (38 / 247 : ℝ) * ((x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2 + (x 3 - x 1) ^ 2) +
        (81 / 247 : ℝ) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_four, risingTideSqrtMatrix]
    ring
  rw [hsum]
  have h1 : 0 ≤ (13 / 19 : ℝ) * (x 0 + (8 / 13 : ℝ) * (x 1 + x 2 + x 3)) ^ 2 := by positivity
  have h2 : 0 ≤ (38 / 247 : ℝ) * ((x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2 + (x 3 - x 1) ^ 2) := by
    positivity
  have h3 : 0 ≤ (81 / 247 : ℝ) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by positivity
  refine lt_of_le_of_ne (by linarith) fun h0 ↦ hx ?_
  have hz1 : (13 / 19 : ℝ) * (x 0 + (8 / 13 : ℝ) * (x 1 + x 2 + x 3)) ^ 2 = 0 := by linarith
  have hz3 : (81 / 247 : ℝ) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) = 0 := by linarith
  have hx1 : x 1 = 0 := by nlinarith
  have hx2 : x 2 = 0 := by nlinarith
  have hx3 : x 3 = 0 := by nlinarith
  have hx0 : x 0 = 0 := by nlinarith
  ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3]

private lemma risingTideSqrtMatrix_mul_self :
    risingTideSqrtMatrix * risingTideSqrtMatrix = risingTideCorrMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, risingTideSqrtMatrix, risingTideCorrMatrix]

private lemma risingTideSqrtMatrix_mul_invSqrt :
    risingTideSqrtMatrix * risingTideInvSqrtMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, risingTideSqrtMatrix, risingTideInvSqrtMatrix,
      Matrix.one_apply]

/-- `risingTideCorrMatrix` is positive definite. -/
theorem posDef_risingTideCorrMatrix : risingTideCorrMatrix.PosDef := by
  have hherm : risingTideCorrMatrix.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [risingTideCorrMatrix]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hy : risingTideSqrtMatrix.mulVec x ≠ 0 := fun h0 ↦ hx <|
    (Matrix.mulVec_injective_iff_isUnit.mpr risingTideSqrtMatrix_posDef.isUnit)
      (h0.trans (Matrix.mulVec_zero _).symm)
  have hquad : star x ⬝ᵥ risingTideCorrMatrix.mulVec x =
      star (risingTideSqrtMatrix.mulVec x) ⬝ᵥ risingTideSqrtMatrix.mulVec x := by
    rw [← risingTideSqrtMatrix_mul_self, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have htr : x ᵥ* risingTideSqrtMatrix = risingTideSqrtMatrix.mulVec x := by
      rw [← Matrix.mulVec_transpose,
        show risingTideSqrtMatrixᵀ = risingTideSqrtMatrix from risingTideSqrtMatrix_isHermitian]
    simp [star_trivial, htr]
  rw [hquad]
  exact Finset.sum_pos' (fun i _ ↦ by simp [star_trivial, mul_self_nonneg])
    (by
      rcases Function.ne_iff.mp hy with ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, by simp [star_trivial, mul_self_pos.mpr hi]⟩)

/-- Canonical positive-definite inverse square root of `risingTideCorrMatrix` equals
`risingTideInvSqrtMatrix`. -/
theorem posDefInvSqrt_risingTideCorrMatrix :
    Matrix.posDefInvSqrt risingTideCorrMatrix = risingTideInvSqrtMatrix := by
  have hsqrt : Matrix.covSqrt risingTideCorrMatrix = risingTideSqrtMatrix :=
    ((posDef_risingTideCorrMatrix.posSemidef.eq_covSqrt_iff (B := risingTideSqrtMatrix)
      risingTideSqrtMatrix_posDef.posSemidef).mpr risingTideSqrtMatrix_mul_self).symm
  rw [Matrix.posDefInvSqrt_def, hsqrt]
  exact Matrix.inv_eq_right_inv risingTideSqrtMatrix_mul_invSqrt

/-- Eight-point uniform Borel probability measure `risingTideCounterLaw` on `ℝ⁴`, supported at
`m ± risingTideSqrtMatrix e_k` (`k ∈ Fin 4`) around `m = risingTideSqrtMatrix (8, 5, 5, 5)^T`. -/
noncomputable def risingTideCounterLaw : Measure (EuclideanSpace ℝ (Fin 4)) :=
  ∑ k : Fin 4,
    (ENNReal.ofReal (1 / 8) • Measure.dirac
        (WithLp.toLp 2 (fun i : Fin 4 ↦
          (risingTideSqrtMatrix.mulVec ![8, 5, 5, 5]) i + risingTideSqrtMatrix i k)) +
     ENNReal.ofReal (1 / 8) • Measure.dirac
        (WithLp.toLp 2 (fun i : Fin 4 ↦
          (risingTideSqrtMatrix.mulVec ![8, 5, 5, 5]) i - risingTideSqrtMatrix i k)))

/-- Strictly positive shift vector `c = (1, 1/100, 1/100, 1/100)^T ∈ (0, ∞)^4`. -/
noncomputable def risingTideShiftVec : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 1 / 100, 1 / 100, 1 / 100]

/-- Positive support point `m + risingTideSqrtMatrix e_k` of `risingTideCounterLaw`. -/
noncomputable def risingTidePtPlus (k : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦
    (risingTideSqrtMatrix.mulVec ![8, 5, 5, 5]) i + risingTideSqrtMatrix i k

/-- Negative support point `m - risingTideSqrtMatrix e_k` of `risingTideCounterLaw`. -/
noncomputable def risingTidePtMinus (k : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦
    (risingTideSqrtMatrix.mulVec ![8, 5, 5, 5]) i - risingTideSqrtMatrix i k

private lemma risingTideCounterLaw_eq :
    risingTideCounterLaw =
      ∑ k : Fin 4,
        (ENNReal.ofReal (1 / 8) • Measure.dirac (risingTidePtPlus k) +
         ENNReal.ofReal (1 / 8) • Measure.dirac (risingTidePtMinus k)) := rfl

private lemma risingTideCounterLaw_univ : risingTideCounterLaw Set.univ = 1 := by
  have hsum : ∀ s : Finset (Fin 4),
      (∑ k ∈ s,
        (ENNReal.ofReal (1 / 8) • Measure.dirac (risingTidePtPlus k) +
         ENNReal.ofReal (1 / 8) • Measure.dirac (risingTidePtMinus k))) Set.univ =
      ∑ k ∈ s, (ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
      simp
  rw [risingTideCounterLaw_eq]
  change (∑ k ∈ Finset.univ,
    (ENNReal.ofReal (1 / 8) • Measure.dirac (risingTidePtPlus k) +
     ENNReal.ofReal (1 / 8) • Measure.dirac (risingTidePtMinus k))) Set.univ = 1
  rw [hsum, Fin.sum_univ_four,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma isFiniteMeasure_risingTideCounterLaw : IsFiniteMeasure risingTideCounterLaw :=
  ⟨by rw [risingTideCounterLaw_univ]; exact ENNReal.one_lt_top⟩

/-- `risingTideCounterLaw` is a Borel probability measure on `ℝ⁴`. -/
instance isProbabilityMeasure_risingTideCounterLaw :
    IsProbabilityMeasure risingTideCounterLaw :=
  ⟨risingTideCounterLaw_univ⟩

/-- Every normed-group-valued function is integrable under `risingTideCounterLaw`. -/
theorem integrable_risingTideCounterLaw {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin 4) → E) : Integrable f risingTideCounterLaw := by
  rw [risingTideCounterLaw_eq]
  refine integrable_finsetSum_measure.mpr fun k _ ↦ ?_
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- `risingTideCounterLaw` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_id_risingTideCounterLaw : MemLp id 2 risingTideCounterLaw :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (integrable_risingTideCounterLaw fun x ↦ ‖x‖ ^ 2)

/-- Closed-form Bochner integral under `risingTideCounterLaw`. -/
theorem integral_risingTideCounterLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : EuclideanSpace ℝ (Fin 4) → E) :
    ∫ x, f x ∂risingTideCounterLaw =
      ∑ k : Fin 4, ((1 / 8 : ℝ) • f (risingTidePtPlus k) +
        (1 / 8 : ℝ) • f (risingTidePtMinus k)) := by
  rw [risingTideCounterLaw_eq, integral_finsetSum_measure fun k _ ↦
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num)]

private lemma ae_finset_sum_measure' {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (μ : α → Measure β) {p : β → Prop} :
    (∀ᵐ x ∂(∑ k ∈ s, μ k), p x) ↔ ∀ k ∈ s, ∀ᵐ x ∂μ k, p x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, ae_add_measure_iff, ih]

/-- Almost-sure strict positivity `0 < x i` (`∀ i : Fin 4`) under `risingTideCounterLaw`. -/
theorem ae_pos_risingTideCounterLaw :
    ∀ᵐ x ∂risingTideCounterLaw, ∀ i : Fin 4, 0 < x i := by
  rw [risingTideCounterLaw_eq]
  refine (ae_finset_sum_measure' Finset.univ _).mpr fun k _ ↦ ?_
  simp only [ae_add_measure_iff, ae_ofReal_smul_dirac_iff' (by norm_num : (0 : ℝ) < 1 / 8)]
  fin_cases k <;>
    exact ⟨fun i ↦ by fin_cases i <;>
        (simp only [risingTidePtPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          risingTideSqrtMatrix, Matrix.of_apply]; norm_num),
      fun i ↦ by fin_cases i <;>
        (simp only [risingTidePtMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          risingTideSqrtMatrix, Matrix.of_apply]; norm_num)⟩

/-- Exact mean of `risingTideCounterLaw`: `risingTideSqrtMatrix (8, 5, 5, 5)^T`. -/
@[simp, grind =]
theorem integral_id_risingTideCounterLaw :
    ∫ x, x ∂risingTideCounterLaw =
      WithLp.toLp 2 (risingTideSqrtMatrix.mulVec ![8, 5, 5, 5]) := by
  rw [integral_risingTideCounterLaw]
  ext i
  fin_cases i <;>
    (simp only [Fin.sum_univ_four, risingTidePtPlus, risingTidePtMinus, Matrix.mulVec, dotProduct,
      risingTideSqrtMatrix, Matrix.of_apply]; norm_num)

/-- Exact covariance matrix of `risingTideCounterLaw`: `(1 / 4) • risingTideCorrMatrix`. -/
@[simp, grind =]
theorem covMatrix_risingTideCounterLaw :
    TauCeti.covMatrix risingTideCounterLaw = (1 / 4 : ℝ) • risingTideCorrMatrix := by
  ext i j
  rw [TauCeti.covMatrix_apply, covariance, integral_risingTideCounterLaw,
    integral_risingTideCounterLaw, integral_risingTideCounterLaw]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_four, risingTidePtPlus, risingTidePtMinus, Matrix.mulVec, dotProduct,
      risingTideSqrtMatrix, risingTideCorrMatrix, Matrix.of_apply, smul_eq_mul]; norm_num)

/-- `covMatrix risingTideCounterLaw` is positive definite. -/
theorem posDef_covMatrix_risingTideCounterLaw :
    (TauCeti.covMatrix risingTideCounterLaw).PosDef := by
  rw [covMatrix_risingTideCounterLaw]
  exact posDef_risingTideCorrMatrix.smul (by norm_num)

/-- Canonical ZCA-cor whitening matrix of `risingTideCounterLaw`: `2 • risingTideInvSqrtMatrix`. -/
theorem zcaCorrWhiten_covMatrix_risingTideCounterLaw :
    Matrix.zcaCorrWhiten (TauCeti.covMatrix risingTideCounterLaw) =
      (2 : ℝ) • risingTideInvSqrtMatrix := by
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [covMatrix_risingTideCounterLaw, Matrix.zcaCorrWhiten_def]
  have hvar : Matrix.varDiagInvSqrt ((1 / 4 : ℝ) • risingTideCorrMatrix) =
      (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [Matrix.varDiagInvSqrt_def]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [risingTideCorrMatrix, hsqrt4]
  have hcorr : Matrix.covToCorr ((1 / 4 : ℝ) • risingTideCorrMatrix) = risingTideCorrMatrix := by
    rw [Matrix.covToCorr_def, hvar]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, risingTideCorrMatrix]
  rw [hcorr, posDefInvSqrt_risingTideCorrMatrix, hvar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, risingTideInvSqrtMatrix]

/-- **Refutation of the unguarded Rising Tide inequality**:
`risingTideCounterLaw` is supported strictly in `(0, ∞)^4`, has positive-definite covariance
`(1 / 4) • risingTideCorrMatrix` with unit-diagonal correlation `risingTideCorrMatrix`, and has
strictly positive whitened mean `(16, 10, 10, 10)^T`, yet shifting by the strictly positive vector
`risingTideShiftVec = (1, 1/100, 1/100, 1/100)^T` strictly increases `G_1`. -/
theorem risingTide_counterexample :
    (∀ᵐ x ∂risingTideCounterLaw, ∀ i : Fin 4, 0 < x i) ∧
    (TauCeti.covMatrix risingTideCounterLaw).PosDef ∧
    (∀ i : Fin 4, 0 < risingTideShiftVec i) ∧
    (∀ i : Fin 4,
      0 < ((Matrix.zcaCorrWhiten (TauCeti.covMatrix risingTideCounterLaw)).toEuclideanLin
        (∫ x, x ∂risingTideCounterLaw)) i) ∧
    0 < multivariateGiniOne risingTideCounterLaw ∧
    multivariateGiniOne risingTideCounterLaw <
      multivariateGiniOne (risingTideCounterLaw.map (· + risingTideShiftVec)) := by
  have hlp := memLp_two_id_risingTideCounterLaw
  have hint : Integrable id risingTideCounterLaw := hlp.integrable one_le_two
  have hS := posDef_covMatrix_risingTideCounterLaw
  have hnum_pos : 0 < ∫ xy, ∑ i : Fin 4,
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix risingTideCounterLaw)).toEuclideanLin
        (xy.1 - xy.2)) i| ∂(risingTideCounterLaw.prod risingTideCounterLaw) :=
    integral_prod_sum_abs_zcaCorrWhiten_sub_pos hlp hS
  have hm_star : ∀ i : Fin 4,
      ((Matrix.zcaCorrWhiten (TauCeti.covMatrix risingTideCounterLaw)).toEuclideanLin
        (∫ x, x ∂risingTideCounterLaw)) i = ![16, 10, 10, 10] i := fun i ↦ by
    rw [zcaCorrWhiten_covMatrix_risingTideCounterLaw, integral_id_risingTideCounterLaw]
    fin_cases i <;>
      norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        risingTideInvSqrtMatrix, risingTideSqrtMatrix]
  have hmc_star : ∀ i : Fin 4,
      ((Matrix.zcaCorrWhiten (TauCeti.covMatrix
        (risingTideCounterLaw.map (· + risingTideShiftVec)))).toEuclideanLin
          (∫ x, x ∂(risingTideCounterLaw.map (· + risingTideShiftVec)))) i =
      ![16 + 6574 / 675, 10 - 14953 / 4050, 10 - 14953 / 4050, 10 - 14953 / 4050] i := fun i ↦ by
    rw [covMatrix_map_add_const hlp risingTideShiftVec,
      integral_map_add_const hint risingTideShiftVec, map_add, PiLp.add_apply, hm_star i,
      zcaCorrWhiten_covMatrix_risingTideCounterLaw]
    fin_cases i <;>
      norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        risingTideInvSqrtMatrix, risingTideShiftVec]
  have hden1 : ∑ i : Fin 4,
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix risingTideCounterLaw)).toEuclideanLin
        (∫ x, x ∂risingTideCounterLaw)) i| = 46 := by
    calc ∑ i : Fin 4,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix risingTideCounterLaw)).toEuclideanLin
            (∫ x, x ∂risingTideCounterLaw)) i|
      _ = ∑ i : Fin 4, |(![16, 10, 10, 10] : Fin 4 → ℝ) i| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hm_star i]
      _ = 46 := by norm_num [Fin.sum_univ_four]
  have hden2 : ∑ i : Fin 4,
      |((Matrix.zcaCorrWhiten (TauCeti.covMatrix
        (risingTideCounterLaw.map (· + risingTideShiftVec)))).toEuclideanLin
          (∫ x, x ∂(risingTideCounterLaw.map (· + risingTideShiftVec)))) i| =
      46 - 361 / 270 := by
    calc ∑ i : Fin 4,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix
            (risingTideCounterLaw.map (· + risingTideShiftVec)))).toEuclideanLin
              (∫ x, x ∂(risingTideCounterLaw.map (· + risingTideShiftVec)))) i|
      _ = ∑ i : Fin 4,
          |(![16 + 6574 / 675, 10 - 14953 / 4050, 10 - 14953 / 4050,
              10 - 14953 / 4050] : Fin 4 → ℝ) i| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hmc_star i]
      _ = 46 - 361 / 270 := by norm_num [Fin.sum_univ_four]
  refine ⟨ae_pos_risingTideCounterLaw, hS,
    fun i ↦ by fin_cases i <;> norm_num [risingTideShiftVec],
    fun i ↦ by rw [hm_star i]; fin_cases i <;> norm_num, ?_, ?_⟩
  · rw [multivariateGiniOne_def, hden1]
    exact div_pos hnum_pos (by norm_num)
  · rw [multivariateGiniOne_def, multivariateGiniOne_def,
      integral_finsetSum Finset.univ
        (fun i _ ↦ integrable_prod_abs_zcaCorrWhiten_sub
          (memLp_two_map_add_const hlp risingTideShiftVec) i),
      integral_finsetSum Finset.univ (fun i _ ↦ integrable_prod_abs_zcaCorrWhiten_sub hlp i)]
    rw [integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_prod_abs_zcaCorrWhiten_sub hlp i)] at hnum_pos
    simp_rw [integral_prod_abs_zcaCorrWhiten_sub_map_add_const hlp risingTideShiftVec]
    rw [hden1, hden2]
    exact div_lt_div_of_pos_left hnum_pos (by norm_num) (by norm_num)

end RisingTideCounterexample

/-! ### 3. Asymptotic single-coordinate dominance -/

section AsymptoticDominance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Finite-sample single-coordinate dominance bound**:
if `(W_μ^{ZCA} m)_{i₀} ≠ 0`,
then `|G_1(μ) - G(X_{i₀}^*)|` is bounded by the remaining coordinates' expected pairwise spread and
whitened mean weights divided by `‖W_μ^{ZCA} m‖₁`. -/
theorem abs_multivariateGiniOne_sub_univariateGini_le
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {i₀ : ι}
    (hm₀ : ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i₀ ≠ 0) :
    |multivariateGiniOne μ - univariateGini (whitenedComponentLaw μ i₀)| ≤
      ((∑ i ∈ Finset.univ.erase i₀,
          (1 / 2 : ℝ) *
            ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
              ∂(μ.prod μ)) +
        (∑ i ∈ Finset.univ.erase i₀,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i|) *
          univariateGini (whitenedComponentLaw μ i₀)) /
      (∑ i : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)) i|) := by
  let mStar := (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (∫ x, x ∂μ)
  let N : ι → ℝ := fun i ↦ (1 / 2 : ℝ) *
    ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (xy.1 - xy.2)) i|
      ∂(μ.prod μ)
  let D : ℝ := ∑ i : ι, |mStar i|
  let G₀ : ℝ := univariateGini (whitenedComponentLaw μ i₀)
  have hm₀_pos : 0 < |mStar i₀| := abs_pos.mpr hm₀
  have hD_pos : 0 < D :=
    Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, hm₀_pos⟩
  have hN_nonneg : ∀ i, 0 ≤ N i := fun i ↦
    mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hG₀_eq : |mStar i₀| * G₀ = N i₀ := by
    rw [show G₀ = univariateGini (whitenedComponentLaw μ i₀) from rfl, univariateGini_def,
      integral_prod_abs_sub_whitenedComponentLaw i₀, integral_id_whitenedComponentLaw hμ i₀]
    dsimp only [N, mStar]
    have h2 : 2 * |mStar i₀| ≠ 0 := mul_ne_zero two_ne_zero hm₀_pos.ne'
    calc |mStar i₀| * ((∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin
          (xy.1 - xy.2)) i₀| ∂(μ.prod μ)) / (2 * |mStar i₀|))
      _ = (1 / 2 : ℝ) * ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin
          (xy.1 - xy.2)) i₀| ∂(μ.prod μ) := by field_simp [h2]
  have hG₁_eq : multivariateGiniOne μ = (∑ i : ι, N i) / D := by
    rw [multivariateGiniOne_def,
      integral_finsetSum Finset.univ fun i _ ↦ integrable_prod_abs_zcaCorrWhiten_sub hμ i]
    dsimp only [N, D, mStar]
    rw [← Finset.mul_sum]
    ring
  have hnum_split : ∑ i : ι, N i = N i₀ + ∑ i ∈ Finset.univ.erase i₀, N i :=
    (Finset.add_sum_erase Finset.univ N (Finset.mem_univ i₀)).symm
  have hden_split : D = |mStar i₀| + ∑ i ∈ Finset.univ.erase i₀, |mStar i| :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ |mStar i|) (Finset.mem_univ i₀)).symm
  have hdiff : multivariateGiniOne μ - G₀ =
      ((∑ i ∈ Finset.univ.erase i₀, N i) - (∑ i ∈ Finset.univ.erase i₀, |mStar i|) * G₀) / D := by
    rw [hG₁_eq, div_sub' hD_pos.ne', hnum_split, hden_split, ← hG₀_eq]
    congr 1; ring
  rw [hdiff, abs_div, abs_of_pos hD_pos]
  refine div_le_div_of_nonneg_right ?_ hD_pos.le
  calc |(∑ i ∈ Finset.univ.erase i₀, N i) - (∑ i ∈ Finset.univ.erase i₀, |mStar i|) * G₀|
    _ ≤ |∑ i ∈ Finset.univ.erase i₀, N i| + |(∑ i ∈ Finset.univ.erase i₀, |mStar i|) * G₀| :=
        abs_sub _ _
    _ = (∑ i ∈ Finset.univ.erase i₀, N i) + (∑ i ∈ Finset.univ.erase i₀, |mStar i|) * G₀ := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hN_nonneg i),
          abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (univariateGini_nonneg _))]

/-- **Corollary 1 Point 4 (Asymptotic Single-Coordinate Dominance)**: shifting
`μ` along `t • v` where `W_μ^{ZCA} v = e_{i₀}` sends `|(W_{μ_t}^{ZCA} m_t)_{i₀}| → ∞` while
keeping all other whitened coordinates and spreads fixed, yielding
`G_1(μ.map (· + t • v)) - G((W_{μ_t}^{ZCA} X_t)_{i₀}) → 0` as `t → ∞`. -/
theorem tendsto_multivariateGiniOne_sub_univariateGini_add_smul
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef) (i₀ : ι) :
    ∃ v : EuclideanSpace ℝ ι,
      ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin v =
        EuclideanSpace.single i₀ (1 : ℝ)) ∧
      Tendsto (fun t : ℝ ↦
        multivariateGiniOne (μ.map (· + t • v)) -
          univariateGini (whitenedComponentLaw (μ.map (· + t • v)) i₀))
        atTop (𝓝 0) := by
  let W := Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)
  let v : EuclideanSpace ℝ ι := W⁻¹.toEuclideanLin (EuclideanSpace.single i₀ (1 : ℝ))
  have hv : W.toEuclideanLin v = EuclideanSpace.single i₀ (1 : ℝ) := by
    have hmul : (W * W⁻¹).toEuclideanLin (EuclideanSpace.single i₀ (1 : ℝ)) =
        W.toEuclideanLin v := by
      simp [v, Matrix.toLpLin_apply]
    rw [← hmul, Matrix.mul_nonsing_inv _ (isUnit_det_zcaCorrWhiten_of_posDef hS),
      Matrix.toLpLin_one, LinearMap.id_apply]
  refine ⟨v, hv, ?_⟩
  have hint : Integrable id μ := hμ.integrable one_le_two
  let mStar := W.toEuclideanLin (∫ x, x ∂μ)
  let C_spread : ℝ := ∑ i ∈ Finset.univ.erase i₀,
    (1 / 2 : ℝ) * ∫ xy, |(W.toEuclideanLin (xy.1 - xy.2)) i| ∂(μ.prod μ)
  let C_mean : ℝ := ∑ i ∈ Finset.univ.erase i₀, |mStar i|
  let N₀ : ℝ := (1 / 2 : ℝ) * ∫ xy, |(W.toEuclideanLin (xy.1 - xy.2)) i₀| ∂(μ.prod μ)
  have hN₀_nonneg : 0 ≤ N₀ := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hC_spread_nonneg : 0 ≤ C_spread :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hC_mean_nonneg : 0 ≤ C_mean := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hev : ∀ᶠ t : ℝ in atTop,
      |multivariateGiniOne (μ.map (· + t • v)) -
        univariateGini (whitenedComponentLaw (μ.map (· + t • v)) i₀)| ≤
      (C_spread + C_mean) / (t - |mStar i₀|) := by
    filter_upwards [eventually_gt_atTop (|mStar i₀| + N₀ + 1)] with t ht
    have hmt : ∀ i : ι,
        ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + t • v)))).toEuclideanLin
          (∫ x, x ∂(μ.map (· + t • v)))) i =
        mStar i + t * (if i = i₀ then 1 else 0) := fun i ↦ by
      rw [covMatrix_map_add_const hμ (t • v), integral_map_add_const hint (t • v),
        map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, hv]
      simp [mStar, W, EuclideanSpace.single, smul_eq_mul]
    have hm₀_lb : t - |mStar i₀| ≤
        |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + t • v)))).toEuclideanLin
          (∫ x, x ∂(μ.map (· + t • v)))) i₀| := by
      rw [hmt i₀]
      simp only [↓reduceIte, mul_one, add_comm]
      have htri : |t| - |mStar i₀| ≤ |t + mStar i₀| := by
        simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub t (-mStar i₀)
      rwa [abs_of_pos (by linarith [abs_nonneg (mStar i₀)])] at htri
    have hm₀_pos : 0 < t - |mStar i₀| := by linarith
    have hm₀_ne : ((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + t • v)))).toEuclideanLin
        (∫ x, x ∂(μ.map (· + t • v)))) i₀ ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le hm₀_pos hm₀_lb)
    have hG₀_le_one : univariateGini (whitenedComponentLaw (μ.map (· + t • v)) i₀) ≤ 1 := by
      rw [univariateGini_def, integral_prod_abs_sub_whitenedComponentLaw i₀,
        integral_id_whitenedComponentLaw (memLp_two_map_add_const hμ (t • v)) i₀]
      simp_rw [integral_prod_abs_zcaCorrWhiten_sub_map_add_const hμ (t • v)]
      have hnum_eq : ∫ xy, |(W.toEuclideanLin (xy.1 - xy.2)) i₀| ∂(μ.prod μ) = 2 * N₀ := by
        dsimp only [N₀]; ring
      rw [hnum_eq]
      refine (div_le_one (mul_pos two_pos (lt_of_lt_of_le hm₀_pos hm₀_lb))).mpr ?_
      linarith
    have hbound := abs_multivariateGiniOne_sub_univariateGini_le
      (memLp_two_map_add_const hμ (t • v)) hm₀_ne
    have hnum_le :
        ((∑ i ∈ Finset.univ.erase i₀,
            (1 / 2 : ℝ) * ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix
              (μ.map (· + t • v)))).toEuclideanLin (xy.1 - xy.2)) i|
              ∂((μ.map (· + t • v)).prod (μ.map (· + t • v)))) +
          (∑ i ∈ Finset.univ.erase i₀,
            |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + t • v)))).toEuclideanLin
              (∫ x, x ∂(μ.map (· + t • v)))) i|) *
            univariateGini (whitenedComponentLaw (μ.map (· + t • v)) i₀)) ≤
        C_spread + C_mean := by
      have hs1 : ∑ i ∈ Finset.univ.erase i₀,
          (1 / 2 : ℝ) * ∫ xy, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix
            (μ.map (· + t • v)))).toEuclideanLin (xy.1 - xy.2)) i|
            ∂((μ.map (· + t • v)).prod (μ.map (· + t • v))) = C_spread := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_prod_abs_zcaCorrWhiten_sub_map_add_const hμ (t • v)]
      have hs2 : ∑ i ∈ Finset.univ.erase i₀,
          |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + t • v)))).toEuclideanLin
            (∫ x, x ∂(μ.map (· + t • v)))) i| = C_mean := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hmt i, ite_eq_right (fun h ↦ absurd h (Finset.ne_of_mem_erase hi)), mul_zero,
          add_zero]
      rw [hs1, hs2]
      nlinarith [univariateGini_nonneg (whitenedComponentLaw (μ.map (· + t • v)) i₀)]
    have hden_ge : t - |mStar i₀| ≤
        ∑ i : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + t • v)))).toEuclideanLin
          (∫ x, x ∂(μ.map (· + t • v)))) i| := by
      calc t - |mStar i₀|
        _ ≤ |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + t • v)))).toEuclideanLin
              (∫ x, x ∂(μ.map (· + t • v)))) i₀| := hm₀_lb
        _ ≤ ∑ i : ι, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + t • v)))).toEuclideanLin
              (∫ x, x ∂(μ.map (· + t • v)))) i| :=
            Finset.single_le_sum (f := fun i : ι ↦
              |((Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ.map (· + t • v)))).toEuclideanLin
                (∫ x, x ∂(μ.map (· + t • v)))) i|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
    exact hbound.trans (div_le_div₀ (add_nonneg hC_spread_nonneg hC_mean_nonneg)
      hnum_le hm₀_pos hden_ge)
  have htend_rhs : Tendsto (fun t : ℝ ↦ (C_spread + C_mean) / (t - |mStar i₀|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp_rw [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hev

end AsymptoticDominance

/-! ### 4. Closed-form $G_1$ for multivariate Gaussian distributions -/

section GaussianGini

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 5**: if `X ~ N(m, S)` is a multivariate Gaussian
distribution with positive-definite covariance `S` and non-zero mean `m ≠ 0`, then its ZCA-cor
whitened law is `N(W^{ZCA-cor}(S) m, I)` with non-zero mean and
`G_1(N(m, S)) = card(ι) / (√π * ∑ i, |(W^{ZCA-cor}(S) m)_i|)`. -/
theorem multivariateGiniOne_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hm : m ≠ 0) :
    linearWhitenLaw Matrix.zcaCorrWhiten (multivariateGaussian m S) =
      multivariateGaussian ((Matrix.zcaCorrWhiten S).toEuclideanLin m) 1 ∧
    ((Matrix.zcaCorrWhiten S).toEuclideanLin m) ≠ 0 ∧
    multivariateGiniOne (multivariateGaussian m S) =
      (Fintype.card ι : ℝ) /
        (Real.sqrt Real.pi * ∑ i : ι, |((Matrix.zcaCorrWhiten S).toEuclideanLin m) i|) := by
  let μ := multivariateGaussian m S
  have hcov : TauCeti.covMatrix μ = S :=
    TauCeti.Probability.covMatrix_multivariateGaussian m hS.posSemidef
  have hmean : ∫ x, x ∂μ = m := integral_id_multivariateGaussian
  have hlp : MemLp id 2 μ := IsGaussian.memLp_two_id
  have hW : Matrix.IsWhiteningMatrix S (Matrix.zcaCorrWhiten S) :=
    hS.zcaCorrWhiten_spec.1
  have hWm_ne : (Matrix.zcaCorrWhiten S).toEuclideanLin m ≠ 0 := by
    intro h0
    apply hm
    have hmul : ((Matrix.zcaCorrWhiten S)⁻¹ * Matrix.zcaCorrWhiten S).toEuclideanLin m =
        (Matrix.zcaCorrWhiten S)⁻¹.toEuclideanLin ((Matrix.zcaCorrWhiten S).toEuclideanLin m) := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [h0, map_zero, Matrix.nonsing_inv_mul _ (isUnit_det_zcaCorrWhiten_of_posDef hS),
      Matrix.toLpLin_one, LinearMap.id_apply] at hmul
    exact hmul
  refine ⟨?_, hWm_ne, ?_⟩
  · rw [linearWhitenLaw_def, hcov]
    exact map_whiteningMatrix_multivariateGaussian m hS hW
  · have hcomp : ∀ i : ι,
        whitenedComponentLaw μ i =
          gaussianReal (((Matrix.zcaCorrWhiten S).toEuclideanLin m) i) 1 := fun i ↦ by
        have hmap_eq :
            (μ.map ⇑(Matrix.zcaCorrWhiten S).toEuclideanLin).map
              (fun x : EuclideanSpace ℝ ι ↦ x i) =
            μ.map (fun x : EuclideanSpace ℝ ι ↦ ((Matrix.zcaCorrWhiten S).toEuclideanLin x) i) :=
          Measure.map_map (measurable_euclidean_eval i)
            (Matrix.zcaCorrWhiten S).toEuclideanLin.toContinuousLinearMap.measurable
        rw [whitenedComponentLaw_eq_map, hcov, ← hmap_eq]
        exact map_eval_whitened_multivariateGaussian m hS hW i
    have hnum := integral_prod_sum_abs_zcaCorrWhiten_sub hlp
    rw [hcov] at hnum
    rw [multivariateGiniOne_def, hcov, hmean, hnum]
    simp_rw [hcomp, integral_prod_abs_sub_gaussianReal]
    simp only [NNReal.coe_one, Real.sqrt_one, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [h2, hpi]

end GaussianGini

/-! ### 5. Application: empirical market correlation matrix (`\label{sec:Examples}`, Table 2 & 3) -/

section MarketApplication

/-- Empirical $3 \times 3$ correlation matrix across MarketCap, Employees, and Revenues reported in
Table 2 (`\label{corr}`, lines 833–846). -/
noncomputable def empiricalMarketCorrMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1 / 100, 51 / 500],
              ![1 / 100, 1, 9 / 250],
              ![51 / 500, 9 / 250, 1]]

private lemma empiricalMarketCorrMatrix_isHermitian :
    empiricalMarketCorrMatrix.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [empiricalMarketCorrMatrix]

/-- The empirical $3 \times 3$ market correlation matrix in Table 2 is symmetric
and strictly positive definite. -/
theorem posDef_empiricalMarketCorrMatrix : empiricalMarketCorrMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos empiricalMarketCorrMatrix_isHermitian fun x hx ↦ ?_
  have hsum :
      star x ⬝ᵥ empiricalMarketCorrMatrix.mulVec x =
        (x 0 + (1 / 100 : ℝ) * x 1 + (51 / 500 : ℝ) * x 2) ^ 2 +
        (9999 / 10000 : ℝ) * (x 1 + (3498 / 99990 : ℝ) * x 2) ^ 2 +
        (4679325 / 4734375 : ℝ) * (x 2) ^ 2 := by
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_three, empiricalMarketCorrMatrix]
    ring
  rw [hsum]
  have h1 : 0 ≤ (x 0 + (1 / 100 : ℝ) * x 1 + (51 / 500 : ℝ) * x 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (9999 / 10000 : ℝ) * (x 1 + (3498 / 99990 : ℝ) * x 2) ^ 2 := by positivity
  have h3 : 0 ≤ (4679325 / 4734375 : ℝ) * (x 2) ^ 2 := by positivity
  refine lt_of_le_of_ne (by linarith) fun h0 ↦ hx ?_
  have hz3 : (4679325 / 4734375 : ℝ) * (x 2) ^ 2 = 0 := by linarith
  have hx2 : x 2 = 0 := by nlinarith
  have hz2 : (9999 / 10000 : ℝ) * (x 1 + (3498 / 99990 : ℝ) * x 2) ^ 2 = 0 := by linarith
  have hx1 : x 1 = 0 := by nlinarith
  have hz1 : (x 0 + (1 / 100 : ℝ) * x 1 + (51 / 500 : ℝ) * x 2) ^ 2 = 0 := by linarith
  have hx0 : x 0 = 0 := by nlinarith
  ext i; fin_cases i <;> simp [hx0, hx1, hx2]

/-- Convex combination of the global (`All`) univariate Gini indices `(0.830, 0.833, 0.835)`
weighted by the Table 3 weights `(0.335, 0.301, 0.363)` (line 886) evaluates to `0.831888`. -/
theorem empiricalAllGiniConvexComb_eq :
    (335 / 1000 : ℝ) * (830 / 1000) + (301 / 1000) * (833 / 1000) +
      (363 / 1000) * (835 / 1000) = 831888 / 1000000 := by
  norm_num

end MarketApplication

end Papers.arxiv_2409_10119
