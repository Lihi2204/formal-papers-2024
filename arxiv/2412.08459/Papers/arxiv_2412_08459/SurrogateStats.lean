module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stjepan Salatovic, Sebastian Krumscheid,
   Florian Wittemann, Luise Kärger, "Reliable Uncertainty Quantification for Fiber Orientation
   in Composite Molding Processes using Multilevel Polynomial Surrogates", arXiv:2412.08459
   (v1), https://arxiv.org/abs/2412.08459. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Density.Avikainen
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2412_08459.Defs

import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Polynomial Surrogate Moments and Local Statistical Error Bounds

Multivariate polynomial surrogate structures, continuous orthogonal projection optimality,
importance-weighted discrete least-squares unbiasedness, multilevel telescoping error
decompositions, analytical orthonormal-expansion moments, and a-posteriori surrogate error
bounds for expectations, standard deviations, cumulative distribution functions, interval
probabilities, and quantiles formalized from `arXiv:2412.08459v1` under standard Lean axioms.

## Main declarations

* `l2Norm_nonneg`, `norm_toLp_eq_l2Norm`, `l2Norm_sq_eq_integral_abs_sq`,
  `l2Norm_sq_eq_integral_sq`, `l2Norm_eq_sqrt_integral_sq`, `l2Norm_add_le`,
  `abs_l2Norm_sub_l2Norm_le`: Hilbert-space $L^2(\mu)$ norm identities and triangle bounds.
* `monomialEval_zero`, `polySurrogateEval_eq_orthoSurrogateEval`, `card_tensorProductIndexSet`,
  `norm_sub_sq_eq_orthogonalProjectionOnto_add`, `norm_sub_orthogonalProjectionOnto_sq_le`,
  `norm_sub_orthogonalProjectionOnto_le`, `integral_rnDeriv_mul_abs_sq`,
  `integral_rnDeriv_mul_abs_sq_eq_l2Norm_sq`, `integral_weightedDiscreteSeminormSq`,
  `telescoping_sum_levels`, `sub_multilevelSurrogate_eq`, `norm_sub_multilevelSurrogate_le`,
  `l2Norm_sub_multilevelSurrogate_le`: polynomial surrogate combinatorics, $L^2(\mu)$ best
  approximation, importance-sampling Monte Carlo unbiasedness, and multilevel telescoping.
* `memLp_orthoSurrogateEval`, `integral_orthoSurrogateEval`, `integral_sq_orthoSurrogateEval`,
  `l2Norm_orthoSurrogateEval_sq`, `variance_orthoSurrogateEval`, `stdDev_orthoSurrogateEval`:
  exact analytical expectation, Parseval identity, variance, and standard deviation of
  orthonormal polynomial expansions.
* `sq_abs_integral_sub_le`, `sq_abs_integral_sub_le_l2Norm_sq`, `abs_integral_sub_le_l2Norm`,
  `abs_integral_sub_le_of_l2Norm_le`, `variance_eq_l2Norm_sub_mean_sq`,
  `stdDev_eq_l2Norm_sub_mean`, `l2Norm_centered_diff_sq_eq`, `sq_abs_stdDev_sub_le`,
  `abs_stdDev_sub_le_l2Norm`, `abs_stdDev_sub_le_of_l2Norm_le`: surrogate error bounds for
  expectations and standard deviations.
* `avikainen_indicator_sup_le_eLpNorm`, `avikainen_indicator_sup_le`,
  `rvCdf_eq_integral_indicator`, `abs_rvCdf_sub_le_indicator`, `cdfSupDist_le_l2Norm`,
  `cdfSupDist_le_of_l2Norm_le`, `measureReal_Ioc_eq_rvCdf_sub`,
  `measureReal_Icc_eq_rvCdf_sub`: sublevel-indicator stability, uniform Kolmogorov CDF error
  bounds, and interval probability evaluation via the CDF.
* `convexHull_pair_eq_uIcc`, `abs_rvCdf_quantile_sub_le_cdfSupDist`,
  `exists_mem_uIcc_abs_rvCdf_sub_div_eq`, `quantile_sub_le_inv_pdf_mul_cdfSupDist`,
  `abs_rvQuantile_sub_le_of_pdf_ge`, `exists_mem_uIcc_rvQuantile_sub_le_l2Norm`,
  `exists_mem_uIcc_rvQuantile_sub_le_of_l2Norm_le`, `abs_rvQuantile_sub_le_l2Norm_of_pdf_ge`,
  `abs_rvQuantile_sub_le_of_pdf_ge_of_l2Norm_le`: quantile CDF-gap lemma, integral mean-value
  identity, general quantile stability bound, and $L^2(\mu)$ surrogate quantile bounds.

## Source correspondence

* `sec:ml_l2`, `eq:surrogate`, `eq:tensor_product`, `eq:l2_norm`, `eq:l2_best_approx`,
  `eq:semi_norm`, `eq:telescoping_sum`, `eq:ml_lsq` (`arXiv:2412.08459v1` Sec. 3.1):
  `monomialEval_zero` through `l2Norm_sub_multilevelSurrogate_le`.
* `sec:comp_stats` (`arXiv:2412.08459v1` Sec. 3.2): `memLp_orthoSurrogateEval` through
  `stdDev_orthoSurrogateEval`.
* `sec:ml_l2_error`, `eq:jensen`, `eq:cdf_err`, `eq:quantile_bound`, `sec:experiments`,
  `apx:error_bounds`, `apx:std`, `eq:std_bound`, `apx:cdf`, `lemma:avikainen`, `eq:cdf_bound`,
  `lemma:quantile`, `eq:aux_quantile_bound` (`arXiv:2412.08459v1` Sec. 3.3, 4.2, App. B):
  `sq_abs_integral_sub_le` through `abs_rvQuantile_sub_le_of_pdf_ge_of_l2Norm_le`.
-/

public section

namespace Papers.arxiv_2412_08459

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Real-Valued $L^2(\mu)$ Norm API -/

section L2NormAPI
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Nonnegativity of the real-valued $L^2(\mu)$ seminorm `l2Norm`. -/
theorem l2Norm_nonneg (f : α → ℝ) (μ : Measure α) : 0 ≤ l2Norm f μ := by
  rw [l2Norm_apply]; exact ENNReal.toReal_nonneg

/-- Norm of the `Lp ℝ 2 μ` equivalence class of `f` equals `l2Norm f μ`. -/
theorem norm_toLp_eq_l2Norm {f : α → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ = l2Norm f μ := by
  rw [l2Norm_apply, Lp.norm_toLp]

/-- Squared $L^2(\mu)$ norm of a square-integrable function equals `∫ w, |f w| ^ 2 ∂μ`. -/
theorem l2Norm_sq_eq_integral_abs_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    (l2Norm f μ) ^ 2 = ∫ w, |f w| ^ 2 ∂μ := by
  rw [← norm_toLp_eq_l2Norm hf, hf.norm_toLp_sq]; simp_rw [Real.norm_eq_abs]

/-- Squared $L^2(\mu)$ norm of a square-integrable function equals `∫ w, (f w) ^ 2 ∂μ`. -/
theorem l2Norm_sq_eq_integral_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    (l2Norm f μ) ^ 2 = ∫ w, (f w) ^ 2 ∂μ := by
  rw [l2Norm_sq_eq_integral_abs_sq hf]; simp_rw [sq_abs]

/-- Representation of `l2Norm f μ` as `(∫ w, |f w| ^ 2 ∂μ) ^ (1 / 2)` via `Real.sqrt`. -/
theorem l2Norm_eq_sqrt_integral_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    l2Norm f μ = Real.sqrt (∫ w, |f w| ^ 2 ∂μ) := by
  rw [← l2Norm_sq_eq_integral_abs_sq hf, Real.sqrt_sq (l2Norm_nonneg f μ)]

/-- Minkowski subadditivity of `l2Norm` on `MemLp · 2 μ` functions. -/
theorem l2Norm_add_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Norm (f + g) μ ≤ l2Norm f μ + l2Norm g μ := by
  rw [← norm_toLp_eq_l2Norm (hf.add hg), ← norm_toLp_eq_l2Norm hf, ← norm_toLp_eq_l2Norm hg,
    MemLp.toLp_add]
  exact norm_add_le _ _

/-- Reverse triangle inequality `|l2Norm f μ - l2Norm g μ| ≤ l2Norm (f - g) μ` on $L^2(\mu)$. -/
theorem abs_l2Norm_sub_l2Norm_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |l2Norm f μ - l2Norm g μ| ≤ l2Norm (f - g) μ := by
  rw [← norm_toLp_eq_l2Norm hf, ← norm_toLp_eq_l2Norm hg, ← norm_toLp_eq_l2Norm (hf.sub hg),
    MemLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

end L2NormAPI

/-! ### Polynomial Surrogates, Least Squares, and Multilevel Telescoping -/

/-- Evaluating the zero multi-index monomial yields `1` everywhere on `ℝ^d`. -/
theorem monomialEval_zero {d : ℕ} (w : Fin d → ℝ) :
    monomialEval (0 : Fin d → ℕ) w = 1 := by simp [monomialEval_apply]

/-- Monomial polynomial expansion is a special case of `orthoSurrogateEval`. -/
theorem polySurrogateEval_eq_orthoSurrogateEval {d : ℕ} (Λ : Finset (Fin d → ℕ))
    (q : (Fin d → ℕ) → ℝ) : polySurrogateEval Λ q = orthoSurrogateEval Λ monomialEval q := by
  ext w; rw [polySurrogateEval_apply, orthoSurrogateEval_apply]

/-- Cardinality `(m + 1) ^ d` of the `d`-dimensional tensor-product multi-index set. -/
theorem card_tensorProductIndexSet (d m : ℕ) :
    (tensorProductIndexSet d m).card = (m + 1) ^ d := by
  rw [tensorProductIndexSet_def, Fintype.card_piFinset]; simp

/-- Pythagorean decomposition for continuous $L^2(\mu)$ orthogonal projection onto `V`. -/
theorem norm_sub_sq_eq_orthogonalProjectionOnto_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (V : Submodule ℝ (Lp ℝ 2 μ)) [CompleteSpace V] (Q : Lp ℝ 2 μ) (v : V) :
    ‖Q - (v : Lp ℝ 2 μ)‖ ^ 2 = ‖Q - (V.orthogonalProjectionOnto Q : Lp ℝ 2 μ)‖ ^ 2 +
      ‖(V.orthogonalProjectionOnto Q : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)‖ ^ 2 := by
  have horth : ⟪Q - V.starProjection Q, V.starProjection Q - (v : Lp ℝ 2 μ)⟫_ℝ = 0 :=
    V.starProjection_inner_eq_zero Q _ (V.sub_mem (V.starProjection_apply_mem Q) v.2)
  have hsplit : Q - (v : Lp ℝ 2 μ) =
      (Q - V.starProjection Q) + (V.starProjection Q - (v : Lp ℝ 2 μ)) := by abel
  rw [V.coe_orthogonalProjectionOnto_apply, hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Continuous $L^2(\mu)$ best-approximation optimality of orthogonal projection in squared norm.
-/
theorem norm_sub_orthogonalProjectionOnto_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (V : Submodule ℝ (Lp ℝ 2 μ)) [CompleteSpace V] (Q : Lp ℝ 2 μ) (v : V) :
    ‖Q - (V.orthogonalProjectionOnto Q : Lp ℝ 2 μ)‖ ^ 2 ≤ ‖Q - (v : Lp ℝ 2 μ)‖ ^ 2 := by
  rw [norm_sub_sq_eq_orthogonalProjectionOnto_add V Q v]
  linarith [sq_nonneg ‖(V.orthogonalProjectionOnto Q : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)‖]

/-- Continuous $L^2(\mu)$ best-approximation optimality of orthogonal projection in norm. -/
theorem norm_sub_orthogonalProjectionOnto_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (V : Submodule ℝ (Lp ℝ 2 μ)) [CompleteSpace V] (Q : Lp ℝ 2 μ) (v : V) :
    ‖Q - (V.orthogonalProjectionOnto Q : Lp ℝ 2 μ)‖ ≤ ‖Q - (v : Lp ℝ 2 μ)‖ := by
  nlinarith [norm_sub_orthogonalProjectionOnto_sq_le V Q v,
    norm_nonneg (Q - (V.orthogonalProjectionOnto Q : Lp ℝ 2 μ)),
    norm_nonneg (Q - (v : Lp ℝ 2 μ))]

/-- Single-draw importance-sampling Radon-Nikodym change of measure for squared error. -/
theorem integral_rnDeriv_mul_abs_sq {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) (f : Ω → ℝ) :
    ∫ w, (μ.rnDeriv ν w).toReal * |f w| ^ 2 ∂ν = ∫ w, |f w| ^ 2 ∂μ := by
  simpa only [smul_eq_mul] using integral_rnDeriv_smul hμν (f := fun w ↦ |f w| ^ 2)

/-- Single-draw importance-weighted squared magnitude is unbiased for `l2Norm f μ ^ 2`. -/
theorem integral_rnDeriv_mul_abs_sq_eq_l2Norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ w, (μ.rnDeriv ν w).toReal * |f w| ^ 2 ∂ν = (l2Norm f μ) ^ 2 := by
  rw [integral_rnDeriv_mul_abs_sq hμν f, l2Norm_sq_eq_integral_abs_sq hf]

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun w ↦ ∑ i ∈ s, f i w) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ w, (∑ i ∈ s, f i w) ∂μ = ∑ i ∈ s, ∫ w, f i w ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ht : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hf a (Finset.mem_insert_self a t)) (integrable_finset_sum_fun t ht), ih ht]

/-- Unbiasedness of the `N`-sample importance-weighted discrete squared seminorm under the
product sampling distribution `Measure.pi (fun _ : Fin N ↦ ν)`. -/
theorem integral_weightedDiscreteSeminormSq {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [SigmaFinite μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) {N : ℕ} (hN : 1 ≤ N)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ sample, weightedDiscreteSeminormSq μ ν sample f ∂(Measure.pi fun _ : Fin N ↦ ν) =
      (l2Norm f μ) ^ 2 := by
  let g : Ω → ℝ := fun w ↦ (μ.rnDeriv ν w).toReal * |f w| ^ 2
  have hg_int_μ : Integrable (fun w ↦ |f w| ^ 2) μ := by
    simpa only [sq_abs] using hf.integrable_sq
  have hg_int_ν : Integrable g ν := by
    rw [← Measure.withDensity_rnDeriv_eq μ ν hμν, integrable_withDensity_iff_integrable_smul'
      (μ.measurable_rnDeriv ν) (Measure.rnDeriv_lt_top μ ν)] at hg_int_μ
    simpa only [g, smul_eq_mul] using hg_int_μ
  have hcoord_int : ∀ i : Fin N,
      Integrable (fun sample : Fin N → Ω ↦ g (sample i)) (Measure.pi fun _ : Fin N ↦ ν) :=
    fun i ↦ ((memLp_one_iff_integrable.mpr hg_int_ν).comp_measurePreserving
      (measurePreserving_eval _ i)).integrable le_rfl
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [weightedDiscreteSeminormSq_apply]
  rw [integral_const_mul, integral_finset_sum_fun Finset.univ fun i _ ↦ hcoord_int i]
  have hcoord_eq : ∀ i : Fin N,
      ∫ sample : Fin N → Ω, g (sample i) ∂(Measure.pi fun _ : Fin N ↦ ν) = (l2Norm f μ) ^ 2 :=
    fun _ ↦ (integral_comp_eval hg_int_ν.aestronglyMeasurable).trans
      (integral_rnDeriv_mul_abs_sq_eq_l2Norm_sq hμν hf)
  simp_rw [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

/-- Multilevel telescoping identity expanding level `L` into level `0` plus successive increments.
-/
theorem telescoping_sum_levels {α : Type*} [AddCommGroup α] (Q_lvl : ℕ → α) (L : ℕ) :
    Q_lvl L = Q_lvl 0 + ∑ l ∈ Finset.Icc 1 L, (Q_lvl l - Q_lvl (l - 1)) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.add_sub_cancel, ← add_assoc, ← ih]
    abel

/-- Exact error decomposition between `Q` and `multilevelSurrogate L projOp Q_lvl`. -/
theorem sub_multilevelSurrogate_eq {α : Type*} [AddCommGroup α] (L : ℕ)
    (projOp : ℕ → α → α) (Q : α) (Q_lvl : ℕ → α) :
    Q - multilevelSurrogate L projOp Q_lvl = (Q - Q_lvl L) + (Q_lvl 0 - projOp L (Q_lvl 0)) +
      ∑ l ∈ Finset.Icc 1 L,
        ((Q_lvl l - Q_lvl (l - 1)) - projOp (L - l) (Q_lvl l - Q_lvl (l - 1))) := by
  have htel := telescoping_sum_levels Q_lvl L
  rw [multilevelSurrogate_def, Finset.sum_sub_distrib]
  calc
    Q - (projOp L (Q_lvl 0) + ∑ l ∈ Finset.Icc 1 L, projOp (L - l) (Q_lvl l - Q_lvl (l - 1)))
      = (Q - Q_lvl L) + Q_lvl L -
          (projOp L (Q_lvl 0) + ∑ l ∈ Finset.Icc 1 L, projOp (L - l) (Q_lvl l - Q_lvl (l - 1))) :=
        by abel
    _ = (Q - Q_lvl L) + (Q_lvl 0 + ∑ l ∈ Finset.Icc 1 L, (Q_lvl l - Q_lvl (l - 1))) -
          (projOp L (Q_lvl 0) + ∑ l ∈ Finset.Icc 1 L, projOp (L - l) (Q_lvl l - Q_lvl (l - 1))) :=
        by rw [← htel]
    _ = (Q - Q_lvl L) + (Q_lvl 0 - projOp L (Q_lvl 0)) +
          (∑ l ∈ Finset.Icc 1 L, (Q_lvl l - Q_lvl (l - 1)) -
            ∑ l ∈ Finset.Icc 1 L, projOp (L - l) (Q_lvl l - Q_lvl (l - 1))) := by abel

/-- Seminorm triangle bound splitting multilevel surrogate error into bias and level residuals. -/
theorem norm_sub_multilevelSurrogate_le {α : Type*} [SeminormedAddCommGroup α] (L : ℕ)
    (projOp : ℕ → α → α) (Q : α) (Q_lvl : ℕ → α) :
    ‖Q - multilevelSurrogate L projOp Q_lvl‖ ≤ ‖Q - Q_lvl L‖ + ‖Q_lvl 0 - projOp L (Q_lvl 0)‖ +
      ∑ l ∈ Finset.Icc 1 L,
        ‖(Q_lvl l - Q_lvl (l - 1)) - projOp (L - l) (Q_lvl l - Q_lvl (l - 1))‖ := by
  rw [sub_multilevelSurrogate_eq]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))

private lemma l2Norm_finset_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, MemLp (g i) 2 μ) :
    l2Norm (∑ i ∈ s, g i) μ ≤ ∑ i ∈ s, l2Norm (g i) μ ∧ MemLp (∑ i ∈ s, g i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [l2Norm_apply], by simp⟩
  | @insert a t hat ih =>
    have ha : MemLp (g a) 2 μ := hg a (Finset.mem_insert_self a t)
    obtain ⟨hle, hmem⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact ⟨(l2Norm_add_le ha hmem).trans (add_le_add_right hle _), ha.add hmem⟩

/-- Real $L^2(\mu)$ multilevel surrogate error bound across discretization levels `0` to `L`. -/
theorem l2Norm_sub_multilevelSurrogate_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L : ℕ) (projOp : ℕ → (Ω → ℝ) → Ω → ℝ) (Q : Ω → ℝ) (Q_lvl : ℕ → Ω → ℝ)
    (hbias : MemLp (Q - Q_lvl L) 2 μ) (h0 : MemLp (Q_lvl 0 - projOp L (Q_lvl 0)) 2 μ)
    (hlvl : ∀ l ∈ Finset.Icc 1 L,
      MemLp ((Q_lvl l - Q_lvl (l - 1)) - projOp (L - l) (Q_lvl l - Q_lvl (l - 1))) 2 μ) :
    l2Norm (Q - multilevelSurrogate L projOp Q_lvl) μ ≤
      l2Norm (Q - Q_lvl L) μ + l2Norm (Q_lvl 0 - projOp L (Q_lvl 0)) μ +
        ∑ l ∈ Finset.Icc 1 L,
          l2Norm ((Q_lvl l - Q_lvl (l - 1)) - projOp (L - l) (Q_lvl l - Q_lvl (l - 1))) μ := by
  obtain ⟨hsum_le, hsum_mem⟩ := l2Norm_finset_sum_le (Finset.Icc 1 L)
    (fun l ↦ (Q_lvl l - Q_lvl (l - 1)) - projOp (L - l) (Q_lvl l - Q_lvl (l - 1))) hlvl
  rw [sub_multilevelSurrogate_eq]
  exact (l2Norm_add_le (hbias.add h0) hsum_mem).trans
    (add_le_add (l2Norm_add_le hbias h0) hsum_le)

/-! ### Analytical Moments of Orthonormal Surrogate Expansions -/

/-- Square-integrability of a finite linear combination `orthoSurrogateEval Λ P q` in $L^2(\mu)$.
-/
theorem memLp_orthoSurrogateEval {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Λ : Finset ι} {P : ι → Ω → ℝ} (hP : ∀ lam ∈ Λ, MemLp (P lam) 2 μ) (q : ι → ℝ) :
    MemLp (orthoSurrogateEval Λ P q) 2 μ := by
  have hmem := (l2Norm_finset_sum_le Λ (fun lam w ↦ q lam * P lam w)
    (fun lam hlam ↦ (hP lam hlam).const_mul (q lam))).2
  have hfn : orthoSurrogateEval Λ P q = ∑ lam ∈ Λ, fun w ↦ q lam * P lam w := by
    ext w; simp [orthoSurrogateEval_apply]
  rwa [hfn]

/-- Analytical mean formula for an $L^2(\mu)$-orthonormal expansion with unit mode `z₀ ∈ Λ`. -/
theorem integral_orthoSurrogateEval {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq ι] {Λ : Finset ι} {P : ι → Ω → ℝ}
    (hP : ∀ lam ∈ Λ, MemLp (P lam) 2 μ)
    (hortho : ∀ lam ∈ Λ, ∀ xi ∈ Λ, ∫ w, P lam w * P xi w ∂μ = if lam = xi then 1 else 0)
    {z₀ : ι} (hz₀ : z₀ ∈ Λ) (hP₀ : ∀ᵐ w ∂μ, P z₀ w = 1) (q : ι → ℝ) :
    ∫ w, orthoSurrogateEval Λ P q w ∂μ = q z₀ := by
  have hint : ∀ lam ∈ Λ, Integrable (fun w ↦ q lam * P lam w) μ :=
    fun lam hlam ↦ ((hP lam hlam).integrable one_le_two).const_mul (q lam)
  simp_rw [orthoSurrogateEval_apply]; rw [integral_finset_sum_fun Λ hint]
  have hterm : ∀ lam ∈ Λ, ∫ w, q lam * P lam w ∂μ = if lam = z₀ then q z₀ else 0 := by
    intro lam hlam
    have hmul1 : (fun w ↦ P lam w) =ᵐ[μ] fun w ↦ P lam w * P z₀ w :=
      hP₀.mono fun w hw ↦ by dsimp only; rw [hw, mul_one]
    rw [integral_const_mul, integral_congr_ae hmul1, hortho lam hlam z₀ hz₀]
    split_ifs with h <;> [subst h; skip] <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Λ z₀]; simp [hz₀]

/-- Parseval second-moment identity for a finite $L^2(\mu)$-orthonormal expansion. -/
theorem integral_sq_orthoSurrogateEval {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [DecidableEq ι] {Λ : Finset ι} {P : ι → Ω → ℝ} (hP : ∀ lam ∈ Λ, MemLp (P lam) 2 μ)
    (hortho : ∀ lam ∈ Λ, ∀ xi ∈ Λ, ∫ w, P lam w * P xi w ∂μ = if lam = xi then 1 else 0)
    (q : ι → ℝ) : ∫ w, (orthoSurrogateEval Λ P q w) ^ 2 ∂μ = ∑ lam ∈ Λ, (q lam) ^ 2 := by
  have hprod_int : ∀ lam ∈ Λ, ∀ xi ∈ Λ,
      Integrable (fun w ↦ (q lam * q xi) * (P lam w * P xi w)) μ :=
    fun lam hlam xi hxi ↦ ((hP lam hlam).integrable_mul (hP xi hxi)).const_mul (q lam * q xi)
  have hsq : ∀ w : Ω, (orthoSurrogateEval Λ P q w) ^ 2 =
      ∑ lam ∈ Λ, ∑ xi ∈ Λ, (q lam * q xi) * (P lam w * P xi w) := fun w ↦ by
    rw [orthoSurrogateEval_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsq]
  rw [integral_finset_sum_fun Λ fun lam hlam ↦
    integrable_finset_sum_fun Λ fun xi hxi ↦ hprod_int lam hlam xi hxi]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  rw [integral_finset_sum_fun Λ fun xi hxi ↦ hprod_int lam hlam xi hxi]
  have hinner : ∀ xi ∈ Λ,
      ∫ w, (q lam * q xi) * (P lam w * P xi w) ∂μ = if lam = xi then (q lam) ^ 2 else 0 := by
    intro xi hxi; rw [integral_const_mul, hortho lam hlam xi hxi]
    split_ifs with h <;> [subst h; skip] <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq Λ lam]; simp [hlam]

/-- Parseval identity for `l2Norm` of an $L^2(\mu)$-orthonormal expansion. -/
theorem l2Norm_orthoSurrogateEval_sq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [DecidableEq ι] {Λ : Finset ι} {P : ι → Ω → ℝ} (hP : ∀ lam ∈ Λ, MemLp (P lam) 2 μ)
    (hortho : ∀ lam ∈ Λ, ∀ xi ∈ Λ, ∫ w, P lam w * P xi w ∂μ = if lam = xi then 1 else 0)
    (q : ι → ℝ) : (l2Norm (orthoSurrogateEval Λ P q) μ) ^ 2 = ∑ lam ∈ Λ, (q lam) ^ 2 := by
  rw [l2Norm_sq_eq_integral_sq (memLp_orthoSurrogateEval hP q),
    integral_sq_orthoSurrogateEval hP hortho q]

/-- Analytical variance formula `∑ lam ∈ Λ.erase z₀, (q lam) ^ 2` for an orthonormal expansion. -/
theorem variance_orthoSurrogateEval {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq ι] {Λ : Finset ι} {P : ι → Ω → ℝ}
    (hP : ∀ lam ∈ Λ, MemLp (P lam) 2 μ)
    (hortho : ∀ lam ∈ Λ, ∀ xi ∈ Λ, ∫ w, P lam w * P xi w ∂μ = if lam = xi then 1 else 0)
    {z₀ : ι} (hz₀ : z₀ ∈ Λ) (hP₀ : ∀ᵐ w ∂μ, P z₀ w = 1) (q : ι → ℝ) :
    variance (orthoSurrogateEval Λ P q) μ = ∑ lam ∈ Λ.erase z₀, (q lam) ^ 2 := by
  rw [variance_eq_sub (memLp_orthoSurrogateEval hP q)]
  change (∫ w, (orthoSurrogateEval Λ P q w) ^ 2 ∂μ) - (∫ w, orthoSurrogateEval Λ P q w ∂μ) ^ 2 = _
  rw [integral_sq_orthoSurrogateEval hP hortho q,
    integral_orthoSurrogateEval hP hortho hz₀ hP₀ q,
    ← Finset.add_sum_erase Λ (fun lam ↦ (q lam) ^ 2) hz₀]
  ring

/-- Analytical standard-deviation formula for an $L^2(\mu)$-orthonormal expansion. -/
theorem stdDev_orthoSurrogateEval {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq ι] {Λ : Finset ι} {P : ι → Ω → ℝ}
    (hP : ∀ lam ∈ Λ, MemLp (P lam) 2 μ)
    (hortho : ∀ lam ∈ Λ, ∀ xi ∈ Λ, ∫ w, P lam w * P xi w ∂μ = if lam = xi then 1 else 0)
    {z₀ : ι} (hz₀ : z₀ ∈ Λ) (hP₀ : ∀ᵐ w ∂μ, P z₀ w = 1) (q : ι → ℝ) :
    stdDev (orthoSurrogateEval Λ P q) μ = Real.sqrt (∑ lam ∈ Λ.erase z₀, (q lam) ^ 2) := by
  rw [stdDev_apply, variance_orthoSurrogateEval hP hortho hz₀ hP₀ q]

/-! ### Measure-Independent Helpers for CDF and Quantile Bounds -/

/-- Identification of the real convex hull of `{a, b}` with `uIcc a b`. -/
theorem convexHull_pair_eq_uIcc (a b : ℝ) : convexHull ℝ ({a, b} : Set ℝ) = uIcc a b := by
  rw [convexHull_pair, segment_eq_uIcc]

private lemma abs_sub_eq_max_sub_min (a b : ℝ) : |a - b| = max a b - min a b := by
  rcases le_total a b with hle | hge
  · rw [min_eq_left hle, max_eq_right hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [min_eq_right hge, max_eq_left hge, abs_of_nonneg (sub_nonneg.mpr hge)]

private lemma bddAbove_range_abs_rvCdf_sub {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → ℝ) (μ : Measure Ω) : BddAbove (range fun x : ℝ ↦ |rvCdf X μ x - rvCdf Y μ x|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩; dsimp only; rw [rvCdf_apply, rvCdf_apply, abs_le]
  exact ⟨by linarith [cdf_nonneg (μ.map X) x, cdf_le_one (μ.map Y) x],
    by linarith [cdf_le_one (μ.map X) x, cdf_nonneg (μ.map Y) x]⟩

private lemma abs_rvCdf_sub_le_cdfSupDist {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) : |rvCdf X μ x - rvCdf Y μ x| ≤ cdfSupDist X Y μ := by
  rw [cdfSupDist_def]; exact le_csSup (bddAbove_range_abs_rvCdf_sub X Y μ) ⟨x, rfl⟩

private lemma cdfSupDist_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → ℝ) (μ : Measure Ω) : 0 ≤ cdfSupDist X Y μ :=
  (abs_nonneg _).trans (abs_rvCdf_sub_le_cdfSupDist X Y μ 0)

private lemma map_singleton_eq_zero_of_withDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {fX : ℝ → ℝ} (hmap : μ.map X = volume.withDensity fun t ↦ ENNReal.ofReal (fX t))
    (x : ℝ) : (μ.map X) {x} = 0 := by
  rw [hmap]; exact withDensity_absolutelyContinuous volume _ (measure_singleton x)

private lemma exists_mem_uIcc_pdf_mul_abs_sub_le {fX : ℝ → ℝ} (hfX_int : Integrable fX volume)
    (a b : ℝ) : ∃ q ∈ uIcc a b, fX q * |a - b| ≤ ∫ t in Ioc (min a b) (max a b), fX t := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, left_mem_uIcc, by simp⟩
  · set u := min a b; set v := max a b
    have hvu_pos : 0 < v - u := sub_pos.mpr (min_lt_max.mpr hab)
    have habs : |a - b| = v - u := abs_sub_eq_max_sub_min a b
    by_contra! hlt
    set I := ∫ t in Ioc u v, fX t; set m := I / (v - u)
    have hm_lt : ∀ q ∈ Ioc u v, 0 < fX q - m := fun q hq ↦ by
      have hq_ineq := hlt q (Ioc_subset_Icc_self hq)
      rw [habs] at hq_ineq; linarith [(div_lt_iff₀ hvu_pos).mpr hq_ineq]
    have hvol_ne : volume (Ioc u v) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hint_sub : IntegrableOn (fun q ↦ fX q - m) (Ioc u v) volume :=
      hfX_int.integrableOn.sub (integrableOn_const hvol_ne)
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc u v)] fun q ↦ fX q - m :=
      (ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦ (hm_lt q hq).le
    have hsupp : Function.support (fun q ↦ fX q - m) ∩ Ioc u v = Ioc u v :=
      inter_eq_right.mpr fun q hq ↦ (hm_lt q hq).ne'
    have hpos_int : 0 < ∫ q in Ioc u v, (fX q - m) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hint_sub, hsupp, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr hvu_pos
    have hzero_int : ∫ q in Ioc u v, (fX q - m) = 0 := by
      rw [integral_sub hfX_int.integrableOn (integrableOn_const hvol_ne), setIntegral_const,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hvu_pos.le, smul_eq_mul]
      dsimp only [I, m]; rw [mul_div_cancel₀ _ hvu_pos.ne', sub_self]
    linarith

/-! ### Expectation, Standard Deviation, CDF, and Quantile Surrogate Error Bounds -/

section ProbabilityBounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma abs_integral_le_l2Norm {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    |∫ w, f w ∂μ| ≤ l2Norm f μ := by
  have hcs := hf.integral_norm_le_mul_eLpNorm one_le_two
  simp only [measure_univ, ENNReal.one_rpow, ENNReal.toReal_one, one_mul, Real.norm_eq_abs] at hcs
  exact abs_integral_le_integral_abs.trans (by rwa [l2Norm_apply])

/-- Jensen bound on the squared expectation error in terms of the mean-square residual. -/
theorem sq_abs_integral_sub_le {Q Qhat : Ω → ℝ} (hQ : MemLp Q 2 μ) (hQhat : MemLp Qhat 2 μ) :
    |∫ w, Q w ∂μ - ∫ w, Qhat w ∂μ| ^ 2 ≤ ∫ w, |Q w - Qhat w| ^ 2 ∂μ := by
  have hsub : ∫ w, Q w ∂μ - ∫ w, Qhat w ∂μ = ∫ w, (Q - Qhat) w ∂μ :=
    (integral_sub (hQ.integrable one_le_two) (hQhat.integrable one_le_two)).symm
  have hrhs := l2Norm_sq_eq_integral_abs_sq (hQ.sub hQhat)
  simp only [Pi.sub_apply] at hrhs
  rw [hsub, ← hrhs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_l2Norm (hQ.sub hQhat)) 2

/-- Jensen bound on the squared expectation error in terms of `(l2Norm (Q - Qhat) μ) ^ 2`. -/
theorem sq_abs_integral_sub_le_l2Norm_sq {Q Qhat : Ω → ℝ}
    (hQ : MemLp Q 2 μ) (hQhat : MemLp Qhat 2 μ) :
    |∫ w, Q w ∂μ - ∫ w, Qhat w ∂μ| ^ 2 ≤ (l2Norm (Q - Qhat) μ) ^ 2 := by
  rw [l2Norm_sq_eq_integral_abs_sq (hQ.sub hQhat)]; exact sq_abs_integral_sub_le hQ hQhat

/-- Surrogate expectation error bound `|𝔼[Q] - 𝔼[Qhat]| ≤ ‖Q - Qhat‖_{L^2(μ)}`. -/
theorem abs_integral_sub_le_l2Norm {Q Qhat : Ω → ℝ} (hQ : MemLp Q 2 μ) (hQhat : MemLp Qhat 2 μ) :
    |∫ w, Q w ∂μ - ∫ w, Qhat w ∂μ| ≤ l2Norm (Q - Qhat) μ := by
  rw [← integral_sub (hQ.integrable one_le_two) (hQhat.integrable one_le_two)]
  exact abs_integral_le_l2Norm (hQ.sub hQhat)

/-- Tolerance-`ε` expectation error bound under `l2Norm (Q - Qhat) μ ≤ ε`. -/
theorem abs_integral_sub_le_of_l2Norm_le {Q Qhat : Ω → ℝ} {ε : ℝ}
    (hQ : MemLp Q 2 μ) (hQhat : MemLp Qhat 2 μ) (hε : l2Norm (Q - Qhat) μ ≤ ε) :
    |∫ w, Q w ∂μ - ∫ w, Qhat w ∂μ| ≤ ε :=
  (abs_integral_sub_le_l2Norm hQ hQhat).trans hε

/-- Variance of `X` equals the squared $L^2(\mu)$ norm of its centered fluctuation `X - 𝔼[X]`. -/
theorem variance_eq_l2Norm_sub_mean_sq {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    variance X μ = (l2Norm (fun w ↦ X w - ∫ u, X u ∂μ) μ) ^ 2 := by
  have hXc : MemLp (fun w ↦ X w - ∫ u, X u ∂μ) 2 μ := hX.sub (memLp_const _)
  rw [variance_eq_integral hX.aemeasurable, l2Norm_sq_eq_integral_sq hXc]

/-- Standard deviation of `X` equals the $L^2(\mu)$ norm of `X - 𝔼[X]`. -/
theorem stdDev_eq_l2Norm_sub_mean {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    stdDev X μ = l2Norm (fun w ↦ X w - ∫ u, X u ∂μ) μ := by
  rw [stdDev_apply, variance_eq_l2Norm_sub_mean_sq hX, Real.sqrt_sq (l2Norm_nonneg _ _)]

/-- Orthogonal Pythagorean identity for the centered surrogate residual on a probability space. -/
theorem l2Norm_centered_diff_sq_eq {Q Qhat : Ω → ℝ} (hQ : MemLp Q 2 μ) (hQhat : MemLp Qhat 2 μ) :
    (l2Norm (fun w ↦ (Q w - Qhat w) - (∫ u, Q u ∂μ - ∫ u, Qhat u ∂μ)) μ) ^ 2 =
      (l2Norm (Q - Qhat) μ) ^ 2 - |∫ u, Q u ∂μ - ∫ u, Qhat u ∂μ| ^ 2 := by
  have hdiff : MemLp (Q - Qhat) 2 μ := hQ.sub hQhat
  have hmean : ∫ u, Q u ∂μ - ∫ u, Qhat u ∂μ = ∫ u, (Q - Qhat) u ∂μ :=
    (integral_sub (hQ.integrable one_le_two) (hQhat.integrable one_le_two)).symm
  have hvar := variance_eq_l2Norm_sub_mean_sq hdiff
  rw [variance_eq_sub hdiff] at hvar
  change (∫ w, ((Q - Qhat) w) ^ 2 ∂μ) - (∫ u, (Q - Qhat) u ∂μ) ^ 2 =
    (l2Norm (fun w ↦ (Q - Qhat) w - ∫ u, (Q - Qhat) u ∂μ) μ) ^ 2 at hvar
  rw [← l2Norm_sq_eq_integral_sq hdiff, ← hmean, ← sq_abs (∫ u, Q u ∂μ - ∫ u, Qhat u ∂μ)] at hvar
  exact hvar.symm

/-- Sharpened squared standard-deviation error bound subtracting the squared mean error. -/
theorem sq_abs_stdDev_sub_le {Q Qhat : Ω → ℝ} (hQ : MemLp Q 2 μ) (hQhat : MemLp Qhat 2 μ) :
    |stdDev Q μ - stdDev Qhat μ| ^ 2 ≤
      (l2Norm (Q - Qhat) μ) ^ 2 - |∫ u, Q u ∂μ - ∫ u, Qhat u ∂μ| ^ 2 := by
  have hQc : MemLp (fun w ↦ Q w - ∫ u, Q u ∂μ) 2 μ := hQ.sub (memLp_const _)
  have hQhatc : MemLp (fun w ↦ Qhat w - ∫ u, Qhat u ∂μ) 2 μ := hQhat.sub (memLp_const _)
  have hrev := abs_l2Norm_sub_l2Norm_le hQc hQhatc
  have hfn : (fun w ↦ Q w - ∫ u, Q u ∂μ) - (fun w ↦ Qhat w - ∫ u, Qhat u ∂μ) =
      fun w ↦ (Q w - Qhat w) - (∫ u, Q u ∂μ - ∫ u, Qhat u ∂μ) := by ext w; dsimp; ring
  rw [← stdDev_eq_l2Norm_sub_mean hQ, ← stdDev_eq_l2Norm_sub_mean hQhat, hfn] at hrev
  exact (pow_le_pow_left₀ (abs_nonneg _) hrev 2).trans_eq (l2Norm_centered_diff_sq_eq hQ hQhat)

/-- Surrogate standard-deviation error bound `|stdDev Q μ - stdDev Qhat μ| ≤ l2Norm (Q - Qhat) μ`.
-/
theorem abs_stdDev_sub_le_l2Norm {Q Qhat : Ω → ℝ} (hQ : MemLp Q 2 μ) (hQhat : MemLp Qhat 2 μ) :
    |stdDev Q μ - stdDev Qhat μ| ≤ l2Norm (Q - Qhat) μ := by
  have hsq := (sq_abs_stdDev_sub_le hQ hQhat).trans
    (sub_le_self _ (sq_nonneg |∫ u, Q u ∂μ - ∫ u, Qhat u ∂μ|))
  nlinarith [abs_nonneg (stdDev Q μ - stdDev Qhat μ), l2Norm_nonneg (Q - Qhat) μ]

/-- Tolerance-`ε` standard-deviation error bound under `l2Norm (Q - Qhat) μ ≤ ε`. -/
theorem abs_stdDev_sub_le_of_l2Norm_le {Q Qhat : Ω → ℝ} {ε : ℝ}
    (hQ : MemLp Q 2 μ) (hQhat : MemLp Qhat 2 μ) (hε : l2Norm (Q - Qhat) μ ≤ ε) :
    |stdDev Q μ - stdDev Qhat μ| ≤ ε :=
  (abs_stdDev_sub_le_l2Norm hQ hQhat).trans hε

/-- Uniform $L^p$ sublevel-indicator stability bound in `eLpNorm` form for `0 < p`. -/
theorem avikainen_indicator_sup_le_eLpNorm {X Y : Ω → ℝ} (hX : AEMeasurable X μ)
    (hac : μ.map X ≪ volume) (hfin : densityEssSup (μ.map X) ≠ ⊤) {p : ℝ} (hp : 0 < p)
    (hXY : MemLp (X - Y) (ENNReal.ofReal p) μ) :
    sSup (range fun x : ℝ ↦ ∫ w, |(Iic x).indicator (1 : ℝ → ℝ) (X w) -
        (Iic x).indicator (1 : ℝ → ℝ) (Y w)| ∂μ) ≤
      3 * (densityMax (μ.map X) *
        (eLpNorm (X - Y) (ENNReal.ofReal p) μ).toReal) ^ (p / (p + 1)) :=
  sSup_integral_abs_indicator_Iic_sub_le_avikainen hX hac hfin hp hXY

/-- Uniform $L^p$ sublevel-indicator stability bound in Bochner-moment form for `0 < p`. -/
theorem avikainen_indicator_sup_le {X Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hac : μ.map X ≪ volume) (hfin : densityEssSup (μ.map X) ≠ ⊤) {p : ℝ} (hp : 0 < p)
    (hXY : MemLp (X - Y) (ENNReal.ofReal p) μ) :
    sSup (range fun x : ℝ ↦ ∫ w, |(Iic x).indicator (1 : ℝ → ℝ) (X w) -
        (Iic x).indicator (1 : ℝ → ℝ) (Y w)| ∂μ) ≤
      3 * (densityMax (μ.map X) * (∫ w, |X w - Y w| ^ p ∂μ) ^ (1 / p)) ^ (p / (p + 1)) := by
  have hint : Integrable (fun w ↦ |X w - Y w| ^ p) μ := by
    simpa [Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hXY.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact integral_abs_indicator_Iic_sub_le_avikainen_of_integrable hX hY hac hfin hp hint x

private lemma integrable_indicator_Iic_comp {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) (x : ℝ) :
    Integrable (fun w ↦ (Iic x).indicator (1 : ℝ → ℝ) (Z w)) μ := by
  have hm : Measurable ((Iic x).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  refine Integrable.of_bound (hm.comp_aemeasurable hZ).aestronglyMeasurable 1
    (Eventually.of_forall fun w ↦ ?_)
  by_cases h : Z w ∈ Iic x <;> simp [h]

/-- Representation of `rvCdf X μ x` as the expectation of the sublevel indicator `1_{X ≤ x}`. -/
theorem rvCdf_eq_integral_indicator {X : Ω → ℝ} (hX : AEMeasurable X μ) (x : ℝ) :
    rvCdf X μ x = ∫ w, (Iic x).indicator (1 : ℝ → ℝ) (X w) ∂μ := by
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hm : Measurable ((Iic x).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  rw [rvCdf_apply, cdf_eq_real, ← integral_indicator_one measurableSet_Iic,
    integral_map hX hm.aestronglyMeasurable]

/-- Pointwise CDF error is bounded by the $L^1(\mu)$ sublevel-indicator discrepancy. -/
theorem abs_rvCdf_sub_le_indicator {Q Qhat : Ω → ℝ}
    (hQ : AEMeasurable Q μ) (hQhat : AEMeasurable Qhat μ) (x : ℝ) :
    |rvCdf Q μ x - rvCdf Qhat μ x| ≤
      ∫ w, |(Iic x).indicator (1 : ℝ → ℝ) (Q w) - (Iic x).indicator (1 : ℝ → ℝ) (Qhat w)| ∂μ := by
  rw [rvCdf_eq_integral_indicator hQ x, rvCdf_eq_integral_indicator hQhat x,
    ← integral_sub (integrable_indicator_Iic_comp hQ x) (integrable_indicator_Iic_comp hQhat x)]
  exact abs_integral_le_integral_abs

/-- Uniform Kolmogorov CDF surrogate error bound with exponent `2 / 3` in terms of `l2Norm`. -/
theorem cdfSupDist_le_l2Norm {Q Qhat : Ω → ℝ} (hQ : AEMeasurable Q μ) (hac : μ.map Q ≪ volume)
    (hfin : densityEssSup (μ.map Q) ≠ ⊤) (hQQhat : MemLp (Q - Qhat) 2 μ) :
    cdfSupDist Q Qhat μ ≤ 3 * (densityMax (μ.map Q) * l2Norm (Q - Qhat) μ) ^ (2 / 3 : ℝ) := by
  rw [cdfSupDist_def, l2Norm_apply]; simp_rw [rvCdf_apply]
  exact sSup_abs_cdf_sub_cdf_le_avikainen_l2 hQ hac hfin hQQhat

/-- Tolerance-`ε` uniform Kolmogorov CDF error bound under `l2Norm (Q - Qhat) μ ≤ ε`. -/
theorem cdfSupDist_le_of_l2Norm_le {Q Qhat : Ω → ℝ} {ε : ℝ} (hQ : AEMeasurable Q μ)
    (hac : μ.map Q ≪ volume) (hfin : densityEssSup (μ.map Q) ≠ ⊤)
    (hQQhat : MemLp (Q - Qhat) 2 μ) (hε : l2Norm (Q - Qhat) μ ≤ ε) :
    cdfSupDist Q Qhat μ ≤ 3 * (densityMax (μ.map Q) * ε) ^ (2 / 3 : ℝ) := by
  have hM : 0 ≤ densityMax (μ.map Q) := densityMax_nonneg (μ.map Q)
  refine (cdfSupDist_le_l2Norm hQ hac hfin hQQhat).trans ?_
  gcongr; exact mul_nonneg hM (l2Norm_nonneg _ _)

/-- Half-open interval probability `ℙ(a < Y ≤ b) = F_Y(b) - F_Y(a)` for `a ≤ b`. -/
theorem measureReal_Ioc_eq_rvCdf_sub {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {a b : ℝ} (hab : a ≤ b) : μ.real {w | a < Y w ∧ Y w ≤ b} = rvCdf Y μ b - rvCdf Y μ a := by
  have : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  change μ.real (Y ⁻¹' Ioc a b) = _
  rw [← map_measureReal_apply_of_aemeasurable hY measurableSet_Ioc,
    Measure.measureReal_Ioc_eq_cdf_sub (μ.map Y) hab, rvCdf_apply, rvCdf_apply]

/-- Closed-interval probability `ℙ(a ≤ Y ≤ b) = F_Y(b) - F_Y(a)` when `(μ.map Y) {a} = 0`. -/
theorem measureReal_Icc_eq_rvCdf_sub {Y : Ω → ℝ} (hY : AEMeasurable Y μ) {a b : ℝ} (hab : a ≤ b)
    (ha : (μ.map Y) {a} = 0) : μ.real {w | a ≤ Y w ∧ Y w ≤ b} = rvCdf Y μ b - rvCdf Y μ a := by
  have : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have hunion : Icc a b = {a} ∪ Ioc a b := by rw [← insert_eq, insert_left_Ioc hab]
  have hdisj : Disjoint ({a} : Set ℝ) (Ioc a b) :=
    disjoint_singleton_left.mpr fun h ↦ lt_irrefl a h.1
  change μ.real (Y ⁻¹' Icc a b) = _
  rw [← map_measureReal_apply_of_aemeasurable hY measurableSet_Icc, hunion,
    measureReal_union hdisj measurableSet_Ioc, Measure.real, ha, ENNReal.toReal_zero, zero_add,
    Measure.measureReal_Ioc_eq_cdf_sub (μ.map Y) hab, rvCdf_apply, rvCdf_apply]

private lemma abs_rvCdf_sub_eq_setIntegral_of_withDensity {X : Ω → ℝ} {fX : ℝ → ℝ}
    (hX : AEMeasurable X μ) (hmap : μ.map X = volume.withDensity fun t ↦ ENNReal.ofReal (fX t))
    (hfX_int : Integrable fX volume) (hfX_nn : ∀ t, 0 ≤ fX t) (a b : ℝ) :
    |rvCdf X μ a - rvCdf X μ b| = ∫ t in Ioc (min a b) (max a b), fX t := by
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have habs : |rvCdf X μ a - rvCdf X μ b| = rvCdf X μ (max a b) - rvCdf X μ (min a b) := by
    rcases le_total a b with hab | hba
    · have hle : rvCdf X μ a ≤ rvCdf X μ b := by
        rw [rvCdf_apply, rvCdf_apply]; exact monotone_cdf (μ.map X) hab
      rw [min_eq_left hab, max_eq_right hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    · have hge : rvCdf X μ b ≤ rvCdf X μ a := by
        rw [rvCdf_apply, rvCdf_apply]; exact monotone_cdf (μ.map X) hba
      rw [min_eq_right hba, max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hge)]
  rw [habs, rvCdf_apply, rvCdf_apply, ← Measure.measureReal_Ioc_eq_cdf_sub (μ.map X) min_le_max,
    hmap]
  exact TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ hfX_nn) measurableSet_Ioc hfX_int.aemeasurable.restrict

/-- Fundamental quantile CDF-gap bound: when `X` has a Lebesgue density, the variation of `F_X`
between the `p`-quantiles of `X` and `Y` is at most `cdfSupDist X Y μ`. -/
theorem abs_rvCdf_quantile_sub_le_cdfSupDist {X Y : Ω → ℝ} (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {fX : ℝ → ℝ}
    (hmap : μ.map X = volume.withDensity fun t ↦ ENNReal.ofReal (fX t)) :
    |rvCdf X μ (rvQuantile X μ p) - rvCdf X μ (rvQuantile Y μ p)| ≤ cdfSupDist X Y μ := by
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  rw [rvQuantile_apply, rvQuantile_apply]
  set qX := (μ.map X).quantile p; set qY := (μ.map Y).quantile p
  have hqX_cdf : rvCdf X μ qX = p := by
    rw [rvCdf_apply]
    exact Measure.cdf_quantile' (μ.map X) hp.1 hp.2 (map_singleton_eq_zero_of_withDensity hmap qX)
  rcases lt_trichotomy qY qX with hlt | heq | hgt
  · have hleX : rvCdf X μ qY ≤ p := by
      rw [← hqX_cdf, rvCdf_apply, rvCdf_apply]; exact monotone_cdf (μ.map X) hlt.le
    have hleY : p ≤ rvCdf Y μ qY := by
      rw [rvCdf_apply]; exact Measure.le_cdf_quantile (μ.map Y) hp.2
    rw [hqX_cdf, abs_of_nonneg (sub_nonneg.mpr hleX)]
    calc
      p - rvCdf X μ qY ≤ rvCdf Y μ qY - rvCdf X μ qY := sub_le_sub_right hleY _
      _ ≤ |rvCdf X μ qY - rvCdf Y μ qY| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ cdfSupDist X Y μ := abs_rvCdf_sub_le_cdfSupDist X Y μ qY
  · rw [heq, sub_self, abs_zero]; exact cdfSupDist_nonneg X Y μ
  · have hleX : p ≤ rvCdf X μ qY := by
      rw [← hqX_cdf, rvCdf_apply, rvCdf_apply]; exact monotone_cdf (μ.map X) hgt.le
    have hcont : ContinuousAt (fun z ↦ rvCdf X μ z - p) qY := by
      simp_rw [rvCdf_apply]
      exact ((Measure.continuousAt_cdf_iff (μ.map X) qY).mpr
        (map_singleton_eq_zero_of_withDensity hmap qY)).sub continuousAt_const
    have hev : ∀ᶠ z in 𝓝[<] qY, rvCdf X μ z - p ≤ cdfSupDist X Y μ := by
      filter_upwards [Ioo_mem_nhdsLT hgt] with z hz
      have hzY : rvCdf Y μ z < p := by
        rw [rvCdf_apply]; exact (Measure.lt_quantile_iff (μ.map Y) hp.1 hp.2).mp hz.2
      exact (sub_le_sub_left hzY.le _).trans
        ((le_abs_self _).trans (abs_rvCdf_sub_le_cdfSupDist X Y μ z))
    rw [hqX_cdf, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hleX)]
    exact le_of_tendsto hcont.continuousWithinAt hev

/-- Integral mean-value identity for `F_X` across distinct quantile endpoints when `fX` is
continuous on `uIcc (rvQuantile X μ p) (rvQuantile Y μ p)`. -/
theorem exists_mem_uIcc_abs_rvCdf_sub_div_eq {X Y : Ω → ℝ} (hX : AEMeasurable X μ)
    {p : ℝ} {fX : ℝ → ℝ} (hmap : μ.map X = volume.withDensity fun t ↦ ENNReal.ofReal (fX t))
    (hfX_int : Integrable fX volume) (hfX_nn : ∀ t, 0 ≤ fX t)
    (hfX_cont : ContinuousOn fX (uIcc (rvQuantile X μ p) (rvQuantile Y μ p)))
    (hne : rvQuantile X μ p ≠ rvQuantile Y μ p) :
    ∃ q ∈ uIcc (rvQuantile X μ p) (rvQuantile Y μ p),
      |rvCdf X μ (rvQuantile X μ p) - rvCdf X μ (rvQuantile Y μ p)| /
        |rvQuantile X μ p - rvQuantile Y μ p| = fX q := by
  set a := rvQuantile X μ p; set b := rvQuantile Y μ p; set u := min a b; set v := max a b
  have huv : u < v := min_lt_max.mpr hne
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  obtain ⟨q₁, hq₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huv.le) hfX_cont
  obtain ⟨q₂, hq₂, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv.le) hfX_cont
  have hvol_ne : volume (Ioc u v) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hconst_int (c : ℝ) : ∫ _ in Ioc u v, c = c * (v - u) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hvu_pos.le,
      smul_eq_mul, mul_comm]
  have hlow : fX q₁ * (v - u) ≤ ∫ t in Ioc u v, fX t := by
    rw [← hconst_int (fX q₁)]
    exact setIntegral_mono_on (integrableOn_const hvol_ne) hfX_int.integrableOn
      measurableSet_Ioc fun t ht ↦ hmin (Ioc_subset_Icc_self ht)
  have hhigh : ∫ t in Ioc u v, fX t ≤ fX q₂ * (v - u) := by
    rw [← hconst_int (fX q₂)]
    exact setIntegral_mono_on hfX_int.integrableOn (integrableOn_const hvol_ne)
      measurableSet_Ioc fun t ht ↦ hmax (Ioc_subset_Icc_self ht)
  obtain ⟨q, hq_mem, hq_eq⟩ := isPreconnected_Icc.intermediate_value hq₁ hq₂ hfX_cont
    ⟨(le_div_iff₀ hvu_pos).mpr hlow, (div_le_iff₀ hvu_pos).mpr hhigh⟩
  refine ⟨q, hq_mem, ?_⟩
  rw [abs_rvCdf_sub_eq_setIntegral_of_withDensity hX hmap hfX_int hfX_nn a b,
    abs_sub_eq_max_sub_min a b, hq_eq]

/-- Quantile stability bound in terms of `cdfSupDist X Y μ` when `0 < fX` on `uIcc q_X q_Y`. -/
theorem quantile_sub_le_inv_pdf_mul_cdfSupDist {X Y : Ω → ℝ} (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {fX : ℝ → ℝ}
    (hmap : μ.map X = volume.withDensity fun t ↦ ENNReal.ofReal (fX t))
    (hfX_int : Integrable fX volume) (hfX_nn : ∀ t, 0 ≤ fX t)
    (hfX_pos : ∀ q ∈ uIcc (rvQuantile X μ p) (rvQuantile Y μ p), 0 < fX q) :
    ∃ q ∈ uIcc (rvQuantile X μ p) (rvQuantile Y μ p),
      |rvQuantile X μ p - rvQuantile Y μ p| ≤ (fX q)⁻¹ * cdfSupDist X Y μ := by
  set qX := rvQuantile X μ p; set qY := rvQuantile Y μ p
  obtain ⟨q, hq_mem, hq_le⟩ := exists_mem_uIcc_pdf_mul_abs_sub_le hfX_int qX qY
  have hgap : ∫ t in Ioc (min qX qY) (max qX qY), fX t ≤ cdfSupDist X Y μ := by
    rw [← abs_rvCdf_sub_eq_setIntegral_of_withDensity hX hmap hfX_int hfX_nn qX qY]
    exact abs_rvCdf_quantile_sub_le_cdfSupDist hX hY hp hmap
  exact ⟨q, hq_mem, (le_inv_mul_iff₀ (hfX_pos q hq_mem)).mpr (hq_le.trans hgap)⟩

/-- Uniform-lower-bound quantile stability corollary when `0 < c ≤ fX` on `uIcc q_X q_Y`. -/
theorem abs_rvQuantile_sub_le_of_pdf_ge {X Y : Ω → ℝ} (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) {p c : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) {fX : ℝ → ℝ}
    (hmap : μ.map X = volume.withDensity fun t ↦ ENNReal.ofReal (fX t))
    (hfX_int : Integrable fX volume) (hfX_nn : ∀ t, 0 ≤ fX t)
    (hfX_ge : ∀ q ∈ uIcc (rvQuantile X μ p) (rvQuantile Y μ p), c ≤ fX q) :
    |rvQuantile X μ p - rvQuantile Y μ p| ≤ c⁻¹ * cdfSupDist X Y μ := by
  obtain ⟨q, hq_mem, hq_le⟩ := quantile_sub_le_inv_pdf_mul_cdfSupDist hX hY hp hmap hfX_int
    hfX_nn fun q hq ↦ hc.trans_le (hfX_ge q hq)
  exact hq_le.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hc (hfX_ge q hq_mem))
    (cdfSupDist_nonneg X Y μ))

/-- Surrogate `p`-quantile error bound in terms of `l2Norm (Q - Qhat) μ` and `(fQ q)⁻¹`. -/
theorem exists_mem_uIcc_rvQuantile_sub_le_l2Norm {Q Qhat : Ω → ℝ} (hQ : AEMeasurable Q μ)
    (hQhat : AEMeasurable Qhat μ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {fQ : ℝ → ℝ}
    (hmap : μ.map Q = volume.withDensity fun t ↦ ENNReal.ofReal (fQ t))
    (hfQ_int : Integrable fQ volume) (hfQ_nn : ∀ t, 0 ≤ fQ t)
    (hfin : densityEssSup (μ.map Q) ≠ ⊤) (hQQhat : MemLp (Q - Qhat) 2 μ)
    (hfQ_pos : ∀ q ∈ uIcc (rvQuantile Q μ p) (rvQuantile Qhat μ p), 0 < fQ q) :
    ∃ q ∈ uIcc (rvQuantile Q μ p) (rvQuantile Qhat μ p),
      |rvQuantile Q μ p - rvQuantile Qhat μ p| ≤
        3 * (fQ q)⁻¹ * (densityMax (μ.map Q) * l2Norm (Q - Qhat) μ) ^ (2 / 3 : ℝ) := by
  have hac : μ.map Q ≪ volume := by rw [hmap]; exact withDensity_absolutelyContinuous volume _
  obtain ⟨q, hq_mem, hq_le⟩ :=
    quantile_sub_le_inv_pdf_mul_cdfSupDist hQ hQhat hp hmap hfQ_int hfQ_nn hfQ_pos
  have hcdf := mul_le_mul_of_nonneg_left (cdfSupDist_le_l2Norm hQ hac hfin hQQhat)
    (inv_nonneg.mpr (hfQ_pos q hq_mem).le)
  exact ⟨q, hq_mem, (hq_le.trans hcdf).trans_eq (by ring)⟩

/-- Tolerance-`ε` surrogate `p`-quantile error bound under `l2Norm (Q - Qhat) μ ≤ ε`. -/
theorem exists_mem_uIcc_rvQuantile_sub_le_of_l2Norm_le {Q Qhat : Ω → ℝ} {ε : ℝ}
    (hQ : AEMeasurable Q μ) (hQhat : AEMeasurable Qhat μ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {fQ : ℝ → ℝ} (hmap : μ.map Q = volume.withDensity fun t ↦ ENNReal.ofReal (fQ t))
    (hfQ_int : Integrable fQ volume) (hfQ_nn : ∀ t, 0 ≤ fQ t)
    (hfin : densityEssSup (μ.map Q) ≠ ⊤) (hQQhat : MemLp (Q - Qhat) 2 μ)
    (hε : l2Norm (Q - Qhat) μ ≤ ε)
    (hfQ_pos : ∀ q ∈ uIcc (rvQuantile Q μ p) (rvQuantile Qhat μ p), 0 < fQ q) :
    ∃ q ∈ uIcc (rvQuantile Q μ p) (rvQuantile Qhat μ p),
      |rvQuantile Q μ p - rvQuantile Qhat μ p| ≤
        3 * (fQ q)⁻¹ * (densityMax (μ.map Q) * ε) ^ (2 / 3 : ℝ) := by
  obtain ⟨q, hq_mem, hq_le⟩ :=
    exists_mem_uIcc_rvQuantile_sub_le_l2Norm hQ hQhat hp hmap hfQ_int hfQ_nn hfin hQQhat hfQ_pos
  have hM : 0 ≤ densityMax (μ.map Q) := densityMax_nonneg (μ.map Q)
  have hinv_nn : 0 ≤ (fQ q)⁻¹ := inv_nonneg.mpr (hfQ_pos q hq_mem).le
  refine ⟨q, hq_mem, hq_le.trans ?_⟩
  gcongr; exact mul_nonneg hM (l2Norm_nonneg _ _)

/-- Uniform-lower-bound surrogate `p`-quantile error bound in terms of `l2Norm (Q - Qhat) μ`. -/
theorem abs_rvQuantile_sub_le_l2Norm_of_pdf_ge {Q Qhat : Ω → ℝ} (hQ : AEMeasurable Q μ)
    (hQhat : AEMeasurable Qhat μ) {p c : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) {fQ : ℝ → ℝ}
    (hmap : μ.map Q = volume.withDensity fun t ↦ ENNReal.ofReal (fQ t))
    (hfQ_int : Integrable fQ volume) (hfQ_nn : ∀ t, 0 ≤ fQ t)
    (hfin : densityEssSup (μ.map Q) ≠ ⊤) (hQQhat : MemLp (Q - Qhat) 2 μ)
    (hfQ_ge : ∀ q ∈ uIcc (rvQuantile Q μ p) (rvQuantile Qhat μ p), c ≤ fQ q) :
    |rvQuantile Q μ p - rvQuantile Qhat μ p| ≤
      3 * c⁻¹ * (densityMax (μ.map Q) * l2Norm (Q - Qhat) μ) ^ (2 / 3 : ℝ) := by
  have hac : μ.map Q ≪ volume := by rw [hmap]; exact withDensity_absolutelyContinuous volume _
  have hq := abs_rvQuantile_sub_le_of_pdf_ge hQ hQhat hp hc hmap hfQ_int hfQ_nn hfQ_ge
  have hcdf := mul_le_mul_of_nonneg_left (cdfSupDist_le_l2Norm hQ hac hfin hQQhat)
    (inv_nonneg.mpr hc.le)
  exact (hq.trans hcdf).trans_eq (by ring)

/-- Tolerance-`ε` uniform-lower-bound surrogate `p`-quantile error bound under
`l2Norm (Q - Qhat) μ ≤ ε`. -/
theorem abs_rvQuantile_sub_le_of_pdf_ge_of_l2Norm_le {Q Qhat : Ω → ℝ} {ε : ℝ}
    (hQ : AEMeasurable Q μ) (hQhat : AEMeasurable Qhat μ) {p c : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) {fQ : ℝ → ℝ}
    (hmap : μ.map Q = volume.withDensity fun t ↦ ENNReal.ofReal (fQ t))
    (hfQ_int : Integrable fQ volume) (hfQ_nn : ∀ t, 0 ≤ fQ t)
    (hfin : densityEssSup (μ.map Q) ≠ ⊤) (hQQhat : MemLp (Q - Qhat) 2 μ)
    (hε : l2Norm (Q - Qhat) μ ≤ ε)
    (hfQ_ge : ∀ q ∈ uIcc (rvQuantile Q μ p) (rvQuantile Qhat μ p), c ≤ fQ q) :
    |rvQuantile Q μ p - rvQuantile Qhat μ p| ≤
      3 * c⁻¹ * (densityMax (μ.map Q) * ε) ^ (2 / 3 : ℝ) := by
  have hM : 0 ≤ densityMax (μ.map Q) := densityMax_nonneg (μ.map Q)
  refine (abs_rvQuantile_sub_le_l2Norm_of_pdf_ge hQ hQhat hp hc hmap hfQ_int hfQ_nn hfin
    hQQhat hfQ_ge).trans ?_
  gcongr; exact mul_nonneg hM (l2Norm_nonneg _ _)

end ProbabilityBounds

end Papers.arxiv_2412_08459
