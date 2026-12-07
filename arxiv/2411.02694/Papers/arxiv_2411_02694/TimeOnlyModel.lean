module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Tingnan Gong, Yao Xie,
   "Point processes with event time uncertainty", arXiv:2411.02694 (v2),
   https://arxiv.org/abs/2411.02694v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02694.DiscreteTime
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Positivity

/-!
# Finite-Memory Kernel Parametrization, Physical Intensity, and Expected MLE Strong Convexity

Formalization of the finite-memory influence-kernel parametrization, physical intensity structural
properties, feature covariance positivity, and expected negative log-likelihood strong convexity
for discrete-time point processes under unit-time uncertainty (Sections 4.1–4.2, Section 4.3
structural assumptions and covariance lemmas, and Appendices B.1–B.2 of Cheng, Gong, and Xie,
`arXiv:2411.02694v2`):

1. **Kernel parameter vector and rearranged lag matrix**: embedding `psiMatrixOfParam` of the
   `N * N'` learnable causal kernel vector `z : EuclideanSpace ℝ (Fin N × Fin N')` into the
   `(N + N') × N'` lag-rearranged matrix `Ψ` together with left-inverse extraction
   `paramOfPsiMatrix` (`paramOfPsiMatrix_psiMatrixOfParam`) and characterization of the middle-chunk
   rows (`psiMatrixOfParam_middleChunk`).
2. **Extended-horizon binary history features and likelihood**: binary lag feature vectors
   `timeOnlyEta` on trajectories `Fin (N' + N) → Bool`, inner-product and orthogonality identities,
   linear kernel intensity `timeOnlyParamIntensity`, single-trajectory log-likelihood
   `timeOnlyTrajLogLikelihood`, and multi-trajectory sample average `timeOnlyAvgLogLikelihood`.
3. **Physical intensity assumption and positivity consequences**: causal true intensity assumption
   `PhysicalTrueIntensity` and domain assumption `PhysicalIntensityAssumption`, implying
   `μ ∈ [b, B]` when `0 < N' + N`, strict positivity of every trajectory probability, and everywhere
   pointwise bounds `[b, B]` for both the true and model intensities.
4. **Feature covariance strict positive definiteness**: lower bound
   `etaPositivityRho h b B N' * ‖v‖ ^ 2 ≤ ∫ y, ∑ t, ⟪timeOnlyEta t y, v⟫ ^ 2 ∂P_star` via
   single-spike window realizations.
5. **Gradient descent field and strong convexity in expectation**: closed-form negative
   log-likelihood gradient `timeOnlyGDField` (`hasGradientAt_neg_timeOnlyTrajLogLikelihood`) and
   `gdStrongConvexKappa`-strong convexity of `-𝔼[ℓ(z)]`
   (`strongConvexOn_neg_expected_logLikelihood`) and `-𝔼[L(z)]`
   (`strongConvexOn_neg_expected_avgLogLikelihood`) on `Θ_K`.

## Main declarations

- **Lag matrix reparameterization**: `psiMatrixOfParam`, `paramOfPsiMatrix`,
  `paramOfPsiMatrix_psiMatrixOfParam`, `psiMatrixOfParam_middleChunk`.
- **History features & likelihood**: `lagSourceIdx`, `horizonIdx`, `timeOnlyEta`,
  `inner_timeOnlyEta_eq`, `inner_timeOnlyEta_of_ne`, `norm_sq_timeOnlyEta`,
  `timeOnlyParamIntensity`, `timeOnlyTrajLogLikelihood`, `timeOnlyAvgLogLikelihood`.
- **Physical intensity & implications**: `PhysicalTrueIntensity`, `PhysicalIntensityAssumption`,
  `PhysicalTrueIntensity.mu_mem_Icc`, `PhysicalTrueIntensity.trajWeight_pos`,
  `PhysicalTrueIntensity.measure_singleton_ne_zero`, `PhysicalTrueIntensity.mem_Icc_everywhere`,
  `PhysicalIntensityAssumption.paramIntensity_mem_Icc`.
- **Covariance positivity**: `etaPositivityRho`, `etaPositivityRho_mul_sum_sq_le_integral_lag`,
  `etaPositivityRho_mul_norm_sq_le_integral`.
- **GD field & strong convexity**: `timeOnlyGDField`, `hasGradientAt_neg_timeOnlyTrajLogLikelihood`,
  `timeOnlyGDField_eq_neg_gradient`, `gdStrongConvexKappa`,
  `strongConvexOn_neg_expected_logLikelihood`, `strongConvexOn_neg_expected_avgLogLikelihood`.

## Source correspondence

Anchored to `arxiv_2026.tex`:
- Section 4.1, `\label{fig:time-only-Phi-illus}` (Figure 3):
  `psiMatrixOfParam`, `paramOfPsiMatrix`, `paramOfPsiMatrix_psiMatrixOfParam`,
  `psiMatrixOfParam_middleChunk`.
- Section 4.1, `\label{eq:lambdatm-theta-timeonly}`: `timeOnlyEta`,
  `inner_timeOnlyEta_eq`, `inner_timeOnlyEta_of_ne`, `norm_sq_timeOnlyEta`,
  `timeOnlyParamIntensity`, `timeOnlyTrajLogLikelihood`, `timeOnlyAvgLogLikelihood`.
- Section 4.3, & Appendix B.1,
  `\label{lemma:eta-eta-positivity}`: `PhysicalTrueIntensity`, `PhysicalIntensityAssumption`,
  `PhysicalTrueIntensity.mu_mem_Icc`, `PhysicalTrueIntensity.trajWeight_pos`,
  `PhysicalTrueIntensity.mem_Icc_everywhere`, `PhysicalIntensityAssumption.paramIntensity_mem_Icc`,
  `etaPositivityRho`, `etaPositivityRho_mul_norm_sq_le_integral`.
- Section 4.2 & Appendix B.2, `\label{prop:GD-strongly-convex}`:
  `timeOnlyGDField`, `hasGradientAt_neg_timeOnlyTrajLogLikelihood`, `gdStrongConvexKappa`,
  `strongConvexOn_neg_expected_logLikelihood`, `strongConvexOn_neg_expected_avgLogLikelihood`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_02694

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Gradient

/-! ### 1. Kernel Matrix Reparameterization (`Ψ` and `θ_K`) -/

section KernelMatrixReparam

/-- Embeds a finite-memory causal kernel parameter vector
`z : EuclideanSpace ℝ (Fin N × Fin N')` into the `(N + N') × N'` lag-rearranged matrix `Ψ`.
Row `r : Fin (N + N')` represents source grid index `i = -N' + 1 + r.1` and column `l : Fin N'`
represents lag `l.1 + 1`, so `(r, l)` corresponds to horizon step `t.1 = r.1 + l.1 + 1 - N'`
whenever `N' ≤ r.1 + l.1 + 1` and `r.1 + l.1 + 1 < N + N'`, and is `0` outside the causal
estimable parallelogram. -/
def psiMatrixOfParam {N N' : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : Matrix (Fin (N + N')) (Fin N') ℝ :=
  Matrix.of fun r l ↦
    if h1 : N' ≤ r.1 + l.1 + 1 then
      if h2 : r.1 + l.1 + 1 < N + N' then
        z (⟨r.1 + l.1 + 1 - N', by omega⟩, l)
      else 0
    else 0

/-- Definitional unfolding of `psiMatrixOfParam`. -/
lemma psiMatrixOfParam_def {N N' : ℕ} (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    psiMatrixOfParam z = Matrix.of fun r l ↦
      if h1 : N' ≤ r.1 + l.1 + 1 then
        if h2 : r.1 + l.1 + 1 < N + N' then z (⟨r.1 + l.1 + 1 - N', by omega⟩, l) else 0
      else 0 := by unfold psiMatrixOfParam; rfl

@[simp]
lemma psiMatrixOfParam_apply {N N' : ℕ} (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (r : Fin (N + N')) (l : Fin N') :
    psiMatrixOfParam z r l =
      if h1 : N' ≤ r.1 + l.1 + 1 then
        if h2 : r.1 + l.1 + 1 < N + N' then z (⟨r.1 + l.1 + 1 - N', by omega⟩, l) else 0
      else 0 := by unfold psiMatrixOfParam; rfl

/-- Extracts the `N * N'` causal finite-memory kernel vector in
`EuclideanSpace ℝ (Fin N × Fin N')` from a `(N + N') × N'` lag-rearranged matrix `Ψ`. -/
noncomputable def paramOfPsiMatrix {N N' : ℕ}
    (Ψ : Matrix (Fin (N + N')) (Fin N') ℝ) : EuclideanSpace ℝ (Fin N × Fin N') :=
  WithLp.toLp 2 fun p ↦ Ψ ⟨(N' + p.1.1) - (p.2.1 + 1), by omega⟩ p.2

/-- Definitional unfolding of `paramOfPsiMatrix`. -/
lemma paramOfPsiMatrix_def {N N' : ℕ} (Ψ : Matrix (Fin (N + N')) (Fin N') ℝ) :
    paramOfPsiMatrix Ψ = WithLp.toLp 2 fun p ↦ Ψ ⟨(N' + p.1.1) - (p.2.1 + 1), by omega⟩ p.2 := by
  unfold paramOfPsiMatrix; rfl

@[simp]
lemma paramOfPsiMatrix_apply {N N' : ℕ} (Ψ : Matrix (Fin (N + N')) (Fin N') ℝ)
    (p : Fin N × Fin N') :
    paramOfPsiMatrix Ψ p = Ψ ⟨(N' + p.1.1) - (p.2.1 + 1), by omega⟩ p.2 := by
  unfold paramOfPsiMatrix; rfl

/-- Entry evaluation of `psiMatrixOfParam` at the causal source row corresponding to horizon index
`t : Fin N` and lag `l : Fin N'`. -/
lemma psiMatrixOfParam_causal_entry {N N' : ℕ} (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (t : Fin N) (l : Fin N') :
    psiMatrixOfParam z ⟨(N' + t.1) - (l.1 + 1), by omega⟩ l = z (t, l) := by
  have h1 : N' ≤ ((N' + t.1) - (l.1 + 1)) + l.1 + 1 := by omega
  have h2 : ((N' + t.1) - (l.1 + 1)) + l.1 + 1 < N + N' := by omega
  have hidx : (⟨((N' + t.1) - (l.1 + 1)) + l.1 + 1 - N', by omega⟩ : Fin N) = t :=
    Fin.ext (by dsimp only; omega)
  simp [psiMatrixOfParam_apply, h1, h2, hidx]

/-- `paramOfPsiMatrix` is a left inverse to `psiMatrixOfParam` on the full `N * N'` parameter
space. -/
@[simp]
theorem paramOfPsiMatrix_psiMatrixOfParam {N N' : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    paramOfPsiMatrix (psiMatrixOfParam z) = z := by
  ext ⟨t, l⟩; exact psiMatrixOfParam_causal_entry z t l

/-- On the middle-chunk rows `r` satisfying `N' ≤ r.1 + 1` and `r.1 < N` (comprising `N - N' + 1`
full rows whenever `1 ≤ N' ≤ N`), every column `l : Fin N'` of `psiMatrixOfParam z` lies inside the
estimable causal parallelogram. -/
theorem psiMatrixOfParam_middleChunk {N N' : ℕ} (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (r : Fin (N + N')) (hr_lo : N' ≤ r.1 + 1) (hr_hi : r.1 < N) (l : Fin N') :
    psiMatrixOfParam z r l = z (⟨r.1 + l.1 + 1 - N', by omega⟩, l) := by
  have h1 : N' ≤ r.1 + l.1 + 1 := by omega
  have h2 : r.1 + l.1 + 1 < N + N' := by omega
  simp [psiMatrixOfParam_apply, h1, h2]

end KernelMatrixReparam

/-! ### 2. Extended-Horizon Binary Features, Parametric Intensity, and Log-Likelihood -/

section FeaturesAndLikelihood

/-- Extended-trajectory index `⟨(N' + t.1) - (l.1 + 1), _⟩ : Fin (N' + N)` of the historical step at
lag `l.1 + 1 ∈ {1, ..., N'}` preceding horizon step `t : Fin N`. -/
def lagSourceIdx {N N' : ℕ} (t : Fin N) (l : Fin N') : Fin (N' + N) :=
  ⟨(N' + t.1) - (l.1 + 1), by omega⟩

@[simp]
lemma lagSourceIdx_val {N N' : ℕ} (t : Fin N) (l : Fin N') :
    (lagSourceIdx t l).1 = (N' + t.1) - (l.1 + 1) := by unfold lagSourceIdx; rfl

/-- Extended-trajectory index `⟨N' + t.1, _⟩ : Fin (N' + N)` corresponding to observed horizon step
`t : Fin N`. -/
def horizonIdx {N N' : ℕ} (t : Fin N) : Fin (N' + N) :=
  ⟨N' + t.1, Nat.add_lt_add_left t.2 N'⟩

@[simp]
lemma horizonIdx_val {N N' : ℕ} (t : Fin N) :
    (horizonIdx (N' := N') t).1 = N' + t.1 := by unfold horizonIdx; rfl

/-- Every lag source index strictly precedes its target horizon index `horizonIdx t`. -/
lemma lagSourceIdx_lt_horizonIdx {N N' : ℕ} (t : Fin N) (l : Fin N') :
    lagSourceIdx t l < horizonIdx t := by
  change (lagSourceIdx t l).1 < (horizonIdx t).1
  simp only [lagSourceIdx_val, horizonIdx_val]; omega

/-- For fixed horizon time `t`, the map `l ↦ lagSourceIdx t l` is injective on `Fin N'`. -/
lemma lagSourceIdx_injective {N N' : ℕ} (t : Fin N) :
    Function.Injective (lagSourceIdx (N' := N') t) := by
  intro l₁ l₂ h
  have hv : (lagSourceIdx t l₁).1 = (lagSourceIdx t l₂).1 := congrArg Fin.val h
  simp only [lagSourceIdx_val] at hv; ext; omega

/-- Squaring a `{0, 1}`-valued indicator leaves it unchanged. -/
@[simp]
lemma boolToReal_sq (b : Bool) : boolToReal b ^ 2 = boolToReal b := by cases b <;> simp

/-- Multiplying a `{0, 1}`-valued indicator by itself leaves it unchanged. -/
@[simp]
lemma boolToReal_mul_self (b : Bool) : boolToReal b * boolToReal b = boolToReal b := by
  cases b <;> simp

/-- Binary history feature vector `η_t ∈ ℝ^{N × N'}` supported on slice `{t} × Fin N'`, with entry
`y_{t - (l + 1)}` at `(t, l)` and `0` on all other time slices `t' ≠ t`. -/
noncomputable def timeOnlyEta {N N' : ℕ} (t : Fin N)
    (y : Fin (N' + N) → Bool) : EuclideanSpace ℝ (Fin N × Fin N') :=
  WithLp.toLp 2 fun p ↦ if p.1 = t then boolToReal (y (lagSourceIdx t p.2)) else 0

/-- Definitional unfolding of `timeOnlyEta`. -/
lemma timeOnlyEta_def {N N' : ℕ} (t : Fin N) (y : Fin (N' + N) → Bool) :
    timeOnlyEta t y =
      WithLp.toLp 2 fun p ↦ if p.1 = t then boolToReal (y (lagSourceIdx t p.2)) else 0 := by
  unfold timeOnlyEta; rfl

@[simp]
lemma timeOnlyEta_apply {N N' : ℕ} (t : Fin N) (y : Fin (N' + N) → Bool)
    (p : Fin N × Fin N') :
    timeOnlyEta t y p = if p.1 = t then boolToReal (y (lagSourceIdx t p.2)) else 0 := by
  unfold timeOnlyEta; rfl

/-- Inner product `⟪timeOnlyEta t y, z⟫` equals the finite-memory sum
`∑_{l < N'} y_{t - (l + 1)} * z (t, l)`. -/
theorem inner_timeOnlyEta_eq {N N' : ℕ} (t : Fin N) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    inner ℝ (timeOnlyEta t y) z =
      ∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) * z (t, l) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single t]
  · exact Finset.sum_congr rfl fun l _ ↦ by simp [timeOnlyEta_apply, mul_comm]
  · exact fun t' _ ht' ↦ Finset.sum_eq_zero fun l _ ↦ by simp [timeOnlyEta_apply, ht']
  · exact fun ht ↦ absurd (Finset.mem_univ t) ht

/-- Symmetric inner-product identity `⟪z, timeOnlyEta t y⟫`. -/
theorem inner_eq_timeOnlyEta {N N' : ℕ} (t : Fin N) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    inner ℝ z (timeOnlyEta t y) =
      ∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) * z (t, l) := by
  rw [real_inner_comm, inner_timeOnlyEta_eq]

/-- Feature vectors `timeOnlyEta t y` and `timeOnlyEta t' y` at distinct horizon steps `t ≠ t'` are
orthogonal in `EuclideanSpace ℝ (Fin N × Fin N')`. -/
theorem inner_timeOnlyEta_of_ne {N N' : ℕ} {t t' : Fin N} (hne : t ≠ t')
    (y : Fin (N' + N) → Bool) :
    inner ℝ (timeOnlyEta t y) (timeOnlyEta t' y) = 0 := by
  rw [inner_timeOnlyEta_eq]
  exact Finset.sum_eq_zero fun l _ ↦ by simp [timeOnlyEta_apply, hne]

/-- Squared Euclidean norm of `timeOnlyEta t y` equals the number of historical events in the
preceding `N'` steps `[t - N', t - 1]`. -/
theorem norm_sq_timeOnlyEta {N N' : ℕ} (t : Fin N) (y : Fin (N' + N) → Bool) :
    ‖timeOnlyEta t y‖ ^ 2 = ∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) := by
  rw [← real_inner_self_eq_norm_sq, inner_timeOnlyEta_eq]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [timeOnlyEta_apply]

/-- `timeOnlyEta t y` depends only on trajectory coordinates strictly prior to `horizonIdx t`. -/
lemma timeOnlyEta_causal {N N' : ℕ} (t : Fin N) {y y' : Fin (N' + N) → Bool}
    (hy : ∀ i < horizonIdx t, y i = y' i) :
    timeOnlyEta t y = timeOnlyEta t y' := by
  ext ⟨t', l⟩
  simp only [timeOnlyEta_apply]
  split_ifs with ht
  · rw [hy (lagSourceIdx t l) (lagSourceIdx_lt_horizonIdx t l)]
  · rfl

/-- Parametric conditional intensity `Λ_t(z) = μ + ⟪η_t, z⟫` at horizon step `t : Fin N`. -/
noncomputable def timeOnlyParamIntensity {N N' : ℕ} (μ : ℝ) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) (t : Fin N) : ℝ :=
  μ + inner ℝ (timeOnlyEta t y) z

/-- Definitional unfolding of `timeOnlyParamIntensity`. -/
lemma timeOnlyParamIntensity_def {N N' : ℕ} (μ : ℝ) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) (t : Fin N) :
    timeOnlyParamIntensity μ y z t = μ + inner ℝ (timeOnlyEta t y) z := by
  unfold timeOnlyParamIntensity; rfl

@[simp]
lemma timeOnlyParamIntensity_zero {N N' : ℕ} (μ : ℝ) (y : Fin (N' + N) → Bool) (t : Fin N) :
    timeOnlyParamIntensity μ y (0 : EuclideanSpace ℝ (Fin N × Fin N')) t = μ := by
  simp [timeOnlyParamIntensity_def]

/-- Linearity of `timeOnlyParamIntensity` in differences of the kernel parameter `z`. -/
lemma timeOnlyParamIntensity_sub {N N' : ℕ} (μ : ℝ) (y : Fin (N' + N) → Bool)
    (z z' : EuclideanSpace ℝ (Fin N × Fin N')) (t : Fin N) :
    timeOnlyParamIntensity μ y z t - timeOnlyParamIntensity μ y z' t =
      inner ℝ (timeOnlyEta t y) (z - z') := by
  simp only [timeOnlyParamIntensity_def, inner_sub_right]; ring

/-- `timeOnlyParamIntensity μ y z t` depends only on trajectory coordinates strictly prior to
`horizonIdx t`. -/
lemma timeOnlyParamIntensity_causal {N N' : ℕ} (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) (t : Fin N) {y y' : Fin (N' + N) → Bool}
    (hy : ∀ i < horizonIdx t, y i = y' i) :
    timeOnlyParamIntensity μ y z t = timeOnlyParamIntensity μ y' z t := by
  simp only [timeOnlyParamIntensity_def, timeOnlyEta_causal t hy]

/-- Single-trajectory Bernoulli log-likelihood `ℓ(z)` over horizon steps `t : Fin N` with `N'`
historical warm-up steps. -/
noncomputable def timeOnlyTrajLogLikelihood {N N' : ℕ} (h μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) : ℝ :=
  ∑ t : Fin N, (-(1 - boolToReal (y (horizonIdx t))) * h * timeOnlyParamIntensity μ y z t +
    boolToReal (y (horizonIdx t)) * Real.log (1 - Real.exp (-h * timeOnlyParamIntensity μ y z t)))

/-- Definitional unfolding of `timeOnlyTrajLogLikelihood`. -/
lemma timeOnlyTrajLogLikelihood_def {N N' : ℕ} (h μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyTrajLogLikelihood h μ y z =
      ∑ t : Fin N, (-(1 - boolToReal (y (horizonIdx t))) * h * timeOnlyParamIntensity μ y z t +
        boolToReal (y (horizonIdx t)) *
          Real.log (1 - Real.exp (-h * timeOnlyParamIntensity μ y z t))) := by
  unfold timeOnlyTrajLogLikelihood; rfl

/-- Agreement between `timeOnlyTrajLogLikelihood` and `bernoulliLogLikelihood` restricted to the
horizon trajectory `t ↦ y (horizonIdx t)`. -/
theorem timeOnlyTrajLogLikelihood_eq_bernoulliLogLikelihood {N N' : ℕ} (h μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyTrajLogLikelihood h μ y z =
      bernoulliLogLikelihood h (fun t ↦ y (horizonIdx t)) (timeOnlyParamIntensity μ y z) := by
  unfold timeOnlyTrajLogLikelihood; rfl

/-- Empirical averaged log-likelihood `L(z) = (1 / M) ∑_{m < M} ℓ^{(m)}(z)` across `M`
trajectories. -/
noncomputable def timeOnlyAvgLogLikelihood {N N' M : ℕ} (h μ : ℝ)
    (ys : Fin M → Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, timeOnlyTrajLogLikelihood h μ (ys m) z

/-- Definitional unfolding of `timeOnlyAvgLogLikelihood`. -/
lemma timeOnlyAvgLogLikelihood_def {N N' M : ℕ} (h μ : ℝ)
    (ys : Fin M → Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyAvgLogLikelihood h μ ys z =
      (1 / (M : ℝ)) * ∑ m : Fin M, timeOnlyTrajLogLikelihood h μ (ys m) z := by
  unfold timeOnlyAvgLogLikelihood; rfl

end FeaturesAndLikelihood

/-! ### 3. Exponential Link Estimates and Causal Conditional Expectation Identities -/

section LinkAndTowerHelpers

/-- Monotonicity of the GLM link function `glmLink`. -/
lemma monotone_glmLink : Monotone glmLink := strictMono_glmLink.monotone

/-- Elementary lower bound `x * exp(-x) ≤ 1 - exp(-x)` (`glmLink x`) for all `x : ℝ`. -/
lemma mul_exp_neg_le_glmLink (x : ℝ) : x * Real.exp (-x) ≤ glmLink x := by
  rw [glmLink_apply]
  have hmul := mul_le_mul_of_nonneg_right
    (show x ≤ Real.exp x - 1 by linarith [Real.add_one_le_exp x]) (Real.exp_pos (-x)).le
  have hid : (Real.exp x - 1) * Real.exp (-x) = 1 - Real.exp (-x) := by
    rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- Elementary upper bound `glmLink x = 1 - exp(-x) ≤ x` for all `x : ℝ`. -/
lemma glmLink_le_self (x : ℝ) : glmLink x ≤ x := by
  rw [glmLink_apply]; linarith [Real.add_one_le_exp (-x)]

/-- Upper bound `glmLink x ≤ 1` for all `x : ℝ`. -/
lemma glmLink_le_one (x : ℝ) : glmLink x ≤ 1 := by rw [glmLink_apply]; linarith [Real.exp_pos (-x)]

/-- Nonnegativity `0 ≤ glmLink x` for `0 ≤ x`. -/
lemma glmLink_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ glmLink x := by
  rw [glmLink_apply]; linarith [Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]

/-- Strict positivity `0 < glmLink x` for `0 < x`. -/
lemma glmLink_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < glmLink x := by
  rw [glmLink_apply]; linarith [Real.exp_lt_one_iff.mpr (show -x < 0 by linarith)]

/-- Combined upper bound `glmLink x ≤ min x 1` for all `x : ℝ`. -/
lemma glmLink_le_min_one (x : ℝ) : glmLink x ≤ min x 1 :=
  le_min (glmLink_le_self x) (glmLink_le_one x)

/-- Bochner integral over `bernoulliProcessMeasure` equals the finite trajectory-weighted sum. -/
lemma integral_bernoulliProcessMeasure_eq_sum {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : ℝ) (hh : 0 ≤ h) (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (hΛ : ∀ t y, 0 ≤ Λ t y) (f : (Fin M → Bool) → E) :
    ∫ y, f y ∂(bernoulliProcessMeasure h hh Λ hcausal hΛ) =
      ∑ y : Fin M → Bool, trajWeight h Λ y • f y := by
  change ∫ y, f y ∂(bernoulliProcessPMF h hh Λ hcausal hΛ).toMeasure = _
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [bernoulliProcessPMF_apply, ENNReal.toReal_ofReal (trajWeight_nonneg hh hΛ y)]

/-- Singleton measure under `bernoulliProcessMeasure` in `ℝ` equals `trajWeight`. -/
lemma bernoulliProcessMeasure_real_singleton {M : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (hΛ : ∀ t y, 0 ≤ Λ t y) (y : Fin M → Bool) :
    (bernoulliProcessMeasure h hh Λ hcausal hΛ).real {y} = trajWeight h Λ y := by
  change ((bernoulliProcessPMF h hh Λ hcausal hΛ).toMeasure {y}).toReal = _
  rw [(bernoulliProcessPMF h hh Λ hcausal hΛ).toMeasure_apply_singleton y MeasurableSet.of_discrete,
    bernoulliProcessPMF_apply, ENNReal.toReal_ofReal (trajWeight_nonneg hh hΛ y)]

/-- Tower law identity for causal vector-valued weights under `bernoulliProcessMeasure`: if
`g : (Fin M → Bool) → E` depends only on coordinates strictly before `s`, then
`∫ y, boolToReal (y s) • g y ∂P_star = ∫ y, glmLink (h * Λ s y) • g y ∂P_star`. -/
theorem integral_boolToReal_smul_of_causal {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : ℝ) (hh : 0 ≤ h) (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (hΛ : ∀ t y, 0 ≤ Λ t y) (s : Fin M) (g : (Fin M → Bool) → E)
    (hg : ∀ y y', (∀ i < s, y i = y' i) → g y = g y') :
    ∫ y, boolToReal (y s) • g y ∂(bernoulliProcessMeasure h hh Λ hcausal hΛ) =
      ∫ y, glmLink (h * Λ s y) • g y ∂(bernoulliProcessMeasure h hh Λ hcausal hΛ) := by
  let pref : (Fin M → Bool) → (Fin s.1 → Bool) := fun y i ↦ y ⟨i.1, lt_trans i.2 s.2⟩
  let extU : (Fin s.1 → Bool) → (Fin M → Bool) :=
    fun u j ↦ if hj : j.1 < s.1 then u ⟨j.1, hj⟩ else false
  have hpart : ∀ (φ : (Fin M → Bool) → E) (y : Fin M → Bool),
      φ y = ∑ u : Fin s.1 → Bool, (pref ⁻¹' {u}).indicator φ y := by
    intro φ y
    rw [Finset.sum_eq_single (pref y)]
    · simp
    · intro u _ hu
      have hnot : y ∉ pref ⁻¹' {u} := by simp [Set.mem_preimage, hu.symm]
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [funext (hpart (fun y ↦ boolToReal (y s) • g y)),
    funext (hpart (fun y ↦ glmLink (h * Λ s y) • g y)),
    integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
    integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hg_const : ∀ y ∈ pref ⁻¹' {u}, g y = g (extU u) := by
    intro y hy
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
    refine hg y (extU u) fun i hi ↦ ?_
    have hi' : pref y ⟨i.1, hi⟩ = u ⟨i.1, hi⟩ := congrFun hy ⟨i.1, hi⟩
    simpa [pref, extU, hi] using hi'
  have hind₁ : (pref ⁻¹' {u}).indicator (fun y ↦ boolToReal (y s) • g y) =
      fun y ↦ ((pref ⁻¹' {u}).indicator (fun y ↦ boolToReal (y s)) y) • g (extU u) := by
    ext y; by_cases hy : y ∈ pref ⁻¹' {u} <;> simp [hy, hg_const y]
  have hind₂ : (pref ⁻¹' {u}).indicator (fun y ↦ glmLink (h * Λ s y) • g y) =
      fun y ↦ ((pref ⁻¹' {u}).indicator (fun y ↦ glmLink (h * Λ s y)) y) • g (extU u) := by
    ext y; by_cases hy : y ∈ pref ⁻¹' {u} <;> simp [hy, hg_const y]
  rw [hind₁, hind₂, integral_smul_const, integral_smul_const]
  congr 1
  rw [integral_indicator MeasurableSet.of_discrete, integral_indicator MeasurableSet.of_discrete]
  have hs_meas : MeasurableSet[historyFiltration M s] (pref ⁻¹' {u}) :=
    ⟨{u}, MeasurableSet.of_discrete, rfl⟩
  have hce := condExp_timeOnlyBernoulli_eq_link h hh Λ hcausal hΛ s
  rw [← setIntegral_condExp (historyFiltration_le M s) Integrable.of_finite hs_meas]
  exact setIntegral_congr_ae MeasurableSet.of_discrete (hce.mono fun _ hxy _ ↦ hxy)

/-- Scalar causal tower identity under `bernoulliProcessMeasure`: if `g` depends only on
coordinates strictly before `s`, then
`∫ y, boolToReal (y s) * g y ∂P_star = ∫ y, glmLink (h * Λ s y) * g y ∂P_star`. -/
theorem integral_boolToReal_mul_of_causal {M : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (hΛ : ∀ t y, 0 ≤ Λ t y) (s : Fin M) (g : (Fin M → Bool) → ℝ)
    (hg : ∀ y y', (∀ i < s, y i = y' i) → g y = g y') :
    ∫ y, boolToReal (y s) * g y ∂(bernoulliProcessMeasure h hh Λ hcausal hΛ) =
      ∫ y, glmLink (h * Λ s y) * g y ∂(bernoulliProcessMeasure h hh Λ hcausal hΛ) :=
  integral_boolToReal_smul_of_causal h hh Λ hcausal hΛ s g hg

end LinkAndTowerHelpers

/-! ### 4. Physical Intensity Assumptions and Strict Trajectory Positivity -/

section PhysicalIntensity

/-- Standing physical-intensity assumption on the true conditional intensity process `ΛStar` over
the extended grid `Fin (N' + N)` (historical steps `0 .. N' - 1` followed by horizon steps
`N' .. N' + N - 1`). -/
structure PhysicalTrueIntensity (N N' : ℕ) (h μ b B : ℝ)
    (ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ) : Prop where
  /-- Strictly positive grid step size `h > 0`. -/
  h_pos : 0 < h
  /-- Strictly positive physical intensity lower bound `b > 0`. -/
  b_pos : 0 < b
  /-- Ordering `b ≤ B` between lower and upper physical intensity bounds. -/
  b_le_B : b ≤ B
  /-- Strict causality of `ΛStar` with respect to past binary observations. -/
  causal : ∀ s y y', (∀ i < s, y i = y' i) → ΛStar s y = ΛStar s y'
  /-- Nonnegativity of `ΛStar` ensuring a well-defined constructive Bernoulli process law. -/
  nonneg : ∀ s y, 0 ≤ ΛStar s y
  /-- At the initial grid step `-N' + 1` (index `0`), there is no prior history so `ΛStar` equals
  the baseline intensity `μ`. -/
  init_eq_mu : ∀ (h0 : 0 < N' + N) (y : Fin (N' + N) → Bool), ΛStar ⟨0, h0⟩ y = μ
  /-- Almost-sure physical bounds `b ≤ ΛStar s y ≤ B` under the constructive Bernoulli law. -/
  ae_mem_Icc : ∀ s : Fin (N' + N),
    ∀ᵐ y ∂(bernoulliProcessMeasure h h_pos.le ΛStar causal nonneg),
      b ≤ ΛStar s y ∧ ΛStar s y ≤ B

/-- True constructive Bernoulli trajectory probability measure associated with
`PhysicalTrueIntensity`. -/
noncomputable def PhysicalTrueIntensity.measure {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) : Measure (Fin (N' + N) → Bool) :=
  bernoulliProcessMeasure h H.h_pos.le ΛStar H.causal H.nonneg

/-- Definitional unfolding of `PhysicalTrueIntensity.measure`. -/
lemma PhysicalTrueIntensity.measure_def {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) :
    H.measure = bernoulliProcessMeasure h H.h_pos.le ΛStar H.causal H.nonneg := by
  unfold PhysicalTrueIntensity.measure; rfl

/-- `H.measure` is a probability measure on `Fin (N' + N) → Bool`. -/
instance PhysicalTrueIntensity.isProbabilityMeasure {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) : IsProbabilityMeasure H.measure := by
  rw [H.measure_def]
  infer_instance

/-- Full physical-intensity assumption on both the true intensity `ΛStar` and the compact convex
parameter domain `Θ_K ⊆ EuclideanSpace ℝ (Fin N × Fin N')` containing the true parameter `zStar`. -/
structure PhysicalIntensityAssumption (N N' : ℕ) (h μ b B : ℝ)
    (ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ)
    (Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N')))
    (zStar : EuclideanSpace ℝ (Fin N × Fin N')) : Prop
    extends PhysicalTrueIntensity N N' h μ b B ΛStar where
  /-- Nonemptiness of the parameter constraint set `Θ_K`. -/
  domain_nonempty : Θ_K.Nonempty
  /-- Compactness of the parameter constraint set `Θ_K`. -/
  domain_compact : IsCompact Θ_K
  /-- Convexity of the parameter constraint set `Θ_K`. -/
  domain_convex : Convex ℝ Θ_K
  /-- Membership of the true kernel parameter `zStar ∈ Θ_K`. -/
  zStar_mem : zStar ∈ Θ_K
  /-- Consistency of `ΛStar` on horizon steps `t : Fin N` with
  `timeOnlyParamIntensity μ y zStar`. -/
  horizon_eq_zStar : ∀ (t : Fin N) (y : Fin (N' + N) → Bool),
    ΛStar (horizonIdx t) y = timeOnlyParamIntensity μ y zStar t
  /-- Almost-sure physical bounds `b ≤ Λ_t(z) ≤ B` for every `z ∈ Θ_K` and horizon step `t`. -/
  ae_param_mem_Icc : ∀ z ∈ Θ_K, ∀ t : Fin N,
    ∀ᵐ y ∂(toPhysicalTrueIntensity.measure),
      b ≤ timeOnlyParamIntensity μ y z t ∧ timeOnlyParamIntensity μ y z t ≤ B

lemma PhysicalTrueIntensity.B_pos {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) : 0 < B :=
  lt_of_lt_of_le H.b_pos H.b_le_B

/-- When the extended grid is nonempty (`0 < N' + N`), the baseline intensity satisfies
`b ≤ μ ∧ μ ≤ B`. -/
theorem PhysicalTrueIntensity.mu_mem_Icc {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) (h0 : 0 < N' + N) :
    b ≤ μ ∧ μ ≤ B := by
  have hae : ∀ᵐ y ∂H.measure, b ≤ μ ∧ μ ≤ B := by
    filter_upwards [H.ae_mem_Icc ⟨0, h0⟩] with y hy
    simpa [H.init_eq_mu h0 y] using hy
  exact hae.exists.choose_spec

private lemma prob_inter_true_eq_integral {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (s : Fin (N' + N)) (A : Set (Fin (N' + N) → Bool))
    (hA : ∀ y y', (∀ i < s, y i = y' i) → (y ∈ A ↔ y' ∈ A)) :
    H.measure.real (A ∩ {y | y s = true}) =
      ∫ y, glmLink (h * ΛStar s y) * A.indicator 1 y ∂H.measure := by
  have hg_dep : ∀ y y', (∀ i < s, y i = y' i) →
      A.indicator (1 : (Fin (N' + N) → Bool) → ℝ) y =
        A.indicator (1 : (Fin (N' + N) → Bool) → ℝ) y' := by
    intro y y' hy
    by_cases hm : y ∈ A
    · simp [hm, (hA y y' hy).mp hm]
    · have hm' : y' ∉ A := fun h' ↦ hm ((hA y y' hy).mpr h')
      simp [hm, hm']
  have heq : H.measure.real (A ∩ {y | y s = true}) =
      ∫ y, boolToReal (y s) * A.indicator 1 y ∂H.measure := by
    rw [← integral_indicator_one (μ := H.measure) MeasurableSet.of_discrete]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hyA : y ∈ A <;> cases hys : y s <;> simp [hyA, hys]
  rw [heq, H.measure_def,
    integral_boolToReal_mul_of_causal h H.h_pos.le ΛStar H.causal H.nonneg s _ hg_dep]

private lemma prob_inter_false_eq_integral {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (s : Fin (N' + N)) (A : Set (Fin (N' + N) → Bool))
    (hA : ∀ y y', (∀ i < s, y i = y' i) → (y ∈ A ↔ y' ∈ A)) :
    H.measure.real (A ∩ {y | y s = false}) =
      ∫ y, Real.exp (-(h * ΛStar s y)) * A.indicator 1 y ∂H.measure := by
  have hg_dep : ∀ y y', (∀ i < s, y i = y' i) →
      A.indicator (1 : (Fin (N' + N) → Bool) → ℝ) y =
        A.indicator (1 : (Fin (N' + N) → Bool) → ℝ) y' := by
    intro y y' hy
    by_cases hm : y ∈ A
    · simp [hm, (hA y y' hy).mp hm]
    · have hm' : y' ∉ A := fun h' ↦ hm ((hA y y' hy).mpr h')
      simp [hm, hm']
  have heq : H.measure.real (A ∩ {y | y s = false}) =
      ∫ y, (1 - boolToReal (y s)) * A.indicator 1 y ∂H.measure := by
    rw [← integral_indicator_one (μ := H.measure) MeasurableSet.of_discrete]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hyA : y ∈ A <;> cases hys : y s <;> simp [hyA, hys]
  have hsplit : (∫ y, (1 - boolToReal (y s)) * A.indicator 1 y ∂H.measure) =
      (∫ y, A.indicator (1 : (Fin (N' + N) → Bool) → ℝ) y ∂H.measure) -
        ∫ y, boolToReal (y s) * A.indicator 1 y ∂H.measure := by
    rw [← integral_sub Integrable.of_finite Integrable.of_finite]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [heq, hsplit, H.measure_def,
    integral_boolToReal_mul_of_causal h H.h_pos.le ΛStar H.causal H.nonneg s _ hg_dep,
    ← H.measure_def, ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [glmLink_apply]
  ring

private lemma prob_inter_true_ge_on {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (s : Fin (N' + N)) (A : Set (Fin (N' + N) → Bool))
    (hA : ∀ y y', (∀ i < s, y i = y' i) → (y ∈ A ↔ y' ∈ A))
    (hΛ : ∀ y ∈ A, b ≤ ΛStar s y) :
    glmLink (h * b) * H.measure.real A ≤ H.measure.real (A ∩ {y | y s = true}) := by
  rw [prob_inter_true_eq_integral H s A hA]
  have hlo : (∫ y, glmLink (h * b) * A.indicator 1 y ∂H.measure) ≤
      ∫ y, glmLink (h * ΛStar s y) * A.indicator 1 y ∂H.measure := by
    refine integral_mono Integrable.of_finite Integrable.of_finite fun y ↦ ?_
    by_cases hyA : y ∈ A
    · simp only [hyA, indicator_of_mem, Pi.one_apply, mul_one]
      exact monotone_glmLink (mul_le_mul_of_nonneg_left (hΛ y hyA) H.h_pos.le)
    · simp [hyA]
  rwa [integral_const_mul, integral_indicator_one MeasurableSet.of_discrete] at hlo

private lemma prob_inter_false_ge_on {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (s : Fin (N' + N)) (A : Set (Fin (N' + N) → Bool))
    (hA : ∀ y y', (∀ i < s, y i = y' i) → (y ∈ A ↔ y' ∈ A))
    (hΛ : ∀ y ∈ A, ΛStar s y ≤ B) :
    Real.exp (-h * B) * H.measure.real A ≤ H.measure.real (A ∩ {y | y s = false}) := by
  rw [prob_inter_false_eq_integral H s A hA]
  have hlo : (∫ y, Real.exp (-h * B) * A.indicator 1 y ∂H.measure) ≤
      ∫ y, Real.exp (-(h * ΛStar s y)) * A.indicator 1 y ∂H.measure := by
    refine integral_mono Integrable.of_finite Integrable.of_finite fun y ↦ ?_
    by_cases hyA : y ∈ A
    · simp only [hyA, indicator_of_mem, Pi.one_apply, mul_one]
      exact Real.exp_le_exp.mpr (by nlinarith [hΛ y hyA, H.h_pos])
    · simp [hyA]
  rwa [integral_const_mul, integral_indicator_one MeasurableSet.of_discrete] at hlo

private def prefixCylinder (M k : ℕ) (hk : k ≤ M) (u : Fin k → Bool) : Set (Fin M → Bool) :=
  {y | ∀ i : Fin k, y ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = u i}

private lemma prefixCylinder_measure_real_pos {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) :
    ∀ (k : ℕ) (hk : k ≤ N' + N) (u : Fin k → Bool),
      0 < H.measure.real (prefixCylinder (N' + N) k hk u) := by
  intro k
  induction k with
  | zero =>
    intro hk u
    have huniv : prefixCylinder (N' + N) 0 hk u = Set.univ := by ext y; simp [prefixCylinder]
    rw [huniv, probReal_univ]
    exact one_pos
  | succ k ih =>
    intro hk u'
    have hk_lt : k < N' + N := Nat.lt_of_succ_le hk
    let u : Fin k → Bool := Fin.init u'
    let bit : Bool := u' (Fin.last k)
    let A := prefixCylinder (N' + N) k hk_lt.le u
    have hA_pos : 0 < H.measure.real A := ih hk_lt.le u
    have hA_ne : H.measure A ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hA_pos
    have hexists : ∃ y₀ ∈ A, b ≤ ΛStar ⟨k, hk_lt⟩ y₀ ∧ ΛStar ⟨k, hk_lt⟩ y₀ ≤ B := by
      by_contra hnone
      push Not at hnone
      have hsub : A ⊆ {y | ¬ (b ≤ ΛStar ⟨k, hk_lt⟩ y ∧ ΛStar ⟨k, hk_lt⟩ y ≤ B)} :=
        fun y hy hbB ↦ absurd hbB.2 (not_le.mpr (hnone y hy hbB.1))
      exact hA_ne (measure_mono_null hsub (H.ae_mem_Icc ⟨k, hk_lt⟩))
    obtain ⟨y₀, hy₀A, hy₀_bB⟩ := hexists
    have hΛ_on_A : ∀ y ∈ A, b ≤ ΛStar ⟨k, hk_lt⟩ y ∧ ΛStar ⟨k, hk_lt⟩ y ≤ B := by
      intro y hyA
      have heq : ΛStar ⟨k, hk_lt⟩ y = ΛStar ⟨k, hk_lt⟩ y₀ :=
        H.causal ⟨k, hk_lt⟩ y y₀ fun i hi ↦ (hyA ⟨i.1, hi⟩).trans (hy₀A ⟨i.1, hi⟩).symm
      rwa [heq]
    have hA_dep : ∀ y y', (∀ i < (⟨k, hk_lt⟩ : Fin (N' + N)), y i = y' i) →
        (y ∈ A ↔ y' ∈ A) := by
      intro y y' hy
      simp only [A, prefixCylinder, Set.mem_ofPred_eq]
      exact forall_congr' fun i ↦ by rw [hy ⟨i.1, lt_of_lt_of_le i.2 hk_lt.le⟩ i.2]
    have hinter_eq : prefixCylinder (N' + N) (k + 1) hk u' =
        A ∩ {y | y ⟨k, hk_lt⟩ = bit} := by
      ext y
      simp only [prefixCylinder, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun hy ↦ ⟨fun i ↦ by simpa [u, Fin.init] using hy i.castSucc,
          by simpa [bit] using hy (Fin.last k)⟩,
        fun ⟨hy1, hy2⟩ i ↦ Fin.lastCases (by simpa [bit] using hy2)
          (fun j ↦ by simpa [u, Fin.init] using hy1 j) i⟩
    rw [hinter_eq]
    cases bit
    · exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hA_pos)
        (prob_inter_false_ge_on H ⟨k, hk_lt⟩ A hA_dep fun y hy ↦ (hΛ_on_A y hy).2)
    · exact lt_of_lt_of_le (mul_pos (glmLink_pos_of_pos (mul_pos H.h_pos H.b_pos)) hA_pos)
        (prob_inter_true_ge_on H ⟨k, hk_lt⟩ A hA_dep fun y hy ↦ (hΛ_on_A y hy).1)

/-- Under `PhysicalTrueIntensity`, every binary trajectory `y : Fin (N' + N) → Bool` has strictly
positive probability weight `0 < trajWeight h ΛStar y`. -/
theorem PhysicalTrueIntensity.trajWeight_pos {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) (y : Fin (N' + N) → Bool) :
    0 < trajWeight h ΛStar y := by
  have hcyl : prefixCylinder (N' + N) (N' + N) le_rfl y = {y} := by
    ext y'
    simp only [prefixCylinder, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
  have hpos := prefixCylinder_measure_real_pos H (N' + N) le_rfl y
  rwa [hcyl, H.measure_def, bernoulliProcessMeasure_real_singleton] at hpos

/-- Every singleton trajectory `{y}` has nonzero measure under `H.measure`. -/
theorem PhysicalTrueIntensity.measure_singleton_ne_zero {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) (y : Fin (N' + N) → Bool) :
    H.measure {y} ≠ 0 := by
  intro h0
  have hreal : H.measure.real {y} = 0 := by simp [Measure.real, h0]
  rw [H.measure_def, bernoulliProcessMeasure_real_singleton] at hreal
  exact (H.trajWeight_pos y).ne' hreal

/-- Any property holding `H.measure`-almost everywhere holds identically for every binary
trajectory `y : Fin (N' + N) → Bool`. -/
theorem PhysicalTrueIntensity.of_ae {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) {Q : (Fin (N' + N) → Bool) → Prop}
    (hae : ∀ᵐ y ∂H.measure, Q y) (y : Fin (N' + N) → Bool) : Q y := by
  by_contra hnot
  have hsub : ({y} : Set (Fin (N' + N) → Bool)) ⊆ {y' | ¬ Q y'} := by
    intro y' hy'
    rw [Set.mem_singleton_iff] at hy'
    exact hy' ▸ hnot
  exact H.measure_singleton_ne_zero y (measure_mono_null hsub hae)

/-- Under `PhysicalTrueIntensity`, the physical intensity bounds `b ≤ ΛStar s y ∧ ΛStar s y ≤ B`
hold pointwise for all `s : Fin (N' + N)` and all realizations `y : Fin (N' + N) → Bool`. -/
theorem PhysicalTrueIntensity.mem_Icc_everywhere {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (s : Fin (N' + N)) (y : Fin (N' + N) → Bool) :
    b ≤ ΛStar s y ∧ ΛStar s y ≤ B :=
  H.of_ae (H.ae_mem_Icc s) y

/-- Under `PhysicalIntensityAssumption`, the parametric model intensity bounds
`b ≤ timeOnlyParamIntensity μ y z t ∧ timeOnlyParamIntensity μ y z t ≤ B` hold pointwise for every
`z ∈ Θ_K`, every horizon step `t : Fin N`, and every trajectory `y : Fin (N' + N) → Bool`. -/
theorem PhysicalIntensityAssumption.paramIntensity_mem_Icc {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar)
    {z : EuclideanSpace ℝ (Fin N × Fin N')} (hz : z ∈ Θ_K)
    (t : Fin N) (y : Fin (N' + N) → Bool) :
    b ≤ timeOnlyParamIntensity μ y z t ∧ timeOnlyParamIntensity μ y z t ≤ B :=
  H.toPhysicalTrueIntensity.of_ae (H.ae_param_mem_Icc z hz t) y

end PhysicalIntensity

/-! ### 5. Strict Positive Definiteness of Feature Covariance -/

section EtaPositivity

/-- Covariance positivity constant `ρ = (1 - exp(-h * b)) * exp(-h * B * (N' - 1))`. -/
noncomputable def etaPositivityRho (h b B : ℝ) (N' : ℕ) : ℝ :=
  (1 - Real.exp (-h * b)) * Real.exp (-h * B * ((N' : ℝ) - 1))

/-- Definitional unfolding of `etaPositivityRho`. -/
lemma etaPositivityRho_def (h b B : ℝ) (N' : ℕ) :
    etaPositivityRho h b B N' =
      (1 - Real.exp (-h * b)) * Real.exp (-h * B * ((N' : ℝ) - 1)) := by
  unfold etaPositivityRho; rfl

/-- `etaPositivityRho h b B N'` is strictly positive whenever `0 < h` and `0 < b`. -/
lemma etaPositivityRho_pos {h b : ℝ} (hh : 0 < h) (hb : 0 < b) (B : ℝ) (N' : ℕ) :
    0 < etaPositivityRho h b B N' := by
  rw [etaPositivityRho_def]
  have h1 : 0 < 1 - Real.exp (-h * b) := by
    have hp := glmLink_pos_of_pos (mul_pos hh hb)
    rw [glmLink_apply] at hp
    convert hp using 2; ring
  exact mul_pos h1 (Real.exp_pos _)

private def windowPrefixEvent (N' : ℕ) {N : ℕ} (t : Fin N) (targetIdx m : ℕ) :
    Set (Fin (N' + N) → Bool) :=
  {y | ∀ k : ℕ, (hk : k < m) → (hbound : t.1 + k < N' + N) →
    y ⟨t.1 + k, hbound⟩ = decide (t.1 + k = targetIdx)}

private lemma windowPrefixEvent_prob_ge {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (t : Fin N) (l₀ : Fin N') :
    ∀ (m : ℕ), m ≤ N' →
      ((if (lagSourceIdx t l₀).1 < t.1 + m then 1 - Real.exp (-h * b) else 1) *
        (Real.exp (-h * B)) ^
          (if (lagSourceIdx t l₀).1 < t.1 + m then m - 1 else m)) ≤
        H.measure.real (windowPrefixEvent N' t (lagSourceIdx t l₀).1 m) := by
  intro m
  induction m with
  | zero =>
    intro _
    have hnot : ¬ ((lagSourceIdx t l₀).1 < t.1) := by simp only [lagSourceIdx_val]; omega
    have huniv : windowPrefixEvent N' t (lagSourceIdx t l₀).1 0 = Set.univ := by
      ext y; simp [windowPrefixEvent]
    rw [huniv, probReal_univ]
    simp only [add_zero, hnot, ↓reduceIte, pow_zero, mul_one, le_rfl]
  | succ m ih =>
    intro hm
    have hprev := ih (Nat.le_of_succ_le hm)
    have hbound_m : t.1 + m < N' + N := by omega
    set s : Fin (N' + N) := ⟨t.1 + m, hbound_m⟩
    let A := windowPrefixEvent N' t (lagSourceIdx t l₀).1 m
    have hA_dep : ∀ y y', (∀ i < s, y i = y' i) → (y ∈ A ↔ y' ∈ A) := by
      intro y y' hy
      simp only [A, windowPrefixEvent, Set.mem_ofPred_eq]
      refine forall_congr' fun k ↦ forall_congr' fun hk ↦ forall_congr' fun hkb ↦ ?_
      have hlt : (⟨t.1 + k, hkb⟩ : Fin (N' + N)) < s := by change t.1 + k < t.1 + m; omega
      rw [hy ⟨t.1 + k, hkb⟩ hlt]
    have hstep_set : windowPrefixEvent N' t (lagSourceIdx t l₀).1 (m + 1) =
        A ∩ {y | y s = decide (t.1 + m = (lagSourceIdx t l₀).1)} := by
      ext y
      simp only [windowPrefixEvent, A, Set.mem_inter_iff, Set.mem_ofPred_eq, s]
      refine ⟨fun hy ↦ ⟨fun k hk hkb ↦ hy k (Nat.lt_succ_of_lt hk) hkb,
          hy m (Nat.lt_succ_self m) hbound_m⟩,
        fun ⟨hy1, hy2⟩ k hk hkb ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hy1 k hlt hkb
      · exact hy2
    rw [hstep_set]
    have ht_le : t.1 ≤ (lagSourceIdx t l₀).1 := by simp only [lagSourceIdx_val]; omega
    have hfalse_step := prob_inter_false_ge_on H s A hA_dep
      fun y _ ↦ (H.mem_Icc_everywhere s y).2
    have htrue_step : (1 - Real.exp (-h * b)) * H.measure.real A ≤
        H.measure.real (A ∩ {y | y s = true}) := by
      have ht1 := prob_inter_true_ge_on H s A hA_dep fun y _ ↦ (H.mem_Icc_everywhere s y).1
      rwa [glmLink_apply, show -(h * b) = -h * b by ring] at ht1
    rcases lt_trichotomy (lagSourceIdx t l₀).1 (t.1 + m) with hlt | heq | hgt
    · have hlt' : (lagSourceIdx t l₀).1 < t.1 + (m + 1) := by omega
      have hdec : decide (t.1 + m = (lagSourceIdx t l₀).1) = false := decide_eq_false (by omega)
      rw [hdec]
      simp only [hlt, hlt', ↓reduceIte] at hprev ⊢
      have hmul := mul_le_mul_of_nonneg_left hprev (Real.exp_pos (-h * B)).le
      have hpow : Real.exp (-h * B) *
          ((1 - Real.exp (-h * b)) * Real.exp (-h * B) ^ (m - 1)) =
          (1 - Real.exp (-h * b)) * Real.exp (-h * B) ^ (m + 1 - 1) := by
        have hm1 : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [hm1, pow_succ]; ring
      linarith
    · have hlt' : (lagSourceIdx t l₀).1 < t.1 + (m + 1) := by omega
      have hnot : ¬ ((lagSourceIdx t l₀).1 < t.1 + m) := by omega
      have hdec : decide (t.1 + m = (lagSourceIdx t l₀).1) = true := decide_eq_true heq.symm
      rw [hdec]
      simp only [hnot, hlt', ↓reduceIte, one_mul, Nat.add_sub_cancel] at hprev ⊢
      have h1_pos : 0 ≤ 1 - Real.exp (-h * b) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [H.h_pos, H.b_pos]))
      linarith [mul_le_mul_of_nonneg_left hprev h1_pos]
    · have hnot : ¬ ((lagSourceIdx t l₀).1 < t.1 + m) := by omega
      have hnot' : ¬ ((lagSourceIdx t l₀).1 < t.1 + (m + 1)) := by omega
      have hdec : decide (t.1 + m = (lagSourceIdx t l₀).1) = false := decide_eq_false (by omega)
      rw [hdec]
      simp only [hnot, hnot', ↓reduceIte, one_mul] at hprev ⊢
      have hmul := mul_le_mul_of_nonneg_left hprev (Real.exp_pos (-h * B)).le
      have hpow : Real.exp (-h * B) * Real.exp (-h * B) ^ m = Real.exp (-h * B) ^ (m + 1) := by
        rw [pow_succ, mul_comm]
      linarith

/-- Per-time-step lag quadratic form lower bound: for any horizon step `t : Fin N` and lag weight
vector `w : Fin N' → ℝ`,
`etaPositivityRho h b B N' * ∑ l, (w l) ^ 2 ≤ ∫ y, (∑ l, y_{t - (l + 1)} * w l) ^ 2 ∂H.measure`. -/
theorem etaPositivityRho_mul_sum_sq_le_integral_lag {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) (t : Fin N) (w : Fin N' → ℝ) :
    etaPositivityRho h b B N' * (∑ l : Fin N', (w l) ^ 2) ≤
      ∫ y, (∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) * w l) ^ 2 ∂H.measure := by
  rcases Nat.eq_zero_or_pos N' with rfl | hN'
  · simp
  · let E_ev : Fin N' → Set (Fin (N' + N) → Bool) :=
      fun l₀ ↦ windowPrefixEvent N' t (lagSourceIdx t l₀).1 N'
    have hprob : ∀ l₀ : Fin N', etaPositivityRho h b B N' ≤ H.measure.real (E_ev l₀) := by
      intro l₀
      have hstep := windowPrefixEvent_prob_ge H t l₀ N' le_rfl
      have hlt : (lagSourceIdx t l₀).1 < t.1 + N' := by simp only [lagSourceIdx_val]; omega
      simp only [hlt, ↓reduceIte] at hstep
      have hpow_eq : Real.exp (-h * B) ^ (N' - 1) = Real.exp (-h * B * ((N' : ℝ) - 1)) := by
        rw [← Real.exp_nat_mul, Nat.cast_sub hN', Nat.cast_one]; ring_nf
      rwa [etaPositivityRho_def, ← hpow_eq]
    have hmem_bit : ∀ (l₀ l : Fin N') {y : Fin (N' + N) → Bool}, y ∈ E_ev l₀ →
        y (lagSourceIdx t l) = decide (l = l₀) := by
      intro l₀ l y hy
      have hk : N' - 1 - l.1 < N' := by omega
      have hkb : t.1 + (N' - 1 - l.1) < N' + N := by omega
      have hidx : (⟨t.1 + (N' - 1 - l.1), hkb⟩ : Fin (N' + N)) = lagSourceIdx t l :=
        Fin.ext (by simp only [lagSourceIdx_val]; omega)
      have hy_val := hy (N' - 1 - l.1) hk hkb
      rw [hidx] at hy_val
      have hiff : (t.1 + (N' - 1 - l.1) = (lagSourceIdx t l₀).1) ↔ l = l₀ := by
        simp only [lagSourceIdx_val, Fin.ext_iff]; omega
      rwa [decide_eq_decide.mpr hiff] at hy_val
    have heval : ∀ (l₀ : Fin N') {y : Fin (N' + N) → Bool}, y ∈ E_ev l₀ →
        (∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) * w l) ^ 2 = (w l₀) ^ 2 := by
      intro l₀ y hy
      have hsum : ∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) * w l = w l₀ := by
        rw [Finset.sum_eq_single l₀]
        · simp [hmem_bit l₀ l₀ hy]
        · intro l _ hl; simp [hmem_bit l₀ l hy, hl]
        · intro hm; exact absurd (Finset.mem_univ l₀) hm
      rw [hsum]
    have hdisj : ∀ l₁ l₂ : Fin N', l₁ ≠ l₂ → Disjoint (E_ev l₁) (E_ev l₂) := by
      intro l₁ l₂ hne
      rw [Set.disjoint_left]
      intro y hy1 hy2
      have h1 := hmem_bit l₁ l₁ hy1
      have h2 := hmem_bit l₂ l₁ hy2
      simp only [decide_true] at h1; simp only [hne, decide_false] at h2
      exact Bool.false_ne_true (h2.symm.trans h1)
    have hpt : ∀ y : Fin (N' + N) → Bool,
        (∑ l₀ : Fin N', (E_ev l₀).indicator (fun _ ↦ (w l₀) ^ 2) y) ≤
          (∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) * w l) ^ 2 := by
      intro y
      by_cases hex : ∃ l₀ : Fin N', y ∈ E_ev l₀
      · obtain ⟨l₀, hl₀⟩ := hex
        rw [Finset.sum_eq_single l₀]
        · simp [hl₀, heval l₀ hl₀]
        · intro l _ hl; simp [Set.disjoint_left.mp (hdisj l₀ l hl.symm) hl₀]
        · intro hm; exact absurd (Finset.mem_univ l₀) hm
      · push Not at hex
        rw [Finset.sum_eq_zero fun l₀ _ ↦ by simp [hex l₀]]
        exact sq_nonneg _
    have hint_mono := integral_mono (μ := H.measure) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)] at hint_mono
    have hsum_lo : etaPositivityRho h b B N' * (∑ l₀ : Fin N', (w l₀) ^ 2) ≤
        ∑ l₀ : Fin N', ∫ y, (E_ev l₀).indicator (fun _ ↦ (w l₀) ^ 2) y ∂H.measure := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l₀ _ ↦ ?_
      rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hprob l₀) (sq_nonneg _)
    exact hsum_lo.trans hint_mono

/-- Strict positive definiteness of the expected outer-product sum `𝔼[∑_{t < N} η_t ⊗ η_t]`:
for every `v : EuclideanSpace ℝ (Fin N × Fin N')`,
`etaPositivityRho h b B N' * ‖v‖ ^ 2 ≤ ∫ y, (∑ t, ⟪timeOnlyEta t y, v⟫ ^ 2) ∂H.measure`. -/
theorem etaPositivityRho_mul_norm_sq_le_integral {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (v : EuclideanSpace ℝ (Fin N × Fin N')) :
    etaPositivityRho h b B N' * ‖v‖ ^ 2 ≤
      ∫ y, (∑ t : Fin N, (inner ℝ (timeOnlyEta t y) v) ^ 2) ∂H.measure := by
  have hnorm : ‖v‖ ^ 2 = ∑ t : Fin N, ∑ l : Fin N', (v (t, l)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun l _ ↦ by simp
  rw [hnorm, Finset.mul_sum, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hrew : (fun y ↦ (inner ℝ (timeOnlyEta t y) v) ^ 2) =
      fun y ↦ (∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) * v (t, l)) ^ 2 :=
    funext fun y ↦ by rw [inner_timeOnlyEta_eq]
  rw [hrew]
  exact etaPositivityRho_mul_sum_sq_le_integral_lag H t (fun l ↦ v (t, l))

end EtaPositivity

/-! ### 6. Gradient Descent Field and Strong Convexity of Expected Negative Log-Likelihood -/
section GDStrongConvexity

/-- Per-trajectory negative log-likelihood gradient field
`F̂(z) = ∑_{t < N} (h / φ(h Λ_t(z))) * (φ(h Λ_t(z)) - y_t) • η_t`. -/
noncomputable def timeOnlyGDField {N N' : ℕ} (h μ : ℝ) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : EuclideanSpace ℝ (Fin N × Fin N') :=
  ∑ t : Fin N, ((h / glmLink (h * timeOnlyParamIntensity μ y z t)) *
    (glmLink (h * timeOnlyParamIntensity μ y z t) - boolToReal (y (horizonIdx t)))) •
    timeOnlyEta t y

/-- Definitional unfolding of `timeOnlyGDField`. -/
lemma timeOnlyGDField_def {N N' : ℕ} (h μ : ℝ) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyGDField h μ y z =
      ∑ t : Fin N, ((h / glmLink (h * timeOnlyParamIntensity μ y z t)) *
        (glmLink (h * timeOnlyParamIntensity μ y z t) - boolToReal (y (horizonIdx t)))) •
        timeOnlyEta t y := by unfold timeOnlyGDField; rfl

private lemma hasDerivAt_bernoulliNegLossTerm (h yt : ℝ) {u : ℝ} (hh : 0 < h) (hu : 0 < u) :
    HasDerivAt
      (fun v ↦ (1 - yt) * h * v - yt * Real.log (1 - Real.exp (-h * v)))
      ((h / glmLink (h * u)) * (glmLink (h * u) - yt)) u := by
  have hhu : 0 < h * u := mul_pos hh hu
  have hφ_eq : glmLink (h * u) = 1 - Real.exp (-h * u) := by
    rw [glmLink_apply]; congr 1; ring
  have hlink_pos : 0 < 1 - Real.exp (-h * u) := hφ_eq ▸ glmLink_pos_of_pos hhu
  have hlin_nh : HasDerivAt (fun v ↦ -h * v) (-h) u :=
    ((hasDerivAt_id u).const_mul (-h)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun v ↦ Real.exp (-h * v)) (-h * Real.exp (-h * u)) u :=
    hlin_nh.exp.congr_deriv (by ring)
  have h1sub : HasDerivAt (fun v ↦ 1 - Real.exp (-h * v)) (h * Real.exp (-h * u)) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub hexp).congr_deriv (by ring)
  have hlog : HasDerivAt (fun v ↦ Real.log (1 - Real.exp (-h * v)))
      ((h * Real.exp (-h * u)) / (1 - Real.exp (-h * u))) u :=
    h1sub.log hlink_pos.ne'
  have hlin : HasDerivAt (fun v ↦ (1 - yt) * h * v) ((1 - yt) * h) u :=
    ((hasDerivAt_id u).const_mul ((1 - yt) * h)).congr_deriv (by ring)
  have htot : HasDerivAt
      (fun v ↦ (1 - yt) * h * v - yt * Real.log (1 - Real.exp (-h * v)))
      ((1 - yt) * h - yt * ((h * Real.exp (-h * u)) / (1 - Real.exp (-h * u)))) u :=
    hlin.sub (hlog.const_mul yt)
  refine htot.congr_deriv ?_
  rw [hφ_eq]
  set E := Real.exp (-h * u)
  have hne : 1 - E ≠ 0 := hlink_pos.ne'
  field_simp [hne]
  ring

private lemma hasGradientAt_timeOnlyParamIntensity {N N' : ℕ} (μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) (t : Fin N) :
    HasGradientAt (fun z' ↦ timeOnlyParamIntensity μ y z' t) (timeOnlyEta t y) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N × Fin N')) (timeOnlyEta t y)
  have hsum : HasFDerivAt (fun z' ↦ μ + inner ℝ (timeOnlyEta t y) z') (0 + L) z :=
    (hasFDerivAt_const μ z).add L.hasFDerivAt
  rwa [zero_add] at hsum

private lemma hasFDerivAt_fun_sum {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Finset ι} {A : ι → E → F}
    {A' : ι → E →L[ℝ] F} {z : E} (h : ∀ i ∈ s, HasFDerivAt (A i) (A' i) z) :
    HasFDerivAt (fun z' ↦ ∑ i ∈ s, A i z') (∑ i ∈ s, A' i) z := by
  have hsum := HasFDerivAt.sum h
  have hfn : (∑ i ∈ s, A i) = fun z' ↦ ∑ i ∈ s, A i z' := by ext z'; simp
  rwa [hfn] at hsum

/-- Whenever `0 < h` and `0 < timeOnlyParamIntensity μ y z t` for all `t : Fin N`, the negative
single-trajectory log-likelihood `-timeOnlyTrajLogLikelihood h μ y` has gradient
`timeOnlyGDField h μ y z` at `z`. -/
theorem hasGradientAt_neg_timeOnlyTrajLogLikelihood {N N' : ℕ} {h : ℝ} (hh : 0 < h) (μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (hpos : ∀ t : Fin N, 0 < timeOnlyParamIntensity μ y z t) :
    HasGradientAt (fun z' ↦ -timeOnlyTrajLogLikelihood h μ y z')
      (timeOnlyGDField h μ y z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N × Fin N'))
  have hrew : (fun z' ↦ -timeOnlyTrajLogLikelihood h μ y z') =
      fun z' ↦ ∑ t : Fin N,
        ((1 - boolToReal (y (horizonIdx t))) * h * timeOnlyParamIntensity μ y z' t -
          boolToReal (y (horizonIdx t)) *
            Real.log (1 - Real.exp (-h * timeOnlyParamIntensity μ y z' t))) := by
    ext z'
    rw [timeOnlyTrajLogLikelihood_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hrew, timeOnlyGDField_def, map_sum D]
  refine hasFDerivAt_fun_sum fun t _ ↦ ?_
  have h1d := hasDerivAt_bernoulliNegLossTerm h (boolToReal (y (horizonIdx t))) hh (hpos t)
  have hcomp := h1d.comp_hasFDerivAt z (hasGradientAt_timeOnlyParamIntensity μ y z t).hasFDerivAt
  rwa [map_smul D]

/-- Gradient identity `∇ (-ℓ)(z) = timeOnlyGDField h μ y z` whenever `0 < h` and all horizon
intensities `Λ_t(z)` are strictly positive. -/
theorem timeOnlyGDField_eq_neg_gradient {N N' : ℕ} {h : ℝ} (hh : 0 < h) (μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (hpos : ∀ t : Fin N, 0 < timeOnlyParamIntensity μ y z t) :
    ∇ (fun z' ↦ -timeOnlyTrajLogLikelihood h μ y z') z = timeOnlyGDField h μ y z :=
  (hasGradientAt_neg_timeOnlyTrajLogLikelihood hh μ y z hpos).gradient

/-- Gradient of the multi-trajectory empirical negative log-likelihood
`-timeOnlyAvgLogLikelihood h μ ys` equals the trajectory average of `timeOnlyGDField`. -/
theorem hasGradientAt_neg_timeOnlyAvgLogLikelihood {N N' M : ℕ} {h : ℝ} (hh : 0 < h) (μ : ℝ)
    (ys : Fin M → Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (hpos : ∀ m t, 0 < timeOnlyParamIntensity μ (ys m) z t) :
    HasGradientAt (fun z' ↦ -timeOnlyAvgLogLikelihood h μ ys z')
      ((1 / (M : ℝ)) • ∑ m : Fin M, timeOnlyGDField h μ (ys m) z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N × Fin N'))
  have hrew : (fun z' ↦ -timeOnlyAvgLogLikelihood h μ ys z') =
      fun z' ↦ (1 / (M : ℝ)) * ∑ m : Fin M, (-timeOnlyTrajLogLikelihood h μ (ys m) z') := by
    ext z'; simp [timeOnlyAvgLogLikelihood_def, Finset.sum_neg_distrib]
  rw [hrew, map_smul D, map_sum D]
  exact (hasFDerivAt_fun_sum (s := Finset.univ) fun m _ ↦
    (hasGradientAt_neg_timeOnlyTrajLogLikelihood hh μ (ys m) z (hpos m)).hasFDerivAt).const_mul
    (1 / (M : ℝ))

/-- Expected negative log-likelihood strong-convexity modulus
`κ' = exp(-2 * h * b) * (b / B) ^ 2 * h ^ 2 * exp(-B * (h * N'))`. -/
noncomputable def gdStrongConvexKappa (h b B : ℝ) (N' : ℕ) : ℝ :=
  Real.exp (-2 * h * b) * (b / B) ^ 2 * h ^ 2 * Real.exp (-B * (h * (N' : ℝ)))

/-- Definitional unfolding of `gdStrongConvexKappa`. -/
lemma gdStrongConvexKappa_def (h b B : ℝ) (N' : ℕ) :
    gdStrongConvexKappa h b B N' =
      Real.exp (-2 * h * b) * (b / B) ^ 2 * h ^ 2 * Real.exp (-B * (h * (N' : ℝ))) := by
  unfold gdStrongConvexKappa; rfl

/-- Strict positivity of `gdStrongConvexKappa` under `0 < h`, `0 < b`, and `b ≤ B`. -/
lemma gdStrongConvexKappa_pos {h b B : ℝ} (hh : 0 < h) (hb : 0 < b) (hbB : b ≤ B) (N' : ℕ) :
    0 < gdStrongConvexKappa h b B N' := by
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  rw [gdStrongConvexKappa_def]
  positivity

private lemma convexOn_of_hasDerivAt2_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x ∈ D, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ D, HasDerivAt f' (f'' x) x)
    (hnonneg : ∀ x ∈ D, 0 ≤ f'' x) : ConvexOn ℝ D f :=
  convexOn_of_hasDerivWithinAt2_nonneg hD
    (fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf' x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ (hf'' x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hnonneg x (interior_subset hx))

private lemma hasDerivAt_gdSlopeTerm (h yt : ℝ) {u : ℝ} (hh : 0 < h) (hu : 0 < u) :
    HasDerivAt
      (fun v ↦ (h / glmLink (h * v)) * (glmLink (h * v) - yt))
      ((h ^ 2 * Real.exp (-h * u) / glmLink (h * u) ^ 2) * yt) u := by
  have hhu : 0 < h * u := mul_pos hh hu
  have hφ_pos : 0 < glmLink (h * u) := glmLink_pos_of_pos hhu
  have hopen : IsOpen {v : ℝ | 0 < v} := isOpen_lt continuous_const continuous_id
  have hev : (fun v ↦ (h / glmLink (h * v)) * (glmLink (h * v) - yt)) =ᶠ[𝓝 u]
      fun v ↦ h - yt * h * (glmLink (h * v))⁻¹ := by
    filter_upwards [hopen.mem_nhds hu] with v hv
    have hφv : glmLink (h * v) ≠ 0 := (glmLink_pos_of_pos (mul_pos hh hv)).ne'
    field_simp [hφv]
  have hlin : HasDerivAt (fun v ↦ -(h * v)) (-h) u :=
    (((hasDerivAt_id u).const_mul h).neg).congr_deriv (by ring)
  have hexp : HasDerivAt (fun v ↦ Real.exp (-(h * v))) (Real.exp (-h * u) * (-h)) u :=
    hlin.exp.congr_deriv (by rw [show -(h * u) = -h * u by ring])
  have hlink : HasDerivAt (fun v ↦ glmLink (h * v)) (h * Real.exp (-h * u)) u := by
    have h1 : HasDerivAt (fun v ↦ 1 - Real.exp (-(h * v))) (0 - Real.exp (-h * u) * (-h)) u :=
      (hasDerivAt_const u (1 : ℝ)).sub hexp
    exact h1.congr_deriv (by ring)
  have hinv : HasDerivAt (fun v ↦ (glmLink (h * v))⁻¹)
      (-(h * Real.exp (-h * u)) / glmLink (h * u) ^ 2) u :=
    hlink.inv hφ_pos.ne'
  have htot : HasDerivAt (fun v ↦ h - yt * h * (glmLink (h * v))⁻¹)
      (0 - (yt * h) * (-(h * Real.exp (-h * u)) / glmLink (h * u) ^ 2)) u :=
    (hasDerivAt_const u h).sub (hinv.const_mul (yt * h))
  exact (htot.congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma gdStrongConvexKappa_le_hessian_coeff {h b B : ℝ} (hh : 0 < h) (hb : 0 < b)
    (hbB : b ≤ B) (N' : ℕ) :
    gdStrongConvexKappa h b B N' ≤
      h ^ 2 * (Real.exp (-h * B) / glmLink (h * B) ^ 2) *
        glmLink (h * b) * etaPositivityRho h b B N' := by
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  have hhb : 0 < h * b := mul_pos hh hb
  have hhB : 0 < h * B := mul_pos hh hB
  have hφb_ge : h * b * Real.exp (-(h * b)) ≤ glmLink (h * b) := mul_exp_neg_le_glmLink (h * b)
  have hφB_pos : 0 < glmLink (h * B) := glmLink_pos_of_pos hhB
  have hφB_le : glmLink (h * B) ≤ h * B := glmLink_le_self (h * B)
  have hrho_eq : Real.exp (-h * B) * (glmLink (h * b) * etaPositivityRho h b B N') =
      glmLink (h * b) ^ 2 * Real.exp (-B * (h * (N' : ℝ))) := by
    rw [etaPositivityRho_def, glmLink_apply]
    have hexp_prod : Real.exp (-h * B) * Real.exp (-h * B * ((N' : ℝ) - 1)) =
        Real.exp (-B * (h * (N' : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    rw [show -h * b = -(h * b) by ring]
    calc Real.exp (-h * B) *
          ((1 - Real.exp (-(h * b))) *
            ((1 - Real.exp (-(h * b))) * Real.exp (-h * B * ((N' : ℝ) - 1))))
        = (1 - Real.exp (-(h * b))) ^ 2 *
            (Real.exp (-h * B) * Real.exp (-h * B * ((N' : ℝ) - 1))) := by ring
      _ = (1 - Real.exp (-(h * b))) ^ 2 * Real.exp (-B * (h * (N' : ℝ))) := by rw [hexp_prod]
  have hquot_ge : (h * b * Real.exp (-(h * b))) ^ 2 / (h * B) ^ 2 ≤
      glmLink (h * b) ^ 2 / glmLink (h * B) ^ 2 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hφb_ge 2) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hφB_pos.le hφB_le 2))
  have hquot_eq : (h * b * Real.exp (-(h * b))) ^ 2 / (h * B) ^ 2 =
      Real.exp (-2 * h * b) * (b / B) ^ 2 := by
    have hexp_sq : Real.exp (-(h * b)) ^ 2 = Real.exp (-2 * h * b) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (h * b * Real.exp (-(h * b))) ^ 2 / (h * B) ^ 2
        = Real.exp (-(h * b)) ^ 2 * ((h * b) ^ 2 / (h * B) ^ 2) := by ring
      _ = Real.exp (-2 * h * b) * (b / B) ^ 2 := by
          rw [hexp_sq]; congr 1; field_simp [hh.ne', hB.ne']
  rw [gdStrongConvexKappa_def]
  have hrhs_eq : h ^ 2 * (Real.exp (-h * B) / glmLink (h * B) ^ 2) *
      glmLink (h * b) * etaPositivityRho h b B N' =
      (glmLink (h * b) ^ 2 / glmLink (h * B) ^ 2) * h ^ 2 * Real.exp (-B * (h * (N' : ℝ))) := by
    calc h ^ 2 * (Real.exp (-h * B) / glmLink (h * B) ^ 2) *
          glmLink (h * b) * etaPositivityRho h b B N'
        = (Real.exp (-h * B) * (glmLink (h * b) * etaPositivityRho h b B N')) /
            glmLink (h * B) ^ 2 * h ^ 2 := by ring
      _ = (glmLink (h * b) ^ 2 * Real.exp (-B * (h * (N' : ℝ)))) /
            glmLink (h * B) ^ 2 * h ^ 2 := by rw [hrho_eq]
      _ = (glmLink (h * b) ^ 2 / glmLink (h * B) ^ 2) * h ^ 2 *
            Real.exp (-B * (h * (N' : ℝ))) := by ring
  rw [hrhs_eq, ← hquot_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hquot_ge (sq_nonneg h)) (Real.exp_pos _).le

/-- Under `PhysicalIntensityAssumption`, the expected negative single-trajectory log-likelihood
`z ↦ -∫ y, timeOnlyTrajLogLikelihood h μ y z ∂H.measure` is `gdStrongConvexKappa h b B N'`-strongly
convex on `Θ_K`. -/
theorem strongConvexOn_neg_expected_logLikelihood {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar) :
    StrongConvexOn Θ_K (gdStrongConvexKappa h b B N')
      (fun z ↦ -∫ y, timeOnlyTrajLogLikelihood h μ y z ∂H.toPhysicalTrueIntensity.measure) := by
  set P_star := H.toPhysicalTrueIntensity.measure
  set κ' := gdStrongConvexKappa h b B N'
  rw [strongConvexOn_iff_convex]
  refine ⟨H.domain_convex, fun z₀ hz₀ z₁ hz₁ α β hα hβ hαβ ↦ ?_⟩
  set d := z₁ - z₀
  let seg : ℝ → EuclideanSpace ℝ (Fin N × Fin N') := fun s ↦ z₀ + s • d
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ Θ_K := by
    intro s hs
    have hrew : seg s = (1 - s) • z₀ + s • z₁ := by
      ext p; simp only [seg, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hrew]
    exact H.domain_convex hz₀ hz₁ (by linarith [hs.2]) hs.1 (by ring)
  let F : EuclideanSpace ℝ (Fin N × Fin N') → ℝ :=
    fun z ↦ (-∫ y, timeOnlyTrajLogLikelihood h μ y z ∂P_star) - κ' / 2 * ‖z‖ ^ 2
  suffices h1d : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s ↦ F (seg s)) by
    have hconv_step := h1d.2 (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) hα hβ hαβ
    have hpt : seg (α • (0 : ℝ) + β • (1 : ℝ)) = α • z₀ + β • z₁ := by
      have hα_eq : α = 1 - β := by linarith
      ext p
      simp only [seg, d, hα_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have h0 : seg 0 = z₀ := by simp [seg]
    have h1 : seg 1 = z₁ := by simp [seg, d]
    dsimp only at hconv_step; rwa [hpt, h0, h1] at hconv_step
  let g_term : (Fin (N' + N) → Bool) → Fin N → ℝ → ℝ := fun y t s ↦
    (1 - boolToReal (y (horizonIdx t))) * h * timeOnlyParamIntensity μ y (seg s) t -
      boolToReal (y (horizonIdx t)) *
        Real.log (1 - Real.exp (-h * timeOnlyParamIntensity μ y (seg s) t))
  let g1_term : (Fin (N' + N) → Bool) → Fin N → ℝ → ℝ := fun y t s ↦
    ((h / glmLink (h * timeOnlyParamIntensity μ y (seg s) t)) *
      (glmLink (h * timeOnlyParamIntensity μ y (seg s) t) - boolToReal (y (horizonIdx t)))) *
      inner ℝ (timeOnlyEta t y) d
  let g2_term : (Fin (N' + N) → Bool) → Fin N → ℝ → ℝ := fun y t s ↦
    (h ^ 2 * Real.exp (-h * timeOnlyParamIntensity μ y (seg s) t) /
      glmLink (h * timeOnlyParamIntensity μ y (seg s) t) ^ 2) *
      boolToReal (y (horizonIdx t)) * (inner ℝ (timeOnlyEta t y) d) ^ 2
  let ϕ : ℝ → ℝ := fun s ↦ F (seg s)
  let ϕ' : ℝ → ℝ := fun s ↦
    (∑ y : Fin (N' + N) → Bool, trajWeight h ΛStar y * ∑ t : Fin N, g1_term y t s) -
      κ' * (inner ℝ z₀ d + s * ‖d‖ ^ 2)
  let ϕ'' : ℝ → ℝ := fun s ↦
    (∑ y : Fin (N' + N) → Bool, trajWeight h ΛStar y * ∑ t : Fin N, g2_term y t s) - κ' * ‖d‖ ^ 2
  have hϕ_eq : ∀ s : ℝ, ϕ s =
      (∑ y : Fin (N' + N) → Bool, trajWeight h ΛStar y * ∑ t : Fin N, g_term y t s) -
        κ' / 2 * (‖z₀‖ ^ 2 + 2 * s * inner ℝ z₀ d + s ^ 2 * ‖d‖ ^ 2) := by
    intro s
    simp only [ϕ, F, P_star, H.toPhysicalTrueIntensity.measure_def,
      integral_bernoulliProcessMeasure_eq_sum]
    have hsum_neg : -(∑ y : Fin (N' + N) → Bool,
        trajWeight h ΛStar y • timeOnlyTrajLogLikelihood h μ y (seg s)) =
        ∑ y : Fin (N' + N) → Bool, trajWeight h ΛStar y * ∑ t : Fin N, g_term y t s := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [smul_eq_mul, timeOnlyTrajLogLikelihood_def, ← mul_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by dsimp only [g_term]; ring)
    have hnorm_seg : ‖seg s‖ ^ 2 = ‖z₀‖ ^ 2 + 2 * s * inner ℝ z₀ d + s ^ 2 * ‖d‖ ^ 2 := by
      simp only [seg, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; ring
    rw [hsum_neg, hnorm_seg]
  have hΛ_deriv : ∀ y t s,
      HasDerivAt (fun r ↦ timeOnlyParamIntensity μ y (seg r) t)
        (inner ℝ (timeOnlyEta t y) d) s := by
    intro y t s
    have hfn : (fun r ↦ timeOnlyParamIntensity μ y (seg r) t) =
        fun r ↦ timeOnlyParamIntensity μ y z₀ t + r * inner ℝ (timeOnlyEta t y) d := by
      ext r; simp only [timeOnlyParamIntensity_def, seg, inner_add_right, real_inner_smul_right]
      ring
    rw [hfn]
    exact ((hasDerivAt_const s _).add
      (((hasDerivAt_id s).mul_const _).congr_deriv (by ring))).congr_deriv (by ring)
  have hquad_d1 : ∀ s, HasDerivAt
      (fun r ↦ κ' / 2 * (‖z₀‖ ^ 2 + 2 * r * inner ℝ z₀ d + r ^ 2 * ‖d‖ ^ 2))
      (κ' * (inner ℝ z₀ d + s * ‖d‖ ^ 2)) s := by
    intro s
    have hm1 : HasDerivAt (fun r ↦ 2 * r * inner ℝ z₀ d) (2 * inner ℝ z₀ d) s := by
      rw [show (fun r ↦ 2 * r * inner ℝ z₀ d) = fun r ↦ r * (2 * inner ℝ z₀ d) by ext r; ring]
      exact ((hasDerivAt_id s).mul_const _).congr_deriv (by ring)
    exact ((((hasDerivAt_const s (‖z₀‖ ^ 2)).add hm1).add
      ((hasDerivAt_pow 2 s).mul_const (‖d‖ ^ 2))).const_mul (κ' / 2)).congr_deriv (by ring)
  have hquad_d2 : ∀ s, HasDerivAt
      (fun r ↦ κ' * (inner ℝ z₀ d + r * ‖d‖ ^ 2)) (κ' * ‖d‖ ^ 2) s := fun s ↦
    (((hasDerivAt_const s (inner ℝ z₀ d)).add
      ((hasDerivAt_id s).mul_const (‖d‖ ^ 2))).const_mul κ').congr_deriv (by ring)
  have hϕ_d1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ (ϕ' s) s := by
    intro s hs
    have hpos : ∀ y t, 0 < timeOnlyParamIntensity μ y (seg s) t := fun y t ↦
      lt_of_lt_of_le H.b_pos (H.paramIntensity_mem_Icc (hseg_mem s hs) t y).1
    rw [funext hϕ_eq]
    refine (HasDerivAt.fun_sum fun y _ ↦ (HasDerivAt.fun_sum fun t _ ↦ ?_).const_mul
      (trajWeight h ΛStar y)).sub (hquad_d1 s)
    exact (hasDerivAt_bernoulliNegLossTerm h (boolToReal (y (horizonIdx t)))
      H.h_pos (hpos y t)).comp s (hΛ_deriv y t s)
  have hϕ_d2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ' (ϕ'' s) s := by
    intro s hs
    have hpos : ∀ y t, 0 < timeOnlyParamIntensity μ y (seg s) t := fun y t ↦
      lt_of_lt_of_le H.b_pos (H.paramIntensity_mem_Icc (hseg_mem s hs) t y).1
    have hsum : HasDerivAt
        (fun r ↦ ∑ y ∈ Finset.univ, trajWeight h ΛStar y * ∑ t ∈ Finset.univ, g1_term y t r)
        (∑ y ∈ Finset.univ, trajWeight h ΛStar y * ∑ t ∈ Finset.univ, g2_term y t s) s := by
      refine HasDerivAt.fun_sum fun y _ ↦ ?_
      refine (HasDerivAt.fun_sum fun t _ ↦ ?_).const_mul (trajWeight h ΛStar y)
      exact (((hasDerivAt_gdSlopeTerm h (boolToReal (y (horizonIdx t))) H.h_pos (hpos y t)).comp s
        (hΛ_deriv y t s)).mul_const (inner ℝ (timeOnlyEta t y) d)).congr_deriv
        (show _ = g2_term y t s by dsimp only [g2_term]; ring)
    exact hsum.sub (hquad_d2 s)
  have hϕ_d2_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϕ'' s := by
    intro s hs
    have hint_eq : (∑ y : Fin (N' + N) → Bool,
        trajWeight h ΛStar y * ∑ t : Fin N, g2_term y t s) =
        ∫ y, (∑ t : Fin N, g2_term y t s) ∂P_star := by
      simp only [P_star, H.toPhysicalTrueIntensity.measure_def,
        integral_bernoulliProcessMeasure_eq_sum, smul_eq_mul]
    have hcoeff_lo : ∀ y t,
        (h ^ 2 * Real.exp (-h * B) / glmLink (h * B) ^ 2) *
          boolToReal (y (horizonIdx t)) * (inner ℝ (timeOnlyEta t y) d) ^ 2 ≤
        g2_term y t s := by
      intro y t
      have hbB_s := H.paramIntensity_mem_Icc (hseg_mem s hs) t y
      have hφ_pos : 0 < glmLink (h * timeOnlyParamIntensity μ y (seg s) t) :=
        glmLink_pos_of_pos (mul_pos H.h_pos (lt_of_lt_of_le H.b_pos hbB_s.1))
      have hφ_le : glmLink (h * timeOnlyParamIntensity μ y (seg s) t) ≤ glmLink (h * B) :=
        monotone_glmLink (mul_le_mul_of_nonneg_left hbB_s.2 H.h_pos.le)
      have hexp_ge : Real.exp (-h * B) ≤ Real.exp (-h * timeOnlyParamIntensity μ y (seg s) t) :=
        Real.exp_le_exp.mpr (by nlinarith [hbB_s.2, H.h_pos])
      have hfrac_ge := (div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hφ_pos)
        (pow_le_pow_left₀ hφ_pos.le hφ_le 2)).trans
        (div_le_div_of_nonneg_right hexp_ge (sq_nonneg _))
      dsimp only [g2_term]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfrac_ge (sq_nonneg h))
        (mul_nonneg (boolToReal_nonneg (y (horizonIdx t)))
          (sq_nonneg (inner ℝ (timeOnlyEta t y) d)))
      linarith [show h ^ 2 * (Real.exp (-h * B) / glmLink (h * B) ^ 2) *
          (boolToReal (y (horizonIdx t)) * (inner ℝ (timeOnlyEta t y) d) ^ 2) =
          (h ^ 2 * Real.exp (-h * B) / glmLink (h * B) ^ 2) *
            boolToReal (y (horizonIdx t)) * (inner ℝ (timeOnlyEta t y) d) ^ 2 by ring,
        show h ^ 2 * (Real.exp (-h * timeOnlyParamIntensity μ y (seg s) t) /
            glmLink (h * timeOnlyParamIntensity μ y (seg s) t) ^ 2) *
          (boolToReal (y (horizonIdx t)) * (inner ℝ (timeOnlyEta t y) d) ^ 2) =
          (h ^ 2 * Real.exp (-h * timeOnlyParamIntensity μ y (seg s) t) /
            glmLink (h * timeOnlyParamIntensity μ y (seg s) t) ^ 2) *
            boolToReal (y (horizonIdx t)) * (inner ℝ (timeOnlyEta t y) d) ^ 2 by ring]
    have hint_ge1 : (h ^ 2 * (Real.exp (-h * B) / glmLink (h * B) ^ 2)) *
        (∑ t : Fin N, ∫ y, boolToReal (y (horizonIdx t)) *
          (inner ℝ (timeOnlyEta t y) d) ^ 2 ∂P_star) ≤
        ∫ y, (∑ t : Fin N, g2_term y t s) ∂P_star := by
      rw [Finset.mul_sum, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [← integral_const_mul]
      exact integral_mono Integrable.of_finite Integrable.of_finite fun y ↦ by
        simpa [mul_div_assoc, mul_assoc] using hcoeff_lo y t
    have hsum_yt_ge : glmLink (h * b) *
        (∫ y, (∑ t : Fin N, (inner ℝ (timeOnlyEta t y) d) ^ 2) ∂P_star) ≤
        ∑ t : Fin N, ∫ y, boolToReal (y (horizonIdx t)) *
          (inner ℝ (timeOnlyEta t y) d) ^ 2 ∂P_star := by
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hdep : ∀ y y', (∀ i < horizonIdx t, y i = y' i) →
          (inner ℝ (timeOnlyEta t y) d) ^ 2 = (inner ℝ (timeOnlyEta t y') d) ^ 2 :=
        fun y y' hy ↦ by rw [timeOnlyEta_causal t hy]
      dsimp only [P_star]
      rw [H.toPhysicalTrueIntensity.measure_def,
        integral_boolToReal_mul_of_causal h H.h_pos.le ΛStar H.causal H.nonneg
          (horizonIdx t) _ hdep, ← H.toPhysicalTrueIntensity.measure_def, ← integral_const_mul]
      exact integral_mono Integrable.of_finite Integrable.of_finite fun y ↦
        mul_le_mul_of_nonneg_right
          (monotone_glmLink (mul_le_mul_of_nonneg_left
            (H.toPhysicalTrueIntensity.mem_Icc_everywhere (horizonIdx t) y).1 H.h_pos.le))
          (sq_nonneg _)
    have heta_ge := etaPositivityRho_mul_norm_sq_le_integral H.toPhysicalTrueIntensity d
    have hκ_le := gdStrongConvexKappa_le_hessian_coeff H.h_pos H.b_pos H.b_le_B N'
    have hφb_nn := glmLink_nonneg_of_nonneg (mul_pos H.h_pos H.b_pos).le
    have hc_nn : 0 ≤ h ^ 2 * (Real.exp (-h * B) / glmLink (h * B) ^ 2) := by
      have hφB_pos := glmLink_pos_of_pos (mul_pos H.h_pos H.toPhysicalTrueIntensity.B_pos)
      positivity
    have htot_ge : κ' * ‖d‖ ^ 2 ≤ ∫ y, (∑ t : Fin N, g2_term y t s) ∂P_star :=
      calc κ' * ‖d‖ ^ 2
          ≤ (h ^ 2 * (Real.exp (-h * B) / glmLink (h * B) ^ 2) *
              glmLink (h * b) * etaPositivityRho h b B N') * ‖d‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hκ_le (sq_nonneg _)
        _ = (h ^ 2 * (Real.exp (-h * B) / glmLink (h * B) ^ 2)) *
              (glmLink (h * b) * (etaPositivityRho h b B N' * ‖d‖ ^ 2)) := by ring
        _ ≤ (h ^ 2 * (Real.exp (-h * B) / glmLink (h * B) ^ 2)) *
              (glmLink (h * b) *
                ∫ y, (∑ t : Fin N, (inner ℝ (timeOnlyEta t y) d) ^ 2) ∂P_star) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heta_ge hφb_nn) hc_nn
        _ ≤ (h ^ 2 * (Real.exp (-h * B) / glmLink (h * B) ^ 2)) *
              (∑ t : Fin N, ∫ y, boolToReal (y (horizonIdx t)) *
                (inner ℝ (timeOnlyEta t y) d) ^ 2 ∂P_star) :=
            mul_le_mul_of_nonneg_left hsum_yt_ge hc_nn
        _ ≤ ∫ y, (∑ t : Fin N, g2_term y t s) ∂P_star := hint_ge1
    dsimp only [ϕ'']; rw [hint_eq]; linarith
  exact convexOn_of_hasDerivAt2_nonneg (convex_Icc 0 1) hϕ_d1 hϕ_d2 hϕ_d2_nonneg

/-- Multi-trajectory expected negative empirical log-likelihood `-𝔼[L(z)]` is
`gdStrongConvexKappa h b B N'`-strongly convex on `Θ_K` whenever `0 < M` and each trajectory
`ys m` has marginal distribution `H.toPhysicalTrueIntensity.measure`. -/
theorem strongConvexOn_neg_expected_avgLogLikelihood {N N' M : ℕ} (hM : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {h μ b B : ℝ} {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar)
    (ys : Fin M → Ω → Fin (N' + N) → Bool)
    (hys_meas : ∀ m, Measurable (ys m))
    (hys_ident : ∀ m, Measure.map (ys m) P = H.toPhysicalTrueIntensity.measure) :
    StrongConvexOn Θ_K (gdStrongConvexKappa h b B N')
      (fun z ↦ -∫ ω, timeOnlyAvgLogLikelihood h μ (fun m ↦ ys m ω) z ∂P) := by
  have hint_single : ∀ (m : Fin M) (z : EuclideanSpace ℝ (Fin N × Fin N')),
      Integrable (fun ω ↦ timeOnlyTrajLogLikelihood h μ (ys m ω) z) P := by
    intro m z
    have hf_int : Integrable (fun y ↦ timeOnlyTrajLogLikelihood h μ y z)
        (Measure.map (ys m) P) := by rw [hys_ident m]; exact Integrable.of_finite
    exact hf_int.comp_measurable (hys_meas m)
  have heq : (fun z ↦ -∫ ω, timeOnlyAvgLogLikelihood h μ (fun m ↦ ys m ω) z ∂P) =
      fun z ↦ -∫ y, timeOnlyTrajLogLikelihood h μ y z ∂H.toPhysicalTrueIntensity.measure := by
    ext z
    congr 1
    simp only [timeOnlyAvgLogLikelihood_def]
    rw [integral_const_mul, integral_finsetSum _ (fun m _ ↦ hint_single m z)]
    have hterm : ∀ m : Fin M,
        (∫ ω, timeOnlyTrajLogLikelihood h μ (ys m ω) z ∂P) =
          ∫ y, timeOnlyTrajLogLikelihood h μ y z ∂H.toPhysicalTrueIntensity.measure := by
      intro m
      rw [← hys_ident m,
        integral_map (hys_meas m).aemeasurable (Measurable.of_discrete.aestronglyMeasurable)]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp [hM0]
  rw [heq]
  exact strongConvexOn_neg_expected_logLikelihood H

end GDStrongConvexity

end Papers.arxiv_2411_02694
