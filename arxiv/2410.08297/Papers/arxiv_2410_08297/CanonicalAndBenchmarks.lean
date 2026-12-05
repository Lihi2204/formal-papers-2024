module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bresch, Dirk A. Lorenz, Felix
   Schneppe, Maximilian Winkler, "Matrix-Free Stochastic Calculation of Operator Norms Without
   Using Adjoints", arXiv:2410.08297 (v3), https://arxiv.org/abs/2410.08297, DOI:
   https://doi.org/10.1137/25m1772277. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2410_08297.Defs
public import Papers.arxiv_2410_08297.SingularDirections
public import Papers.arxiv_2410_08297.StepSizeAndAscent
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Canonical Product Probability Space, Finite-Step Counterexample, and Analytical Benchmarks

This module constructs the canonical product probability space supporting uniform spherical
initialization and independent standard Gaussian search samples, exhibits a finite-step positive-
probability counterexample showing why the finite-horizon residual bound holds in expectation /
Markov probability rather than almost surely, establishes exact one-step convergence in dimension
two, and verifies exact spectral properties for the analytical benchmark operators in Jonas Bresch,
Dirk A. Lorenz, Felix Schneppe, and Maximilian Winkler, *"Matrix-Free Stochastic Calculation of
Operator Norms Without Using Adjoints"* (`arXiv:2410.08297v3`), under standard Lean axioms.

## Main Definitions and Results

* `CanonicalSampleSpace`, `canonicalProbMeasure` (`canonicalProbMeasure_def`), `canonicalV₀`
  (`canonicalV₀_def`), `canonicalY` (`canonicalY_def`): canonical product probability space with
  uniform spherical initial vector and i.i.d. standard Gaussian samples.
* `counterexampleDiagOp`, `vStarCounter`,
  `prob_gt_expectation_bound_min_eigenvectorResidual_sq_pos_det`,
  `prob_gt_expectation_bound_min_eigenvectorResidual_sq_pos_uniform`: three-dimensional
  counterexample witnessing strictly positive probability of exceeding `2(d+1)‖A‖^4/(n+1)` at
  $n = 39$.
* `norm_gaussUpdate_eq_opNorm_of_fin_two`, `ae_norm_gaussUpdate_eq_opNorm_of_fin_two`: exact
  one-step convergence in dimension two.
* `failImpOp`, `failImpLambdaMax`, `failImpLambdaMin`, `rotationOp`, `diag110Op`, `rowUnitOp`:
  exact spectral, norm, and asymptotic properties of the analytical benchmark matrices.
-/

public section

namespace Papers.arxiv_2410_08297

open scoped InnerProductSpace Real Topology ENNReal
open Filter MeasureTheory Metric Module ProbabilityTheory Set

/-! ### Canonical product probability space -/

section CanonicalSpace

/-- Canonical product sample space carrying a unit-sphere initial direction and a sequence of
search samples in $\mathbb{R}^d$. -/
abbrev CanonicalSampleSpace (d : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℕ → EuclideanSpace ℝ (Fin d))

/-- Canonical product probability measure $\mathcal{U}(\mathbb{S}^{d-1}) \otimes
\mathcal{N}(0, I_d)^{\otimes \mathbb{N}}$ on `CanonicalSampleSpace d`. -/
noncomputable def canonicalProbMeasure (d : ℕ) : Measure (CanonicalSampleSpace d) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))

/-- Unfolds `canonicalProbMeasure`. -/
theorem canonicalProbMeasure_def (d : ℕ) :
    canonicalProbMeasure d =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  rfl

/-- Canonical unit-norm initial direction $v^0(\omega) = \omega_1 \in \mathbb{R}^d$. -/
def canonicalV₀ (d : ℕ) (ω : CanonicalSampleSpace d) : EuclideanSpace ℝ (Fin d) :=
  (ω.1 : EuclideanSpace ℝ (Fin d))

/-- Unfolds `canonicalV₀ d`. -/
theorem canonicalV₀_def (d : ℕ) :
    canonicalV₀ d = fun ω ↦ (ω.1 : EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- Evaluates `canonicalV₀ d ω`. -/
@[simp] theorem canonicalV₀_apply (d : ℕ) (ω : CanonicalSampleSpace d) :
    canonicalV₀ d ω = (ω.1 : EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- Canonical $k$-th search sample $y^k(\omega) = \omega_2(k) \in \mathbb{R}^d$. -/
def canonicalY (d : ℕ) (k : ℕ) (ω : CanonicalSampleSpace d) : EuclideanSpace ℝ (Fin d) :=
  ω.2 k

/-- Unfolds `canonicalY d k`. -/
theorem canonicalY_def (d k : ℕ) :
    canonicalY d k = fun ω ↦ ω.2 k := by
  rfl

/-- Evaluates `canonicalY d k ω`. -/
@[simp] theorem canonicalY_apply (d k : ℕ) (ω : CanonicalSampleSpace d) :
    canonicalY d k ω = ω.2 k := by
  rfl

private theorem nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
  rw [finrank_euclideanSpace_fin]
  exact hd

/-- For `1 ≤ d`, `canonicalProbMeasure d` is a probability measure. -/
theorem instIsProbabilityMeasureCanonicalProbMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (canonicalProbMeasure d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  rw [canonicalProbMeasure_def]
  infer_instance

/-- Pointwise unit norm of the canonical initial vector `canonicalV₀ d ω`. -/
theorem norm_canonicalV₀ {d : ℕ} (ω : CanonicalSampleSpace d) : ‖canonicalV₀ d ω‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ω.1.2

/-- Measurability of `canonicalV₀ d`. -/
@[fun_prop] theorem measurable_canonicalV₀ (d : ℕ) : Measurable (canonicalV₀ d) := by
  rw [canonicalV₀_def]
  exact continuous_subtype_val.measurable.comp measurable_fst

/-- Measurability of `canonicalY d k`. -/
@[fun_prop] theorem measurable_canonicalY (d k : ℕ) : Measurable (canonicalY d k) := by
  rw [canonicalY_def]
  exact (measurable_pi_apply k).comp measurable_snd

/-- The canonical initial vector `canonicalV₀ d` has the embedded uniform spherical law. -/
theorem hasLaw_canonicalV₀ {d : ℕ} (hd : 1 ≤ d) :
    HasLaw (canonicalV₀ d)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val)
      (canonicalProbMeasure d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  refine ⟨(measurable_canonicalV₀ d).aemeasurable, ?_⟩
  rw [canonicalProbMeasure_def, canonicalV₀_def]
  change (((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))).map
      (Subtype.val ∘ Prod.fst)) = _
  rw [← Measure.map_map continuous_subtype_val.measurable measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

/-- Each canonical search sample `canonicalY d j` has standard Gaussian law. -/
theorem hasLaw_canonicalY {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    HasLaw (canonicalY d j) (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (canonicalProbMeasure d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  refine ⟨(measurable_canonicalY d j).aemeasurable, ?_⟩
  rw [canonicalProbMeasure_def, canonicalY_def]
  change (((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))).map
      ((fun f : ℕ → EuclideanSpace ℝ (Fin d) ↦ f j) ∘ Prod.snd)) = _
  rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.infinitePi_map_eval]

/-- The canonical search sample sequence `canonicalY d` is mutually independent. -/
theorem iIndepFun_canonicalY {d : ℕ} (hd : 1 ≤ d) :
    iIndepFun (canonicalY d) (canonicalProbMeasure d) := by
  have : IsProbabilityMeasure (canonicalProbMeasure d) :=
    instIsProbabilityMeasureCanonicalProbMeasure hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (measurable_canonicalY d)]
  have hmap_lhs : (canonicalProbMeasure d).map (fun ω k ↦ canonicalY d k ω) =
      Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [canonicalProbMeasure_def]
    change ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))).map
        Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [hmap_lhs]
  simp_rw [(hasLaw_canonicalY hd _).map_eq]

/-- The canonical initial vector `canonicalV₀ d` is independent of the full sample sequence
`canonicalY d`. -/
theorem indepFun_canonicalV₀_Y {d : ℕ} (hd : 1 ≤ d) :
    canonicalV₀ d ⟂ᵢ[canonicalProbMeasure d] fun ω j ↦ canonicalY d j ω := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  rw [canonicalProbMeasure_def, canonicalV₀_def]
  exact indepFun_prod (X := (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → _))
    (Y := (id : (ℕ → EuclideanSpace ℝ (Fin d)) → _))
    continuous_subtype_val.measurable measurable_id

end CanonicalSpace

/-! ### Finite-step counterexample for the deterministic-threshold residual bound -/

section FiniteStepCounterexample

/-- Three-dimensional diagonal operator with diagonal entries $(1, 1/2, 0)$. -/
noncomputable def counterexampleDiagOp :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 (fun i ↦ (![1, 1 / 2, 0] i : ℝ) * x.ofLp i)
      map_add' x y := by ext i; simp [mul_add]
      map_smul' c x := by ext i; simp [mul_left_comm] }

/-- Unfolds `counterexampleDiagOp`. -/
theorem counterexampleDiagOp_def :
    counterexampleDiagOp =
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (![1, 1 / 2, 0] i : ℝ) * x.ofLp i)
          map_add' := fun x y ↦ by ext i; simp [mul_add]
          map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] } := by
  rfl

/-- Evaluates `counterexampleDiagOp` at a vector. -/
@[simp] theorem counterexampleDiagOp_apply (x : EuclideanSpace ℝ (Fin 3)) :
    counterexampleDiagOp x = WithLp.toLp 2 (fun i ↦ (![1, 1 / 2, 0] i : ℝ) * x.ofLp i) := by
  rfl

private theorem adjoint_counterexampleDiagOp :
    counterexampleDiagOp.adjoint = counterexampleDiagOp := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, counterexampleDiagOp_apply, WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Evaluates `gramOp counterexampleDiagOp` coordinatewise. -/
theorem gramOp_counterexampleDiagOp_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (gramOp counterexampleDiagOp x).ofLp i = (![1, 1 / 2, 0] i : ℝ) ^ 2 * x.ofLp i := by
  rw [gramOp_apply, adjoint_counterexampleDiagOp]
  simp only [counterexampleDiagOp_apply, WithLp.ofLp_toLp]
  ring

private theorem eigenspace_counterexampleDiagOp_coord {μ : ℝ} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ Module.End.eigenspace (gramOp counterexampleDiagOp).toLinearMap μ) :
    (μ = 1 ∨ z.ofLp 0 = 0) ∧ (μ = 1 / 4 ∨ z.ofLp 1 = 0) ∧ (μ = 0 ∨ z.ofLp 2 = 0) := by
  rw [Module.End.mem_eigenspace_iff] at hz
  have h0 := congrFun (congrArg WithLp.ofLp hz) 0
  have h1 := congrFun (congrArg WithLp.ofLp hz) 1
  have h2 := congrFun (congrArg WithLp.ofLp hz) 2
  change (gramOp counterexampleDiagOp z).ofLp 0 = μ * z.ofLp 0 at h0
  change (gramOp counterexampleDiagOp z).ofLp 1 = μ * z.ofLp 1 at h1
  change (gramOp counterexampleDiagOp z).ofLp 2 = μ * z.ofLp 2 at h2
  rw [gramOp_counterexampleDiagOp_apply] at h0 h1 h2
  norm_num at h0 h1 h2
  refine ⟨?_, h1.imp Eq.symm id, h2⟩
  by_cases hz0 : z.ofLp 0 = 0
  · exact Or.inr hz0
  · exact Or.inl ((mul_eq_right₀ hz0).mp h0.symm)

/-- All singular values of `counterexampleDiagOp` have multiplicity at most $1 < 3 - 1$. -/
theorem noHighMultSingularValue_counterexampleDiagOp :
    NoHighMultSingularValue counterexampleDiagOp := by
  rw [noHighMultSingularValue_def]
  intro μ _
  let k : Fin 3 := if μ = 1 then 0 else if μ = 1 / 4 then 1 else 2
  let f : Module.End.eigenspace (gramOp counterexampleDiagOp).toLinearMap μ →ₗ[ℝ] ℝ :=
    { toFun u := u.1.ofLp k, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hinj : Function.Injective f := fun u w huv ↦ by
    have hu := eigenspace_counterexampleDiagOp_coord u.2
    have hw := eigenspace_counterexampleDiagOp_coord w.2
    have h0 : u.1.ofLp 0 = w.1.ofLp 0 := by
      by_cases h1 : μ = 1
      · have hk : k = 0 := ite_eq_left_iff.mpr fun h ↦ absurd h1 h
        simpa [f, hk] using huv
      · rw [hu.1.resolve_left h1, hw.1.resolve_left h1]
    have h1 : u.1.ofLp 1 = w.1.ofLp 1 := by
      by_cases h4 : μ = 1 / 4
      · have hne1 : μ ≠ 1 := by rw [h4]; norm_num
        have hk : k = 1 :=
          (ite_eq_right_iff.mpr fun h ↦ absurd h hne1).trans
            (ite_eq_left_iff.mpr fun h ↦ absurd h4 h)
        simpa [f, hk] using huv
      · rw [hu.2.1.resolve_left h4, hw.2.1.resolve_left h4]
    have h2 : u.1.ofLp 2 = w.1.ofLp 2 := by
      by_cases h0_eq : μ = 0
      · have hne1 : μ ≠ 1 := by rw [h0_eq]; norm_num
        have hne4 : μ ≠ 1 / 4 := by rw [h0_eq]; norm_num
        have hk : k = 2 :=
          (ite_eq_right_iff.mpr fun h ↦ absurd h hne1).trans
            (ite_eq_right_iff.mpr fun h ↦ absurd h hne4)
        simpa [f, hk] using huv
      · rw [hu.2.2.resolve_left h0_eq, hw.2.2.resolve_left h0_eq]
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hle :
      Module.finrank ℝ (Module.End.eigenspace (gramOp counterexampleDiagOp).toLinearMap μ) ≤
        1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-- The operator norm of `counterexampleDiagOp` is `1`. -/
@[simp] theorem opNorm_counterexampleDiagOp : ‖counterexampleDiagOp‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul]
    have hsq : ‖counterexampleDiagOp x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [counterexampleDiagOp_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
        Fin.sum_univ_three]
      norm_num
      nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
    nlinarith [norm_nonneg (counterexampleDiagOp x), norm_nonneg x]
  · let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e₀, Fin.sum_univ_three]
      nlinarith [norm_nonneg e₀]
    have himg : ‖counterexampleDiagOp e₀‖ = 1 := by
      have hsq : ‖counterexampleDiagOp e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e₀, Fin.sum_univ_three]
      nlinarith [norm_nonneg (counterexampleDiagOp e₀)]
    calc (1 : ℝ) = ‖counterexampleDiagOp e₀‖ := himg.symm
      _ ≤ ‖counterexampleDiagOp‖ * ‖e₀‖ := counterexampleDiagOp.le_opNorm e₀
      _ = ‖counterexampleDiagOp‖ := by rw [he₀, mul_one]

/-- Explicit unit non-singular witness vector $v^* = (2^{-1/2}, 0, 2^{-1/2}) \in \mathbb{R}^3$. -/
noncomputable def vStarCounter : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(√2)⁻¹, 0, (√2)⁻¹]

/-- Unfolds `vStarCounter`. -/
theorem vStarCounter_def : vStarCounter = WithLp.toLp 2 ![(√2)⁻¹, 0, (√2)⁻¹] := by rfl

/-- `vStarCounter` has unit Euclidean norm. -/
theorem norm_vStarCounter : ‖vStarCounter‖ = 1 := by
  have hsq : ‖vStarCounter‖ ^ 2 = 1 := by
    rw [vStarCounter_def, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
    norm_num
  nlinarith [norm_nonneg vStarCounter]

/-- `vStarCounter` is not a right singular vector of `counterexampleDiagOp`. -/
theorem not_isRightSingularVector_vStarCounter :
    ¬ IsRightSingularVector counterexampleDiagOp vStarCounter := by
  rw [isRightSingularVector_def]
  rintro ⟨_, μ, hμ⟩
  have h0 := congrFun (congrArg WithLp.ofLp hμ) 0
  have h2 := congrFun (congrArg WithLp.ofLp hμ) 2
  rw [← gramOp_apply, gramOp_counterexampleDiagOp_apply] at h0 h2
  rw [vStarCounter_def] at h0 h2
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_two] at h0 h2
  have hμ1 : μ = 1 := by
    norm_num at h0
    exact h0
  rw [hμ1] at h2
  norm_num at h2
  exact absurd h2.symm (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- The squared eigenvector residual of `counterexampleDiagOp` at `vStarCounter` equals
`1 / 4`. -/
theorem norm_sq_eigenvectorResidual_vStarCounter :
    ‖eigenvectorResidual counterexampleDiagOp vStarCounter‖ ^ 2 = 1 / 4 := by
  have hAv_sq : ‖counterexampleDiagOp vStarCounter‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, vStarCounter_def]
    simp [Fin.sum_univ_three]
  rw [eigenvectorResidual_apply, ← gramOp_apply, hAv_sq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  rw [gramOp_counterexampleDiagOp_apply, gramOp_counterexampleDiagOp_apply,
    gramOp_counterexampleDiagOp_apply, vStarCounter_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Real.norm_eq_abs, sq_abs]
  have hinv_sq : ((√2 : ℝ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc (1 ^ 2 * (√2)⁻¹ - 1 / 2 * (√2)⁻¹) ^ 2 +
        ((1 / 2) ^ 2 * 0 - 1 / 2 * 0) ^ 2 + (0 ^ 2 * (√2)⁻¹ - 1 / 2 * (√2)⁻¹) ^ 2
      = 1 / 2 * ((√2 : ℝ)⁻¹) ^ 2 := by ring
    _ = 1 / 4 := by rw [hinv_sq]; norm_num

private noncomputable def eTwoVec : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

private theorem eTwoVec_eq : eTwoVec = WithLp.toLp 2 ![0, 1, 0] := by
  ext i
  fin_cases i <;> simp [eTwoVec, EuclideanSpace.single]

private theorem norm_eTwoVec : ‖eTwoVec‖ = 1 := by
  have hsq : ‖eTwoVec‖ ^ 2 = 1 := by
    rw [eTwoVec_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  nlinarith [norm_nonneg eTwoVec]

private theorem orthProjCompl_vStarCounter_eTwoVec :
    orthProjCompl vStarCounter eTwoVec = eTwoVec := by
  have hinner : ⟪eTwoVec, vStarCounter⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, eTwoVec_eq, vStarCounter_def]
    simp [dotProduct, Fin.sum_univ_three]
  rw [orthProjCompl_apply, hinner, zero_smul, sub_zero]

private theorem orthSearchDir_vStarCounter_eTwoVec :
    orthSearchDir vStarCounter eTwoVec = eTwoVec := by
  rw [orthSearchDir_apply, orthProjCompl_vStarCounter_eTwoVec, norm_eTwoVec, inv_one, one_smul]

private theorem stepB_vStarCounter_eTwoVec :
    stepB counterexampleDiagOp vStarCounter eTwoVec = -1 / 4 := by
  have hAe : ‖counterexampleDiagOp eTwoVec‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, eTwoVec_eq]
    simp [Fin.sum_univ_three]
    norm_num
  have hAv : ‖counterexampleDiagOp vStarCounter‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, vStarCounter_def]
    simp [Fin.sum_univ_three]
  rw [stepB_apply, hAe, hAv]
  norm_num

private theorem stepA_vStarCounter_eTwoVec :
    stepA counterexampleDiagOp vStarCounter eTwoVec = 0 := by
  rw [stepA_apply, EuclideanSpace.inner_eq_star_dotProduct, vStarCounter_def, eTwoVec_eq]
  simp [dotProduct, Fin.sum_univ_three]

/-- `gaussUpdate counterexampleDiagOp` fixes `vStarCounter` at the search sample `e₂`. -/
theorem gaussUpdate_counterexampleDiagOp_eTwo :
    gaussUpdate counterexampleDiagOp vStarCounter (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      vStarCounter := by
  change gaussUpdate counterexampleDiagOp vStarCounter eTwoVec = vStarCounter
  rw [gaussUpdate_apply, orthSearchDir_vStarCounter_eTwoVec]
  exact stepUpdate_of_stepA_eq_zero stepA_vStarCounter_eTwoVec

/-- `gaussUpdate counterexampleDiagOp` is jointly continuous at `(vStarCounter, e₂)`. -/
theorem continuousAt_gaussUpdate_counterexampleDiagOp :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        gaussUpdate counterexampleDiagOp p.1 p.2)
      (vStarCounter, EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
  change ContinuousAt (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      gaussUpdate counterexampleDiagOp p.1 p.2) (vStarCounter, eTwoVec)
  let p₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (vStarCounter, eTwoVec)
  let xfn : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ orthSearchDir p.1 p.2
  have hproj_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      orthProjCompl p.1 p.2) :=
    continuous_orthProjCompl continuous_fst continuous_snd
  have hproj_ne : orthProjCompl p₀.1 p₀.2 ≠ 0 := by
    change orthProjCompl vStarCounter eTwoVec ≠ 0
    rw [orthProjCompl_vStarCounter_eTwoVec]
    exact norm_ne_zero_iff.mp (by rw [norm_eTwoVec]; exact one_ne_zero)
  have hxfn_cont : ContinuousAt xfn p₀ := by
    have hinv : ContinuousAt (fun p ↦ (‖orthProjCompl p.1 p.2‖)⁻¹) p₀ :=
      (continuous_norm.comp hproj_cont).continuousAt.inv₀ (norm_ne_zero_iff.mpr hproj_ne)
    have hsmul : ContinuousAt
        (fun p ↦ (‖orthProjCompl p.1 p.2‖)⁻¹ • orthProjCompl p.1 p.2) p₀ :=
      hinv.smul hproj_cont.continuousAt
    exact hsmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦
      orthSearchDir_apply p.1 p.2)
  let a : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p ↦ stepA counterexampleDiagOp p.1 (xfn p)
  let b : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p ↦ stepB counterexampleDiagOp p.1 (xfn p)
  have ha_cont : ContinuousAt a p₀ :=
    (continuous_stepA counterexampleDiagOp continuous_fst continuous_snd).continuousAt.comp_of_eq
      (continuousAt_fst.prodMk hxfn_cont) rfl
  have hb_cont : ContinuousAt b p₀ :=
    (continuous_stepB counterexampleDiagOp continuous_fst continuous_snd).continuousAt.comp_of_eq
      (continuousAt_fst.prodMk hxfn_cont) rfl
  have hb_val : b p₀ = -1 / 4 := by
    change stepB counterexampleDiagOp vStarCounter (orthSearchDir vStarCounter eTwoVec) = -1 / 4
    rw [orthSearchDir_vStarCounter_eTwoVec]
    exact stepB_vStarCounter_eTwoVec
  have hev_b_neg : ∀ᶠ p in 𝓝 p₀, b p < 0 :=
    hb_cont.eventually (isOpen_Iio.mem_nhds (by linarith : b p₀ < 0))
  let τ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p ↦ stepSize counterexampleDiagOp p.1 (xfn p)
  let τ₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p ↦ 2 * a p / (√(b p ^ 2 + 4 * a p ^ 2) - b p)
  have hden_pos : √(b p₀ ^ 2 + 4 * a p₀ ^ 2) - b p₀ ≠ 0 := by
    have hrad : 0 ≤ √(b p₀ ^ 2 + 4 * a p₀ ^ 2) := Real.sqrt_nonneg _
    linarith
  have hτ₀_cont : ContinuousAt τ₀ p₀ := by
    have hnum : ContinuousAt (fun p ↦ 2 * a p) p₀ := continuousAt_const.mul ha_cont
    have hden : ContinuousAt (fun p ↦ √(b p ^ 2 + 4 * a p ^ 2) - b p) p₀ :=
      ((hb_cont.pow 2).add (continuousAt_const.mul (ha_cont.pow 2))).sqrt.sub hb_cont
    exact hnum.div hden hden_pos
  have hτ_eq : τ =ᶠ[𝓝 p₀] τ₀ :=
    hev_b_neg.mono fun p hp ↦ stepSize_eq_of_stepB_neg hp
  have hτ_cont : ContinuousAt τ p₀ := hτ₀_cont.congr_of_eventuallyEq hτ_eq
  have hfn_eq : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      gaussUpdate counterexampleDiagOp p.1 p.2) =
      fun p ↦ (√(1 + τ p ^ 2))⁻¹ • (p.1 + τ p • xfn p) := by
    ext p i
    rw [gaussUpdate_apply, stepUpdate_apply]
  rw [hfn_eq]
  have hrad_ne : √(1 + τ p₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hinv_cont : ContinuousAt (fun p ↦ (√(1 + τ p ^ 2))⁻¹) p₀ :=
    (continuousAt_const.add (hτ_cont.pow 2)).sqrt.inv₀ hrad_ne
  exact hinv_cont.smul (continuousAt_fst.add (hτ_cont.smul hxfn_cont))

private theorem algV_eq_unit {d m : ℕ} {Ω : Type*}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v₀ : Ω → EuclideanSpace ℝ (Fin d)) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) :
    algV A v₀ y k ω = algV A (fun _ : Unit ↦ v₀ ω) (fun j _ ↦ y j ω) k () := by
  induction k with
  | zero => rw [algV_zero, algV_zero]
  | succ k ih => rw [algV_succ, algV_succ, ih]

private theorem exists_open_nhds_algV_mem {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : IsOpen O) (hv : vStarCounter ∈ O) :
    ∀ n : ℕ, ∃ U V : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ vStarCounter ∈ U ∧ IsOpen V ∧
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ V ∧
        ∀ (v₀ : EuclideanSpace ℝ (Fin 3)) (y : ℕ → EuclideanSpace ℝ (Fin 3)),
          v₀ ∈ U → (∀ k < n, y k ∈ V) →
            ∀ k ≤ n, algV counterexampleDiagOp (fun _ : Unit ↦ v₀) (fun j _ ↦ y j) k () ∈ O := by
  intro n
  induction n generalizing O with
  | zero =>
      refine ⟨O, Set.univ, hO, hv, isOpen_univ, trivial, fun v₀ y hv₀ _ k hk ↦ ?_⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      rw [algV_zero]
      exact hv₀
  | succ n ih =>
      have hnhds : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          gaussUpdate counterexampleDiagOp p.1 p.2) ⁻¹' O ∈
            𝓝 (vStarCounter, EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
        have hmem : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            gaussUpdate counterexampleDiagOp p.1 p.2)
            (vStarCounter, EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ∈ O := by
          dsimp only
          rw [gaussUpdate_counterexampleDiagOp_eTwo]
          exact hv
        exact continuousAt_gaussUpdate_counterexampleDiagOp (hO.mem_nhds hmem)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      rcases hnhds with ⟨U₁, hU₁, V₁, hV₁, hsub⟩
      rcases _root_.mem_nhds_iff.mp hU₁ with ⟨O₁, hO₁_sub, hO₁_open, hv_O₁⟩
      rcases _root_.mem_nhds_iff.mp hV₁ with ⟨V₁', hV₁_sub, hV₁_open, he_V₁⟩
      rcases ih (hO.inter hO₁_open) ⟨hv, hv_O₁⟩ with
        ⟨U, V₂, hU_open, hv_U, hV₂_open, he_V₂, htraj⟩
      refine ⟨U, V₁' ∩ V₂, hU_open, hv_U, hV₁_open.inter hV₂_open, ⟨he_V₁, he_V₂⟩,
        fun v₀ y hv₀ hy k hk ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact (htraj v₀ y hv₀ (fun j hj ↦ (hy j (by omega)).2) k (Nat.lt_succ_iff.mp hlt)).1
      · have hprev := (htraj v₀ y hv₀ (fun j hj ↦ (hy j (by omega)).2) n le_rfl).2
        have hy_n : y n ∈ V₁' := (hy n (Nat.lt_succ_self n)).1
        rw [algV_succ]
        exact hsub (Set.mk_mem_prod (hO₁_sub hprev) (hV₁_sub hy_n))

private theorem stdGaussian_pos_of_isOpen {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : IsOpen V) (hne : V.Nonempty) :
    0 < stdGaussian (EuclideanSpace ℝ (Fin d)) V := by
  obtain ⟨x, hx⟩ := hne
  have hsupp : x ∈ (stdGaussian (EuclideanSpace ℝ (Fin d))).support := by
    rw [TauCeti.Probability.support_stdGaussian]
    trivial
  exact (Measure.mem_support_iff_forall x).mp hsupp V (hV.mem_nhds hx)

private theorem infinitePi_stdGaussian_pi_pos {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : IsOpen V) (hne : V.Nonempty) (n : ℕ) :
    0 < Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      (((Finset.range n : Finset ℕ) : Set ℕ).pi (fun _ ↦ V)) := by
  rw [Measure.infinitePi_pi _ (fun _ _ ↦ hV.measurableSet)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    (stdGaussian_pos_of_isOpen hV hne).ne')

private theorem uniformSphereMeasure_pos_of_isOpen {d : ℕ}
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) U := by
  obtain ⟨x, hx⟩ := hne
  have hsupp : x ∈ (TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin d))).support := by
    rw [TauCeti.Probability.support_uniformSphereMeasure]
    trivial
  exact (Measure.mem_support_iff_forall x).mp hsupp U (hU.mem_nhds hx)

/-- Finite-step positive-probability counterexample on the Gaussian sample sequence: for $d = 3$
and $n = 39$ with non-singular deterministic initial vector `vStarCounter`, the event that the
minimum squared eigenvector residual strictly exceeds `2 * (3 + 1) * ‖A‖ ^ 4 / (39 + 1)` has
strictly positive probability. -/
theorem prob_gt_expectation_bound_min_eigenvectorResidual_sq_pos_det :
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin 3)) :=
      Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin 3)))
    let v₀ : (ℕ → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ vStarCounter
    let y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) :=
      fun k ω ↦ ω k
    0 < P {ω | 2 * ((3 : ℝ) + 1) * ‖counterexampleDiagOp‖ ^ 4 / ((39 : ℝ) + 1) <
      (Finset.Iic 39).inf' Finset.nonempty_Iic
        (fun k ↦ ‖eigenvectorResidual counterexampleDiagOp
          (algV counterexampleDiagOp v₀ y k ω)‖ ^ 2)} := by
  intro P v₀ y
  let O : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v | 1 / 5 < ‖eigenvectorResidual counterexampleDiagOp v‖ ^ 2}
  have hO_open : IsOpen O :=
    isOpen_lt continuous_const ((continuous_norm.comp
      (continuous_eigenvectorResidual counterexampleDiagOp)).pow 2)
  have hv_O : vStarCounter ∈ O := by
    change 1 / 5 < ‖eigenvectorResidual counterexampleDiagOp vStarCounter‖ ^ 2
    rw [norm_sq_eigenvectorResidual_vStarCounter]
    norm_num
  rcases exists_open_nhds_algV_mem hO_open hv_O 39 with
    ⟨U, V, _, hv_U, hV_open, he_V, htraj⟩
  let cyl : Set (ℕ → EuclideanSpace ℝ (Fin 3)) :=
    ((Finset.range 39 : Finset ℕ) : Set ℕ).pi (fun _ ↦ V)
  have hsub : cyl ⊆ {ω | 2 * ((3 : ℝ) + 1) * ‖counterexampleDiagOp‖ ^ 4 / ((39 : ℝ) + 1) <
      (Finset.Iic 39).inf' Finset.nonempty_Iic
        (fun k ↦ ‖eigenvectorResidual counterexampleDiagOp
          (algV counterexampleDiagOp v₀ y k ω)‖ ^ 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, opNorm_counterexampleDiagOp]
    rw [show (2 * ((3 : ℝ) + 1) * (1 : ℝ) ^ 4 / ((39 : ℝ) + 1)) = 1 / 5 by norm_num,
      Finset.lt_inf'_iff]
    intro k hk
    have hk_le : k ≤ 39 := Finset.mem_Iic.mp hk
    have hy_mem : ∀ j < 39, y j ω ∈ V := fun j hj ↦
      hω j (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
    have hmem := htraj vStarCounter (fun j ↦ y j ω) hv_U hy_mem k hk_le
    rw [← algV_eq_unit counterexampleDiagOp v₀ y k ω] at hmem
    exact hmem
  have hcyl_pos : 0 < P cyl := infinitePi_stdGaussian_pi_pos hV_open ⟨_, he_V⟩ 39
  exact lt_of_lt_of_le hcyl_pos (measure_mono hsub)

/-- Finite-step positive-probability counterexample on `CanonicalSampleSpace 3`: even when $v^0$
is uniformly distributed on $\mathbb{S}^2$ and independent of the Gaussian sequence $y$, exceeding
`2 * (3 + 1) * ‖A‖ ^ 4 / (39 + 1)` across all $k \le 39$ has strictly positive probability. -/
theorem prob_gt_expectation_bound_min_eigenvectorResidual_sq_pos_uniform :
    0 < canonicalProbMeasure 3
      {ω | 2 * ((3 : ℝ) + 1) * ‖counterexampleDiagOp‖ ^ 4 / ((39 : ℝ) + 1) <
        (Finset.Iic 39).inf' Finset.nonempty_Iic
          (fun k ↦ ‖eigenvectorResidual counterexampleDiagOp
            (algV counterexampleDiagOp (canonicalV₀ 3) (canonicalY 3) k ω)‖ ^ 2)} := by
  let O : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v | 1 / 5 < ‖eigenvectorResidual counterexampleDiagOp v‖ ^ 2}
  have hO_open : IsOpen O :=
    isOpen_lt continuous_const ((continuous_norm.comp
      (continuous_eigenvectorResidual counterexampleDiagOp)).pow 2)
  have hv_O : vStarCounter ∈ O := by
    change 1 / 5 < ‖eigenvectorResidual counterexampleDiagOp vStarCounter‖ ^ 2
    rw [norm_sq_eigenvectorResidual_vStarCounter]
    norm_num
  rcases exists_open_nhds_algV_mem hO_open hv_O 39 with
    ⟨U, V, hU_open, hv_U, hV_open, he_V, htraj⟩
  let Usphere : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Subtype.val ⁻¹' U
  have hUsphere_open : IsOpen Usphere := hU_open.preimage continuous_subtype_val
  have hv_Usphere : (⟨vStarCounter, mem_sphere_zero_iff_norm.mpr norm_vStarCounter⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ Usphere := hv_U
  let cyl : Set (ℕ → EuclideanSpace ℝ (Fin 3)) :=
    ((Finset.range 39 : Finset ℕ) : Set ℕ).pi (fun _ ↦ V)
  have hsub : Usphere ×ˢ cyl ⊆
      {ω | 2 * ((3 : ℝ) + 1) * ‖counterexampleDiagOp‖ ^ 4 / ((39 : ℝ) + 1) <
        (Finset.Iic 39).inf' Finset.nonempty_Iic
          (fun k ↦ ‖eigenvectorResidual counterexampleDiagOp
            (algV counterexampleDiagOp (canonicalV₀ 3) (canonicalY 3) k ω)‖ ^ 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, opNorm_counterexampleDiagOp]
    rw [show (2 * ((3 : ℝ) + 1) * (1 : ℝ) ^ 4 / ((39 : ℝ) + 1)) = 1 / 5 by norm_num,
      Finset.lt_inf'_iff]
    intro k hk
    have hk_le : k ≤ 39 := Finset.mem_Iic.mp hk
    have hv₀_mem : canonicalV₀ 3 ω ∈ U := hω.1
    have hy_mem : ∀ j < 39, canonicalY 3 j ω ∈ V := fun j hj ↦
      hω.2 j (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
    have hmem := htraj (canonicalV₀ 3 ω) (fun j ↦ canonicalY 3 j ω) hv₀_mem hy_mem k hk_le
    rw [← algV_eq_unit counterexampleDiagOp (canonicalV₀ 3) (canonicalY 3) k ω] at hmem
    exact hmem
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := nontrivial_euclideanSpace_of_one_le (by omega)
  have hU_pos : 0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) Usphere :=
    uniformSphereMeasure_pos_of_isOpen hUsphere_open ⟨_, hv_Usphere⟩
  have hcyl_pos :
      0 < (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin 3)))) cyl :=
    infinitePi_stdGaussian_pi_pos hV_open ⟨_, he_V⟩ 39
  have hprod_pos : 0 < canonicalProbMeasure 3 (Usphere ×ˢ cyl) := by
    rw [canonicalProbMeasure_def, Measure.prod_prod]
    exact ENNReal.mul_pos hU_pos.ne' hcyl_pos.ne'
  exact lt_of_lt_of_le hprod_pos (measure_mono hsub)

end FiniteStepCounterexample

/-! ### Exact one-step convergence in dimension two -/

section TwoDimConvergence

/-- In dimension two, starting from any unit vector `v` that is not a right singular vector of `A`
and any search sample `y` not collinear with `v`, a single `gaussUpdate` step attains the exact
operator norm `‖A‖`. -/
theorem norm_gaussUpdate_eq_opNorm_of_fin_two {m : ℕ}
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v y : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hns : ¬ IsRightSingularVector A v) (hy : orthProjCompl v y ≠ 0) :
    ‖A (gaussUpdate A v y)‖ = ‖A‖ := by
  let x : EuclideanSpace ℝ (Fin 2) := orthSearchDir v y
  have hx : ‖x‖ = 1 := norm_orthSearchDir_of_ne_zero hy
  have hvx : ⟪v, x⟫_ℝ = 0 := inner_orthSearchDir_left hv y
  have hxv : ⟪x, v⟫_ℝ = 0 := by rw [real_inner_comm, hvx]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![v, x]
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, hv, hx, hvx, hxv]
  have hspan_top : Submodule.span ℝ (Set.range f) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  have hexp : ∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪w, v⟫_ℝ • v + ⟪w, x⟫_ℝ • x := by
    intro w
    let r : EuclideanSpace ℝ (Fin 2) := w - (⟪w, v⟫_ℝ • v + ⟪w, x⟫_ℝ • x)
    have hrv : ⟪v, r⟫_ℝ = 0 := by
      simp only [r, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv, hvx]
      rw [real_inner_comm v w]
      ring
    have hrx : ⟪x, r⟫_ℝ = 0 := by
      simp only [r, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hx, hxv]
      rw [real_inner_comm x w]
      ring
    have hr_orth : r ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_range_iff_exists_fun] at hz
      rcases hz with ⟨c, rfl⟩
      rw [Fin.sum_univ_two]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        inner_add_left, real_inner_smul_left, hrv, hrx, mul_zero, add_zero]
    have hr_mem : r ∈ Submodule.span ℝ (Set.range f) := hspan_top ▸ Submodule.mem_top
    have hr0 : r = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hr_orth r hr_mem)
    exact sub_eq_zero.mp hr0
  have ha : stepA A v x ≠ 0 := by
    intro ha0
    have hgram : gramOp A v = (‖A v‖ ^ 2) • v := by
      calc gramOp A v = ⟪gramOp A v, v⟫_ℝ • v + ⟪gramOp A v, x⟫_ℝ • x := hexp (gramOp A v)
        _ = ‖A v‖ ^ 2 • v + stepA A v x • x := by
            rw [real_inner_comm v (gramOp A v), inner_gramOp_self A v,
              ← stepA_eq_inner_gramOp A v x]
        _ = (‖A v‖ ^ 2) • v := by rw [ha0, zero_smul, add_zero]
    rw [gramOp_apply] at hgram
    exact hns ((isRightSingularVector_iff A v).mpr ⟨hv, hgram⟩)
  obtain ⟨u, hu1, hu_lead⟩ := exists_unit_mem_leadingSingularSpace (by omega : 1 ≤ 2) A
  have hAu : ‖A u‖ = ‖A‖ := (norm_apply_eq_opNorm_iff_mem_leadingSingularSpace hu1).mpr hu_lead
  have hu_exp : u = ⟪u, v⟫_ℝ • v + ⟪u, x⟫_ℝ • x := hexp u
  have huv_ne : ⟪u, v⟫_ℝ ≠ 0 := by
    intro huv0
    have hu_col : u = ⟪u, x⟫_ℝ • x := by
      conv_lhs => rw [hu_exp]
      rw [huv0, zero_smul, zero_add]
    have hux_ne : ⟪u, x⟫_ℝ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hu_col
      simp [hu_col] at hu1
    have hu_eig : gramOp A u = (‖A‖ ^ 2) • u := by
      rw [gramOp_apply]
      exact (mem_leadingSingularSpace_iff A u).mp hu_lead
    have hsym : ⟪gramOp A v, x⟫_ℝ = ⟪v, gramOp A x⟫_ℝ := isSymmetric_gramOp A v x
    have hprod : ⟪u, x⟫_ℝ * stepA A v x = 0 := by
      calc ⟪u, x⟫_ℝ * stepA A v x
          = ⟪u, x⟫_ℝ * ⟪v, gramOp A x⟫_ℝ := by
              rw [stepA_eq_inner_gramOp A v x, hsym]
        _ = ⟪v, gramOp A (⟪u, x⟫_ℝ • x)⟫_ℝ := by
              rw [map_smul, real_inner_smul_right, mul_comm]
        _ = ⟪v, gramOp A u⟫_ℝ := by rw [← hu_col]
        _ = ⟪v, (‖A‖ ^ 2) • u⟫_ℝ := by rw [hu_eig]
        _ = ‖A‖ ^ 2 * ⟪u, v⟫_ℝ := by rw [real_inner_smul_right, real_inner_comm]
        _ = 0 := by rw [huv0, mul_zero]
    exact ha ((mul_eq_zero.mp hprod).resolve_left hux_ne)
  let τ : ℝ := ⟪u, x⟫_ℝ / ⟪u, v⟫_ℝ
  have hray : lineSearchObj A v x τ = ‖A‖ ^ 2 := by
    have hu_scaled : ⟪u, v⟫_ℝ • (v + τ • x) = u := by
      calc ⟪u, v⟫_ℝ • (v + τ • x)
          = ⟪u, v⟫_ℝ • v + (⟪u, v⟫_ℝ * τ) • x := by rw [smul_add, smul_smul]
        _ = ⟪u, v⟫_ℝ • v + ⟪u, x⟫_ℝ • x := by simp only [τ, mul_div_cancel₀ _ huv_ne]
        _ = u := hu_exp.symm
    have hnum : ‖A u‖ ^ 2 = ⟪u, v⟫_ℝ ^ 2 * ‖A (v + τ • x)‖ ^ 2 := by
      conv_lhs => rw [← hu_scaled]
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hden : ‖u‖ ^ 2 = ⟪u, v⟫_ℝ ^ 2 * ‖v + τ • x‖ ^ 2 := by
      conv_lhs => rw [← hu_scaled]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hden_pos : 0 < ‖v + τ • x‖ ^ 2 := by
      have hpos : 0 < ⟪u, v⟫_ℝ ^ 2 := sq_pos_of_ne_zero huv_ne
      nlinarith [hu1]
    rw [lineSearchObj_eq_rayleigh hv hx hvx τ]
    rw [div_eq_iff hden_pos.ne']
    have hsq_ne : ⟪u, v⟫_ℝ ^ 2 ≠ 0 := pow_ne_zero 2 huv_ne
    apply mul_left_cancel₀ hsq_ne
    calc ⟪u, v⟫_ℝ ^ 2 * ‖A (v + τ • x)‖ ^ 2 = ‖A u‖ ^ 2 := hnum.symm
      _ = ‖A‖ ^ 2 * ‖u‖ ^ 2 := by rw [hAu, hu1, one_pow, mul_one]
      _ = ⟪u, v⟫_ℝ ^ 2 * (‖A‖ ^ 2 * ‖v + τ • x‖ ^ 2) := by rw [hden]; ring
  have hge : ‖A‖ ^ 2 ≤ ‖A (gaussUpdate A v y)‖ ^ 2 := by
    calc ‖A‖ ^ 2 = lineSearchObj A v x τ := hray.symm
      _ ≤ lineSearchObj A v x (stepSize A v x) := lineSearchObj_le_stepSize ha τ
      _ = ‖A (stepUpdate A v x)‖ ^ 2 := (norm_apply_stepUpdate_sq A v x).symm
      _ = ‖A (gaussUpdate A v y)‖ ^ 2 := by rw [gaussUpdate_apply]
  have hle : ‖A (gaussUpdate A v y)‖ ≤ ‖A‖ := by
    calc ‖A (gaussUpdate A v y)‖ ≤ ‖A‖ * ‖gaussUpdate A v y‖ := A.le_opNorm _
      _ = ‖A‖ := by rw [norm_gaussUpdate hv y, mul_one]
  exact le_antisymm hle (by nlinarith [norm_nonneg (A (gaussUpdate A v y)), norm_nonneg A])

/-- In dimension two, for any unit vector `v` that is not a right singular vector of `A`, a single
Gaussian search update almost surely attains the exact operator norm `‖A‖`. -/
theorem ae_norm_gaussUpdate_eq_opNorm_of_fin_two {m : ℕ}
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hns : ¬ IsRightSingularVector A v) :
    ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin 2)), ‖A (gaussUpdate A v y)‖ = ‖A‖ := by
  have hne_top : (ℝ ∙ v) ≠ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
    intro htop
    have hle : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({v} : Set (EuclideanSpace ℝ (Fin 2)))
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hle
    omega
  have hae : ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin 2)), orthProjCompl v y ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (stdGaussian_submodule_eq_zero hne_top)
    simp only [Set.mem_ofPred_eq, not_not, orthProjCompl_apply, sub_eq_zero] at hy
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  filter_upwards [hae] with y hy
  exact norm_gaussUpdate_eq_opNorm_of_fin_two A hv hns hy

end TwoDimConvergence

/-! ### Analytical benchmark matrices -/

section Benchmarks

/-- Two-by-two upper-triangular matrix `[[1, ε], [0, 1]]` on $\mathbb{R}^2$. -/
noncomputable def failImpOp (ε : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![x.ofLp 0 + ε * x.ofLp 1, x.ofLp 1]
      map_add' x y := by
        ext i
        fin_cases i <;> simp [add_assoc, add_left_comm, mul_add]
      map_smul' c x := by
        ext i
        fin_cases i <;> simp [mul_add, mul_left_comm] }

/-- Unfolds `failImpOp`. -/
theorem failImpOp_def (ε : ℝ) :
    failImpOp ε =
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 0 + ε * x.ofLp 1, x.ofLp 1]
          map_add' := fun x y ↦ by
            ext i
            fin_cases i <;> simp [add_assoc, add_left_comm, mul_add]
          map_smul' := fun c x ↦ by
            ext i
            fin_cases i <;> simp [mul_add, mul_left_comm] } := by
  rfl

/-- Evaluates `failImpOp ε` at a vector. -/
@[simp] theorem failImpOp_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    failImpOp ε x = WithLp.toLp 2 ![x.ofLp 0 + ε * x.ofLp 1, x.ofLp 1] := by
  rfl

/-- Explicit adjoint action of `failImpOp ε`. -/
theorem adjoint_failImpOp (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (failImpOp ε).adjoint x = WithLp.toLp 2 ![x.ofLp 0, ε * x.ofLp 0 + x.ofLp 1] := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, failImpOp_apply, WithLp.ofLp_toLp, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Exact Gram matrix action of `gramOp (failImpOp ε)` corresponding to
`[[1, ε], [ε, 1 + ε^2]]`. -/
theorem gramOp_failImpOp_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gramOp (failImpOp ε) x =
      WithLp.toLp 2 ![x.ofLp 0 + ε * x.ofLp 1, ε * x.ofLp 0 + (1 + ε ^ 2) * x.ofLp 1] := by
  rw [gramOp_apply, adjoint_failImpOp]
  ext i
  fin_cases i <;> simp
  ring

/-- Larger eigenvalue $(\varepsilon^2 + \varepsilon \sqrt{\varepsilon^2 + 4} + 2) / 2$ of
`gramOp (failImpOp ε)`. -/
noncomputable def failImpLambdaMax (ε : ℝ) : ℝ :=
  (ε ^ 2 + ε * √(ε ^ 2 + 4) + 2) / 2

/-- Unfolds `failImpLambdaMax`. -/
theorem failImpLambdaMax_def :
    failImpLambdaMax = fun ε : ℝ ↦ (ε ^ 2 + ε * √(ε ^ 2 + 4) + 2) / 2 := by rfl

/-- Evaluates `failImpLambdaMax ε`. -/
@[simp] theorem failImpLambdaMax_apply (ε : ℝ) :
    failImpLambdaMax ε = (ε ^ 2 + ε * √(ε ^ 2 + 4) + 2) / 2 := by rfl

/-- Smaller eigenvalue $(\varepsilon^2 - \varepsilon \sqrt{\varepsilon^2 + 4} + 2) / 2$ of
`gramOp (failImpOp ε)`. -/
noncomputable def failImpLambdaMin (ε : ℝ) : ℝ :=
  (ε ^ 2 - ε * √(ε ^ 2 + 4) + 2) / 2

/-- Unfolds `failImpLambdaMin`. -/
theorem failImpLambdaMin_def :
    failImpLambdaMin = fun ε : ℝ ↦ (ε ^ 2 - ε * √(ε ^ 2 + 4) + 2) / 2 := by rfl

/-- Evaluates `failImpLambdaMin ε`. -/
@[simp] theorem failImpLambdaMin_apply (ε : ℝ) :
    failImpLambdaMin ε = (ε ^ 2 - ε * √(ε ^ 2 + 4) + 2) / 2 := by rfl

/-- Product of `failImpLambdaMax ε` and `failImpLambdaMin ε` equals `1`. -/
theorem failImpLambdaMax_mul_failImpLambdaMin (ε : ℝ) :
    failImpLambdaMax ε * failImpLambdaMin ε = 1 := by
  rw [failImpLambdaMax_apply, failImpLambdaMin_apply]
  have hs : √(ε ^ 2 + 4) ^ 2 = ε ^ 2 + 4 := Real.sq_sqrt (by positivity)
  calc (ε ^ 2 + ε * √(ε ^ 2 + 4) + 2) / 2 * ((ε ^ 2 - ε * √(ε ^ 2 + 4) + 2) / 2)
      = ((ε ^ 2 + 2) ^ 2 - ε ^ 2 * √(ε ^ 2 + 4) ^ 2) / 4 := by ring
    _ = ((ε ^ 2 + 2) ^ 2 - ε ^ 2 * (ε ^ 2 + 4)) / 4 := by rw [hs]
    _ = 1 := by ring

/-- Sum of `failImpLambdaMax ε` and `failImpLambdaMin ε` equals `ε ^ 2 + 2`. -/
theorem failImpLambdaMax_add_failImpLambdaMin (ε : ℝ) :
    failImpLambdaMax ε + failImpLambdaMin ε = ε ^ 2 + 2 := by
  rw [failImpLambdaMax_apply, failImpLambdaMin_apply]
  ring

/-- `failImpLambdaMax ε` satisfies the characteristic quadratic equation
`λ^2 - (ε^2 + 2) * λ + 1 = 0`. -/
theorem failImpLambdaMax_quad_eq (ε : ℝ) :
    failImpLambdaMax ε ^ 2 - (ε ^ 2 + 2) * failImpLambdaMax ε + 1 = 0 := by
  have hsum := failImpLambdaMax_add_failImpLambdaMin ε
  have hprod := failImpLambdaMax_mul_failImpLambdaMin ε
  linear_combination failImpLambdaMax ε * hsum - hprod

/-- `failImpLambdaMin ε` satisfies the characteristic quadratic equation
`λ^2 - (ε^2 + 2) * λ + 1 = 0`. -/
theorem failImpLambdaMin_quad_eq (ε : ℝ) :
    failImpLambdaMin ε ^ 2 - (ε ^ 2 + 2) * failImpLambdaMin ε + 1 = 0 := by
  have hsum := failImpLambdaMax_add_failImpLambdaMin ε
  have hprod := failImpLambdaMax_mul_failImpLambdaMin ε
  linear_combination failImpLambdaMin ε * hsum - hprod

/-- `failImpLambdaMin ε` is strictly positive for every `ε : ℝ`. -/
theorem failImpLambdaMin_pos (ε : ℝ) : 0 < failImpLambdaMin ε := by
  rw [failImpLambdaMin_apply]
  have hs : (ε * √(ε ^ 2 + 4)) ^ 2 < (ε ^ 2 + 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have habs : |ε * √(ε ^ 2 + 4)| < ε ^ 2 + 2 := by
    nlinarith [abs_nonneg (ε * √(ε ^ 2 + 4)), sq_abs (ε * √(ε ^ 2 + 4)), sq_nonneg ε]
  have hle : ε * √(ε ^ 2 + 4) ≤ |ε * √(ε ^ 2 + 4)| := le_abs_self _
  linarith

/-- `failImpLambdaMax ε` is strictly positive for every `ε : ℝ`. -/
theorem failImpLambdaMax_pos (ε : ℝ) : 0 < failImpLambdaMax ε := by
  have hmin := failImpLambdaMin_pos ε
  have hprod := failImpLambdaMax_mul_failImpLambdaMin ε
  nlinarith

/-- For `0 < ε`, `failImpLambdaMin ε < failImpLambdaMax ε`. -/
theorem failImpLambdaMin_lt_failImpLambdaMax {ε : ℝ} (hε : 0 < ε) :
    failImpLambdaMin ε < failImpLambdaMax ε := by
  rw [failImpLambdaMin_apply, failImpLambdaMax_apply]
  have hs : 0 < √(ε ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  linarith [mul_pos hε hs]

private theorem gramOp_failImpOp_eigenvector {ε μ : ℝ}
    (hq : μ ^ 2 - (ε ^ 2 + 2) * μ + 1 = 0) :
    gramOp (failImpOp ε) (WithLp.toLp 2 ![ε, μ - 1]) =
      μ • WithLp.toLp 2 ![ε, μ - 1] := by
  have h0 : (gramOp (failImpOp ε) (WithLp.toLp 2 ![ε, μ - 1])).ofLp 0 =
      (μ • WithLp.toLp 2 ![ε, μ - 1]).ofLp 0 := by
    rw [gramOp_failImpOp_apply]; simp; ring
  have h1 : (gramOp (failImpOp ε) (WithLp.toLp 2 ![ε, μ - 1])).ofLp 1 =
      (μ • WithLp.toLp 2 ![ε, μ - 1]).ofLp 1 := by
    rw [gramOp_failImpOp_apply]; simp; linear_combination -hq
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Exact characterization of the eigenvalues of `gramOp (failImpOp ε)` for `0 < ε`. -/
theorem hasEigenvalue_gramOp_failImpOp_iff {ε : ℝ} (hε : 0 < ε) (μ : ℝ) :
    Module.End.HasEigenvalue (gramOp (failImpOp ε)).toLinearMap μ ↔
      μ = failImpLambdaMax ε ∨ μ = failImpLambdaMin ε := by
  constructor
  · intro hμ
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff] at hu_mem
    have h0 := congrFun (congrArg WithLp.ofLp hu_mem) 0
    have h1 := congrFun (congrArg WithLp.ofLp hu_mem) 1
    change (gramOp (failImpOp ε) u).ofLp 0 = μ * u.ofLp 0 at h0
    change (gramOp (failImpOp ε) u).ofLp 1 = μ * u.ofLp 1 at h1
    rw [gramOp_failImpOp_apply] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hu0_ne : u.ofLp 0 ≠ 0 := by
      intro hz
      rw [hz, zero_add, mul_zero] at h0
      have hu1_eq : u.ofLp 1 = 0 := (mul_eq_zero.mp h0).resolve_left hε.ne'
      apply hu_ne
      ext i
      fin_cases i <;> simp [hz, hu1_eq]
    have hquad : μ ^ 2 - (ε ^ 2 + 2) * μ + 1 = 0 := by
      have hmul : (μ ^ 2 - (ε ^ 2 + 2) * μ + 1) * u.ofLp 0 = 0 := by
        linear_combination (1 + ε ^ 2 - μ) * h0 - ε * h1
      exact (mul_eq_zero.mp hmul).resolve_right hu0_ne
    have hfac : (μ - failImpLambdaMax ε) * (μ - failImpLambdaMin ε) = 0 := by
      have hsum := failImpLambdaMax_add_failImpLambdaMin ε
      have hprod := failImpLambdaMax_mul_failImpLambdaMin ε
      linear_combination hquad - μ * hsum + hprod
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | rfl)
    · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, failImpLambdaMax ε - 1]
      have hv_ne : v ≠ 0 := by
        intro h0
        have hc : ε = 0 := by simpa [v] using congrFun (congrArg WithLp.ofLp h0) 0
        exact hε.ne' hc
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv_ne⟩
      rw [Module.End.mem_eigenspace_iff]
      exact gramOp_failImpOp_eigenvector (failImpLambdaMax_quad_eq ε)
    · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, failImpLambdaMin ε - 1]
      have hv_ne : v ≠ 0 := by
        intro h0
        have hc : ε = 0 := by simpa [v] using congrFun (congrArg WithLp.ofLp h0) 0
        exact hε.ne' hc
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv_ne⟩
      rw [Module.End.mem_eigenspace_iff]
      exact gramOp_failImpOp_eigenvector (failImpLambdaMin_quad_eq ε)

/-- Exact operator norm `‖failImpOp ε‖ = √(failImpLambdaMax ε)` for `0 ≤ ε`. -/
theorem opNorm_failImpOp {ε : ℝ} (hε : 0 ≤ ε) :
    ‖failImpOp ε‖ = √(failImpLambdaMax ε) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hid : failImpOp 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      ext x i
      fin_cases i <;> simp
    have hlam : failImpLambdaMax 0 = 1 := by simp [failImpLambdaMax_apply]
    have hne : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
      nontrivial_euclideanSpace_of_one_le (by omega)
    rw [hid, hlam, Real.sqrt_one, ContinuousLinearMap.norm_id]
  · set lam := failImpLambdaMax ε
    have hq : lam ^ 2 - (ε ^ 2 + 2) * lam + 1 = 0 := failImpLambdaMax_quad_eq ε
    have hlam_gt1 : 1 < lam := by
      have hs : 0 < √(ε ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
      simp only [lam, failImpLambdaMax_apply]
      nlinarith [mul_pos hε_pos hs, sq_nonneg ε]
    have hub : ‖failImpOp ε‖ ≤ √lam := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hsq : ‖failImpOp ε x‖ ^ 2 ≤ lam * ‖x‖ ^ 2 := by
        have hdiff : (lam - 1) * (lam * ‖x‖ ^ 2 - ‖failImpOp ε x‖ ^ 2) =
            ((lam - 1) * x.ofLp 0 - ε * x.ofLp 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [failImpOp_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
            Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination x.ofLp 1 ^ 2 * hq
        have hnonneg : 0 ≤ (lam - 1) * (lam * ‖x‖ ^ 2 - ‖failImpOp ε x‖ ^ 2) := by
          rw [hdiff]; exact sq_nonneg _
        have hrem : 0 ≤ lam * ‖x‖ ^ 2 - ‖failImpOp ε x‖ ^ 2 :=
          nonneg_of_mul_nonneg_right hnonneg (by linarith)
        linarith
      have hrhs : (√lam * ‖x‖) ^ 2 = lam * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (failImpLambdaMax_pos ε).le]
      have hm : 0 ≤ √lam * ‖x‖ := mul_nonneg (Real.sqrt_nonneg lam) (norm_nonneg x)
      nlinarith [norm_nonneg (failImpOp ε x)]
    have hlb : √lam ≤ ‖failImpOp ε‖ := by
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, lam - 1]
      have hv_ne : v ≠ 0 := by
        intro h0
        have hc : ε = 0 := by simpa [v] using congrFun (congrArg WithLp.ofLp h0) 0
        exact hε_pos.ne' hc
      have hgram : gramOp (failImpOp ε) v = lam • v := gramOp_failImpOp_eigenvector hq
      have hAv_sq : ‖failImpOp ε v‖ ^ 2 = lam * ‖v‖ ^ 2 := by
        rw [← inner_gramOp_self, hgram, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hle : ‖failImpOp ε v‖ ≤ ‖failImpOp ε‖ * ‖v‖ := (failImpOp ε).le_opNorm v
      have hle_sq : lam * ‖v‖ ^ 2 ≤ (‖failImpOp ε‖ * ‖v‖) ^ 2 := by
        rw [← hAv_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      have hlam_le : lam ≤ ‖failImpOp ε‖ ^ 2 := by
        have h1 : lam * ‖v‖ ^ 2 ≤ ‖failImpOp ε‖ ^ 2 * ‖v‖ ^ 2 := by
          calc lam * ‖v‖ ^ 2 ≤ (‖failImpOp ε‖ * ‖v‖) ^ 2 := hle_sq
            _ = ‖failImpOp ε‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
        exact le_of_mul_le_mul_right h1 hv_sq_pos
      calc √lam ≤ √(‖failImpOp ε‖ ^ 2) := Real.sqrt_le_sqrt hlam_le
        _ = ‖failImpOp ε‖ := Real.sqrt_sq (norm_nonneg _)
    exact le_antisymm hub hlb

/-- Exact eigenvalue ratio identity for `failImpOp ε`. -/
theorem failImpLambdaMax_div_failImpLambdaMin (ε : ℝ) :
    failImpLambdaMax ε / failImpLambdaMin ε =
      (1 + ε ^ 2 / 2 + ε / 2 * √(ε ^ 2 + 4)) ^ 2 := by
  have hprod := failImpLambdaMax_mul_failImpLambdaMin ε
  have hmin_ne : failImpLambdaMin ε ≠ 0 := (failImpLambdaMin_pos ε).ne'
  have hmax_eq : failImpLambdaMax ε = 1 + ε ^ 2 / 2 + ε / 2 * √(ε ^ 2 + 4) := by
    rw [failImpLambdaMax_apply]; ring
  rw [← hmax_eq, div_eq_iff hmin_ne]
  calc failImpLambdaMax ε = failImpLambdaMax ε * 1 := (mul_one _).symm
    _ = failImpLambdaMax ε * (failImpLambdaMax ε * failImpLambdaMin ε) := by rw [hprod]
    _ = failImpLambdaMax ε ^ 2 * failImpLambdaMin ε := by ring

/-- First-order asymptotic behavior `λ_max(ε) / λ_min(ε) - 1 = O(ε)` as `ε → 0⁺`. -/
theorem isBigO_failImpLambdaMax_div_failImpLambdaMin_sub_one :
    (fun ε : ℝ ↦ failImpLambdaMax ε / failImpLambdaMin ε - 1) =O[𝓝[>] (0 : ℝ)] id := by
  refine Asymptotics.IsBigO.of_bound (8 : ℝ) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hs_le : √(ε ^ 2 + 4) ≤ 3 := by
    calc √(ε ^ 2 + 4) ≤ √(3 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hs_nonneg : 0 ≤ √(ε ^ 2 + 4) := Real.sqrt_nonneg _
  have hmax_ge : 1 ≤ failImpLambdaMax ε := by
    rw [failImpLambdaMax_apply]
    nlinarith [mul_nonneg hε0.le hs_nonneg, sq_nonneg ε]
  have hmax_le : failImpLambdaMax ε ≤ 3 := by
    rw [failImpLambdaMax_apply]
    nlinarith
  have hid : failImpLambdaMax ε / failImpLambdaMin ε - 1 =
      ε * ((ε + √(ε ^ 2 + 4)) / 2 * (failImpLambdaMax ε + 1)) := by
    rw [failImpLambdaMax_div_failImpLambdaMin]
    have hmax_eq : failImpLambdaMax ε = 1 + ε ^ 2 / 2 + ε / 2 * √(ε ^ 2 + 4) := by
      rw [failImpLambdaMax_apply]; ring
    rw [← hmax_eq]
    calc failImpLambdaMax ε ^ 2 - 1
        = (failImpLambdaMax ε - 1) * (failImpLambdaMax ε + 1) := by ring
      _ = (ε * ((ε + √(ε ^ 2 + 4)) / 2)) * (failImpLambdaMax ε + 1) := by
          rw [hmax_eq]; ring
      _ = ε * ((ε + √(ε ^ 2 + 4)) / 2 * (failImpLambdaMax ε + 1)) := by ring
  rw [hid, Real.norm_eq_abs, abs_mul, id_eq, Real.norm_eq_abs]
  have hfac_nonneg : 0 ≤ (ε + √(ε ^ 2 + 4)) / 2 * (failImpLambdaMax ε + 1) := by positivity
  have hfac_le : (ε + √(ε ^ 2 + 4)) / 2 * (failImpLambdaMax ε + 1) ≤ 8 := by nlinarith
  rw [abs_of_nonneg hfac_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right hfac_le (abs_nonneg ε)

/-- Planar rotation operator `[[cos α, sin α], [-sin α, cos α]]` on $\mathbb{R}^2$. -/
noncomputable def rotationOp (α : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2
        ![Real.cos α * x.ofLp 0 + Real.sin α * x.ofLp 1,
          -Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1]
      map_add' x y := by
        ext i
        fin_cases i <;> simp [mul_add] <;> ring
      map_smul' c x := by
        ext i
        fin_cases i <;> simp [mul_add] <;> ring }

/-- Unfolds `rotationOp`. -/
theorem rotationOp_def (α : ℝ) :
    rotationOp α =
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2
            ![Real.cos α * x.ofLp 0 + Real.sin α * x.ofLp 1,
              -Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1]
          map_add' := fun x y ↦ by
            ext i
            fin_cases i <;> simp [mul_add] <;> ring
          map_smul' := fun c x ↦ by
            ext i
            fin_cases i <;> simp [mul_add] <;> ring } := by
  rfl

/-- Evaluates `rotationOp α` at a vector. -/
@[simp] theorem rotationOp_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotationOp α x = WithLp.toLp 2
      ![Real.cos α * x.ofLp 0 + Real.sin α * x.ofLp 1,
        -Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1] := by
  rfl

/-- `rotationOp α` preserves Euclidean norms. -/
theorem norm_rotationOp (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ‖rotationOp α x‖ = ‖x‖ := by
  have hsq : ‖rotationOp α x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [rotationOp_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.cos_sq_add_sin_sq α
    calc (Real.cos α * x.ofLp 0 + Real.sin α * x.ofLp 1) ^ 2 +
          (-Real.sin α * x.ofLp 0 + Real.cos α * x.ofLp 1) ^ 2
        = (Real.cos α ^ 2 + Real.sin α ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by ring
      _ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by rw [hcs, one_mul]
  nlinarith [norm_nonneg (rotationOp α x), norm_nonneg x]

/-- The adjoint of `rotationOp α` is the inverse rotation `rotationOp (-α)`. -/
theorem adjoint_rotationOp (α : ℝ) : (rotationOp α).adjoint = rotationOp (-α) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, rotationOp_apply, WithLp.ofLp_toLp, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_neg, Real.sin_neg]
  ring

/-- `rotationOp α` is orthogonal: its Gram operator is the identity. -/
theorem gramOp_rotationOp (α : ℝ) :
    gramOp (rotationOp α) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i
  rw [gramOp_apply, adjoint_rotationOp]
  have hcs := Real.cos_sq_add_sin_sq α
  fin_cases i
  · simp [Real.cos_neg, Real.sin_neg]
    linear_combination x.ofLp 0 * hcs
  · simp [Real.cos_neg, Real.sin_neg]
    linear_combination x.ofLp 1 * hcs

/-- The operator norm of `rotationOp α` is `1` for every angle `α`. -/
@[simp] theorem opNorm_rotationOp (α : ℝ) : ‖rotationOp α‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [norm_rotationOp, one_mul]
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Fin.sum_univ_two]
      nlinarith [norm_nonneg e₀]
    calc (1 : ℝ) = ‖e₀‖ := he₀.symm
      _ = ‖rotationOp α e₀‖ := (norm_rotationOp α e₀).symm
      _ ≤ ‖rotationOp α‖ * ‖e₀‖ := (rotationOp α).le_opNorm e₀
      _ = ‖rotationOp α‖ := by rw [he₀, mul_one]

/-- Three-dimensional diagonal operator `diag(1, 1, 0)` on $\mathbb{R}^3$. -/
noncomputable def diag110Op : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, 0]
      map_add' x y := by ext i; fin_cases i <;> simp
      map_smul' c x := by ext i; fin_cases i <;> simp }

/-- Unfolds `diag110Op`. -/
theorem diag110Op_def :
    diag110Op =
      LinearMap.toContinuousLinearMap
        { toFun := fun x : EuclideanSpace ℝ (Fin 3) ↦
            WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, (0 : ℝ)]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp } := by
  rfl

/-- Evaluates `diag110Op` at a vector. -/
@[simp] theorem diag110Op_apply (x : EuclideanSpace ℝ (Fin 3)) :
    diag110Op x = WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, 0] := by
  rfl

/-- `diag110Op` is idempotent and symmetric: `gramOp diag110Op = diag110Op`. -/
theorem gramOp_diag110Op_apply (x : EuclideanSpace ℝ (Fin 3)) :
    gramOp diag110Op x = WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, 0] := by
  have hadj : diag110Op.adjoint = diag110Op := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
  rw [gramOp_apply, hadj]
  ext i
  fin_cases i <;> simp

/-- The operator norm of `diag110Op` is `1`. -/
@[simp] theorem opNorm_diag110Op : ‖diag110Op‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul]
    have hsq : ‖diag110Op x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : ‖diag110Op x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [diag110Op_apply]
      rw [h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (x.ofLp 2)]
    nlinarith [norm_nonneg (diag110Op x), norm_nonneg x]
  · let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Fin.sum_univ_three]
      nlinarith [norm_nonneg e₀]
    have himg : ‖diag110Op e₀‖ = 1 := by
      have hsq : ‖diag110Op e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Fin.sum_univ_three]
      nlinarith [norm_nonneg (diag110Op e₀)]
    calc (1 : ℝ) = ‖diag110Op e₀‖ := himg.symm
      _ ≤ ‖diag110Op‖ * ‖e₀‖ := diag110Op.le_opNorm e₀
      _ = ‖diag110Op‖ := by rw [he₀, mul_one]

/-- The leading right singular space of `diag110Op` has dimension `2`. -/
theorem finrank_leadingSingularSpace_diag110Op :
    Module.finrank ℝ (leadingSingularSpace diag110Op) = 2 := by
  let e : leadingSingularSpace diag110Op ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun u := fun j ↦ u.1.ofLp ⟨j.1, by omega⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun p := ⟨WithLp.toLp 2 ![p 0, p 1, 0], by
        rw [mem_leadingSingularSpace_iff, ← gramOp_apply, gramOp_diag110Op_apply,
          opNorm_diag110Op, one_pow, one_smul]
        rfl⟩
      left_inv u := by
        have hu := (mem_leadingSingularSpace_iff diag110Op u.1).mp u.2
        rw [← gramOp_apply, gramOp_diag110Op_apply, opNorm_diag110Op, one_pow, one_smul] at hu
        have h2 : u.1.ofLp 2 = 0 := (congrFun (congrArg WithLp.ofLp hu) 2).symm
        ext i
        fin_cases i <;> simp [h2]
      right_inv p := by ext j; fin_cases j <;> rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- Coordinate projection functional `[1, 0, ..., 0]` from $\mathbb{R}^d$ to $\mathbb{R}^1$. -/
noncomputable def rowUnitOp (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ if h : 0 < d then x.ofLp ⟨0, h⟩ else 0)
      map_add' x y := by ext _; by_cases h : 0 < d <;> simp [h]
      map_smul' c x := by ext _; by_cases h : 0 < d <;> simp [h] }

/-- Unfolds `rowUnitOp`. -/
theorem rowUnitOp_def (d : ℕ) :
    rowUnitOp d =
      LinearMap.toContinuousLinearMap
        { toFun := fun x : EuclideanSpace ℝ (Fin d) ↦
            WithLp.toLp 2 (fun _ : Fin 1 ↦ if h : 0 < d then x.ofLp ⟨0, h⟩ else (0 : ℝ))
          map_add' := fun x y ↦ by ext _; by_cases h : 0 < d <;> simp [h]
          map_smul' := fun c x ↦ by ext _; by_cases h : 0 < d <;> simp [h] } := by
  rfl

/-- Evaluates `rowUnitOp d` at a vector. -/
@[simp] theorem rowUnitOp_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rowUnitOp d x = WithLp.toLp 2 (fun _ : Fin 1 ↦ if h : 0 < d then x.ofLp ⟨0, h⟩ else 0) := by
  rfl

/-- Evaluates `rowUnitOp d` in positive dimension `1 ≤ d` as `WithLp.toLp 2 ![x.ofLp ⟨0, hd⟩]`. -/
theorem rowUnitOp_apply_of_pos {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    rowUnitOp d x = WithLp.toLp 2 ![x.ofLp ⟨0, hd⟩] := by
  ext i
  rw [Fin.eq_zero i]
  simp only [rowUnitOp_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  split_ifs
  · rfl
  · omega

/-- For `1 ≤ d`, the operator norm of `rowUnitOp d` is `1`. -/
theorem opNorm_rowUnitOp {d : ℕ} (hd : 1 ≤ d) : ‖rowUnitOp d‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul]
    have hsq : ‖rowUnitOp d x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, rowUnitOp_apply_of_pos hd]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_one, Matrix.cons_val_zero]
      exact Finset.single_le_sum (f := fun i : Fin d ↦ x.ofLp i ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
    nlinarith [norm_nonneg (rowUnitOp d x), norm_nonneg x]
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e₀, EuclideanSpace.single]
      nlinarith [norm_nonneg e₀]
    have himg : ‖rowUnitOp d e₀‖ = 1 := by
      have hsq : ‖rowUnitOp d e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, rowUnitOp_apply_of_pos hd]
        simp [e₀, EuclideanSpace.single]
      nlinarith [norm_nonneg (rowUnitOp d e₀)]
    calc (1 : ℝ) = ‖rowUnitOp d e₀‖ := himg.symm
      _ ≤ ‖rowUnitOp d‖ * ‖e₀‖ := (rowUnitOp d).le_opNorm e₀
      _ = ‖rowUnitOp d‖ := by rw [he₀, mul_one]

/-- Exact Gram matrix action `gramOp (rowUnitOp d)` corresponding to `diag(1, 0, ..., 0)` for
`1 ≤ d`. -/
theorem gramOp_rowUnitOp_apply {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (gramOp (rowUnitOp d) x).ofLp i = if i.1 = 0 then x.ofLp ⟨0, hd⟩ else 0 := by
  let target : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ if j.1 = 0 then x.ofLp ⟨0, hd⟩ else 0)
  have heq : gramOp (rowUnitOp d) x = target := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_gramOp_left, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, rowUnitOp_apply_of_pos hd,
      rowUnitOp_apply_of_pos hd]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, target]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      simp [hj0]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨0, hd⟩ : Fin d)) hmem
  rw [heq]

end Benchmarks

end Papers.arxiv_2410_08297
end
