module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.Benchmarks
public import Papers.arxiv_2405_18926.ConvergenceRN
public import Papers.arxiv_2405_18926.GreedyAppendix
public import Papers.arxiv_2405_18926.RelativeSizeLinear
public import Papers.arxiv_2405_18926.StarConvexity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Joint Non-Vacuity on Regularized Binary Logistic Regression

End-to-end instantiation of all main convergence theorems from
`UN.tex` (`arXiv:2405.18926v2`) on the concrete non-quadratic 2D
$\ell_2$-regularized binary logistic regression objective `sampleLogisticObj` (`μ = 10⁻³`,
initialized at `x₀ = 10 • allOnes 2`, lines 720–726):

- Quadratic-eigenvalue derivation of `HasBoundedBregman` and `HasBoundedRelativeSize` (`s = 2`)
  for general `HasPosDefHessian` objectives and `logisticRegressionObj a b μ`;
- Simultaneous local-norm Hölder smoothness of `sampleLogisticObj` across all `q ∈ [2, 4]` with
  explicit strictly positive smoothness constants `sampleLogisticM q` and
  `not_const_gradHessian_sampleLogisticObj`;
- Joint non-vacuity wiring on `sampleLogisticObj` for:
  - Theorem 3 & Theorem 4 (`rnSeq`),
  - Theorem 5 (`unSeq` across all `q ∈ [2, 4]`),
  - Corollary 1 (`grlsSeq` across all `q ∈ [2, 4]`) and Corollary 2 (`greedySeq` across all
    `q ∈ [2, 4]` with explicit Appendix B gradient bound `c_bar = 250`),
  - Definition 3 & Theorem 7 (`\label{th:optami_superlinear}`, `IsUniformlyStarConvex` at
    `s = 2`, `regTaylorSeq`, `greedySeq`, and `IsThirdOrderOptamiSeq` at `q = 4`),
  - Definition 2, Theorem 6/8 (`\label{th:doikov_linear_from_main}` at `s = q = 2`), and
    Theorem 10 (`\label{th:linrate2}` at `s = 2 < q = 3`, with an explicit `k = 1` non-vacuous
    witness for `rnSeq` plus all four universal `rnSeq`, `unSeq`, `grlsSeq`, `greedySeq` bounds).

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v2`):
  - Section 7 (`\label{eq:logistic}`, lines 720–726) jointly instantiating Theorems 3–8 and 10,
    Corollaries 1–2, and Definitions 2–3.

## Formalization notes

None (all downstream theorems are instantiated in their repaired forms).
-/

public section

namespace Papers.arxiv_2405_18926

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

/-! ### Eigenvalue-based Bregman and relative-size bounds -/

section EigenvalueBregman

variable {d : ℕ}

/-- Applying the mean value theorem along the segment between `x` and `y` under uniform Hessian
eigenvalue bounds `μ * ‖h‖ ^ 2 ≤ ⟪H_z h, h⟫_ℝ ≤ L * ‖h‖ ^ 2` yields
`μ * ‖x - y‖ ^ 2 ≤ bregmanSymm f x y ≤ L * ‖x - y‖ ^ 2`. -/
theorem HasPosDefHessian.bregmanSymm_bounds_of_eigenvalue_bounds
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {μ L : ℝ}
    (heig : ∀ z h : EuclideanSpace ℝ (Fin d),
      μ * ‖h‖ ^ 2 ≤ ⟪gradHessian f z h, h⟫_ℝ ∧ ⟪gradHessian f z h, h⟫_ℝ ≤ L * ‖h‖ ^ 2)
    (x y : EuclideanSpace ℝ (Fin d)) :
    μ * ‖x - y‖ ^ 2 ≤ bregmanSymm f x y ∧ bregmanSymm f x y ≤ L * ‖x - y‖ ^ 2 := by
  let w := x - y
  let φ : ℝ → ℝ := fun τ ↦ ⟪gradient f (y + τ • w), w⟫_ℝ
  let φ' : ℝ → ℝ := fun τ ↦ ⟪gradHessian f (y + τ • w) w, w⟫_ℝ
  have hdiff_grad : Differentiable ℝ (gradient f) := fun z ↦
    differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
      ((hf.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
  have hline : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ y + t • w) w τ := fun τ ↦ by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const w).const_add y
  have hderiv : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ := fun τ ↦ by
    have hg : HasDerivAt (fun t : ℝ ↦ gradient f (y + t • w))
        (gradHessian f (y + τ • w) w) τ := by
      simpa only [Function.comp_def] using
        (hasFDerivAt_gradHessian (hdiff_grad (y + τ • w))).comp_hasDerivAt τ (hline τ)
    simpa [φ, φ'] using hg.inner ℝ (hasDerivAt_const τ w)
  obtain ⟨c, -, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun τ _ ↦ (hderiv τ).continuousAt.continuousWithinAt) fun τ _ ↦ hderiv τ
  have hdiff_eq : φ 1 - φ 0 = bregmanSymm f x y := by
    dsimp [φ, w]
    rw [one_smul, zero_smul, add_zero, add_sub_cancel, ← inner_sub_left, bregmanSymm_def]
  rw [sub_zero, div_one, hdiff_eq] at hc_eq
  rw [← hc_eq]
  exact heig (y + c • w) w

/-- Under `HasPosDefHessian f` and `μ * ‖h‖ ^ 2 ≤ ⟪H_z h, h⟫_ℝ ≤ L * ‖h‖ ^ 2` (`0 < μ`, `0 < L`),
any bounded level-set diameter `D` yields `HasBoundedBregman f x₀ ((L / μ) * D ^ 2)` and
`HasBoundedRelativeSize f x₀ 2 ((L / μ) * D ^ 2) ((L / μ) * D)`. -/
theorem HasPosDefHessian.hasBoundedBregman_and_relativeSize_two_of_eigenvalue_bounds
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {μ L D : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (heig : ∀ z h : EuclideanSpace ℝ (Fin d),
      μ * ‖h‖ ^ 2 ≤ ⟪gradHessian f z h, h⟫_ℝ ∧ ⟪gradHessian f z h, h⟫_ℝ ≤ L * ‖h‖ ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hD : HasBoundedLevelSet f x₀ D) :
    let V := (L / μ) * D ^ 2
    HasBoundedBregman f x₀ V ∧ HasBoundedRelativeSize f x₀ 2 V ((L / μ) * D) := by
  intro V
  have hV_nn : 0 ≤ V := mul_nonneg (div_nonneg hL.le hμ.le) (sq_nonneg D)
  have hV : HasBoundedBregman f x₀ V := by
    refine hasBoundedBregman_iff.mpr ⟨hV_nn, fun x hx y hy ↦ ?_⟩
    have hbr := (hf.bregmanSymm_bounds_of_eigenvalue_bounds heig x y).2
    have hloc_lo : μ * ‖x - y‖ ^ 2 ≤ localNorm f x (x - y) ^ 2 := by
      rw [hf.localNorm_sq]; exact (heig x (x - y)).1
    have hloc_D : localNorm f x (x - y) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (localNorm_nonneg f x (x - y)) (hD.localNorm_sub_le hx hy) 2
    calc bregmanSymm f x y ≤ L * ‖x - y‖ ^ 2 := hbr
      _ = (L / μ) * (μ * ‖x - y‖ ^ 2) := by field_simp [hμ.ne']
      _ ≤ (L / μ) * D ^ 2 := mul_le_mul_of_nonneg_left (hloc_lo.trans hloc_D)
          (div_nonneg hL.le hμ.le)
  refine ⟨hV, ?_⟩
  have hrel := hasBoundedRelativeSize_of_rpow_le (f := f) (x₀ := x₀) (V := V) (s := 2)
    (μ_s := μ / L) le_rfl (div_pos hμ hL) hV fun x hx y hy ↦ by
      have hbr := (hf.bregmanSymm_bounds_of_eigenvalue_bounds heig x y).1
      have hloc_hi : localNorm f x (x - y) ^ 2 ≤ L * ‖x - y‖ ^ 2 := by
        rw [hf.localNorm_sq]; exact (heig x (x - y)).2
      rw [Real.rpow_two]
      calc (μ / L) * localNorm f x (x - y) ^ 2 ≤ (μ / L) * (L * ‖x - y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hloc_hi (div_nonneg hμ.le hL.le)
        _ = μ * ‖x - y‖ ^ 2 := by field_simp [hL.ne']
        _ ≤ bregmanSymm f x y := hbr
  have hsqrt : (V / (μ / L)) ^ (1 / (2 : ℝ)) = (L / μ) * D := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (((L / μ) * D ^ 2) / (μ / L))
        = Real.sqrt (((L / μ) * D) ^ 2) := by congr 1; field_simp [hμ.ne', hL.ne']
      _ = (L / μ) * D := Real.sqrt_sq (mul_nonneg (div_nonneg hL.le hμ.le) hD.nonneg)
  simpa only [hsqrt] using hrel

end EigenvalueBregman

/-! ### General `logisticRegressionObj` star-convexity and relative-size properties -/

section LogisticObjProperties

variable {n d : ℕ}

/-- Every regularized logistic regression objective `logisticRegressionObj a b μ` (`0 < μ`)
satisfies `IsUniformlyStarConvex` at degree `s = 2` with `μ_2 = μ / logisticEigMax a b μ`. -/
theorem isUniformlyStarConvex_logisticRegressionObj
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (x_star : EuclideanSpace ℝ (Fin d)) :
    IsUniformlyStarConvex (logisticRegressionObj a b μ) x_star 2
      (μ / logisticEigMax a b μ) :=
  (hasPosDefHessian_logisticRegressionObj a b hμ).isUniformlyStarConvex_of_eigenvalue_bounds
    hμ.le (logisticEigMax_pos a b hμ) (eigenvalue_bounds_logisticRegressionObj a b hμ).2 x_star

/-- Every regularized logistic regression objective `logisticRegressionObj a b μ` (`0 < μ`)
has bounded Bregman symmetrization and `2`-relative size on any initial sublevel set. -/
theorem hasBoundedRelativeSize_two_logisticRegressionObj
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {μ D : ℝ} (hμ : 0 < μ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hD : HasBoundedLevelSet (logisticRegressionObj a b μ) x₀ D) :
    let L := logisticEigMax a b μ
    let V := (L / μ) * D ^ 2
    HasBoundedBregman (logisticRegressionObj a b μ) x₀ V ∧
      HasBoundedRelativeSize (logisticRegressionObj a b μ) x₀ 2 V ((L / μ) * D) :=
  (hasPosDefHessian_logisticRegressionObj a b hμ)
    |>.hasBoundedBregman_and_relativeSize_two_of_eigenvalue_bounds
      hμ (logisticEigMax_pos a b hμ) (eigenvalue_bounds_logisticRegressionObj a b hμ).2 hD

end LogisticObjProperties

/-! ### Concrete joint non-vacuity on `sampleLogisticObj` (`UN.tex`, lines 720–726) -/

section SampleLogisticWitness

/-- Canonical Section 7 initial point `x₀ = 10 • [1, 1]^T ∈ ℝ^2` (`UN.tex`, line 726). -/
noncomputable def sampleLogisticInit : EuclideanSpace ℝ (Fin 2) := (10 : ℝ) • allOnes 2

lemma sampleLogisticInit_def : sampleLogisticInit = (10 : ℝ) • allOnes 2 := by
  unfold sampleLogisticInit; rfl

/-- Exact feature eigenvalue bound
`logisticEigMax sampleLogisticData sampleLogisticLabels (1 / 1000) = 251 / 1000`. -/
theorem logisticEigMax_sampleLogistic :
    logisticEigMax sampleLogisticData sampleLogisticLabels (1 / 1000) = 251 / 1000 := by
  rw [logisticEigMax_def, Fin.sum_univ_two, sampleLogisticData_zero, sampleLogisticData_one,
    sampleLogisticLabels_zero, sampleLogisticLabels_one]
  simp; norm_num

/-- Exact third moment `logisticMoment3 sampleLogisticData sampleLogisticLabels = 1 / 4`. -/
theorem logisticMoment3_sampleLogistic :
    logisticMoment3 sampleLogisticData sampleLogisticLabels = 1 / 4 := by
  rw [logisticMoment3_def, Fin.sum_univ_two, sampleLogisticData_zero, sampleLogisticData_one,
    sampleLogisticLabels_zero, sampleLogisticLabels_one]
  simp; norm_num

/-- Exact fourth moment `logisticMoment4 sampleLogisticData sampleLogisticLabels = 1 / 4`. -/
theorem logisticMoment4_sampleLogistic :
    logisticMoment4 sampleLogisticData sampleLogisticLabels = 1 / 4 := by
  rw [logisticMoment4_def, Fin.sum_univ_two, sampleLogisticData_zero, sampleLogisticData_one,
    sampleLogisticLabels_zero, sampleLogisticLabels_one]
  simp; norm_num

/-- Explicit smoothness constant `M_2 = 250 > 0` for `IsLocalHolderSmoothQ sampleLogisticObj 2 250`.
-/
theorem isLocalHolderSmoothQ_two_sampleLogisticObj :
    IsLocalHolderSmoothQ sampleLogisticObj 2 250 := by
  have h2 := isLocalHessianHolder_zero_logisticRegressionObj
    sampleLogisticData sampleLogisticLabels (by norm_num : (0 : ℝ) < 1 / 1000)
  rw [← sampleLogisticObj_def, logisticEigMax_sampleLogistic] at h2
  have hM : ((251 / 1000 : ℝ) - 1 / 1000) / (1 / 1000) = 250 := by norm_num
  rw [hM] at h2
  exact isLocalHolderSmoothQ_iff.mpr
    ⟨2, 0, Or.inl rfl, (isLocalHolderSmooth_two _ 0 250).mpr h2, by norm_num⟩

/-- Positive third-order constant `M_3 = (1 / 4) / (1 / 1000) ^ (3 / 2)` for
`IsLocalHolderSmoothQ sampleLogisticObj 3 M_3`. -/
noncomputable def sampleLogisticM3 : ℝ := (1 / 4 : ℝ) / (1 / 1000 : ℝ) ^ (3 / 2 : ℝ)

lemma sampleLogisticM3_def :
    sampleLogisticM3 = (1 / 4 : ℝ) / (1 / 1000 : ℝ) ^ (3 / 2 : ℝ) := by
  unfold sampleLogisticM3; rfl

/-- Strict positivity `0 < sampleLogisticM3`. -/
theorem sampleLogisticM3_pos : 0 < sampleLogisticM3 := by
  rw [sampleLogisticM3_def]; positivity

/-- Positive third-order smoothness `IsLocalHolderSmoothQ sampleLogisticObj 3 sampleLogisticM3`. -/
theorem isLocalHolderSmoothQ_three_sampleLogisticObj :
    IsLocalHolderSmoothQ sampleLogisticObj 3 sampleLogisticM3 := by
  have h2 := isLocalHessianHolder_one_logisticRegressionObj
    sampleLogisticData sampleLogisticLabels (by norm_num : (0 : ℝ) < 1 / 1000)
  rw [← sampleLogisticObj_def, logisticMoment3_sampleLogistic, ← sampleLogisticM3_def] at h2
  exact isLocalHolderSmoothQ_iff.mpr
    ⟨2, 1, Or.inl rfl, (isLocalHolderSmooth_two _ 1 sampleLogisticM3).mpr h2, by norm_num⟩

/-- Positive fourth-order smoothness `IsLocalHolderSmoothQ sampleLogisticObj 4 250000`. -/
theorem isLocalHolderSmoothQ_four_sampleLogisticObj :
    IsLocalHolderSmoothQ sampleLogisticObj 4 250000 := by
  have h3 := isLocalThirdDerivHolder_one_logisticRegressionObj
    sampleLogisticData sampleLogisticLabels (by norm_num : (0 : ℝ) < 1 / 1000)
  rw [← sampleLogisticObj_def, logisticMoment4_sampleLogistic] at h3
  have hM : (1 / 4 : ℝ) / (1 / 1000 : ℝ) ^ 2 = 250000 := by norm_num
  rw [hM] at h3
  exact isLocalHolderSmoothQ_iff.mpr
    ⟨3, 1, Or.inr rfl, (isLocalHolderSmooth_three _ 1 250000).mpr h3, by norm_num⟩

/-- Explicit piecewise log-convex Hölder smoothness constant `M_q` across `q ∈ [2, 4]` for
`sampleLogisticObj`. -/
noncomputable def sampleLogisticM (q : ℝ) : ℝ :=
  if q ≤ 3 then (250 : ℝ) ^ (1 - (q - 2)) * sampleLogisticM3 ^ (q - 2)
  else (2 * sampleLogisticM3) ^ (1 - (q - 3)) * (250000 : ℝ) ^ (q - 3)

lemma sampleLogisticM_def (q : ℝ) :
    sampleLogisticM q =
      if q ≤ 3 then (250 : ℝ) ^ (1 - (q - 2)) * sampleLogisticM3 ^ (q - 2)
      else (2 * sampleLogisticM3) ^ (1 - (q - 3)) * (250000 : ℝ) ^ (q - 3) := by
  unfold sampleLogisticM; rfl

private lemma one_le_sampleLogisticM3 : (1 : ℝ) ≤ sampleLogisticM3 := by
  have hpow : (1 / 1000 : ℝ) ^ (3 / 2 : ℝ) ≤ (1 / 1000 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  rw [Real.rpow_one] at hpow
  have hden : (0 : ℝ) < (1 / 1000 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  rw [sampleLogisticM3_def, one_le_div hden]
  linarith

private lemma one_le_sampleLogisticM {q : ℝ} (hq : q ∈ Set.Icc (2 : ℝ) 4) :
    (1 : ℝ) ≤ sampleLogisticM q := by
  rw [sampleLogisticM_def]
  have hM3 := one_le_sampleLogisticM3
  by_cases hq3 : q ≤ 3
  · simp only [hq3, ↓reduceIte]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (by linarith))
      (Real.one_le_rpow hM3 (by linarith [hq.1]))
  · simp only [hq3, ↓reduceIte]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by linarith) (by linarith [hq.2]))
      (Real.one_le_rpow (by norm_num) (by linarith))

/-- Strict positivity `0 < sampleLogisticM q` for every `q ∈ [2, 4]`. -/
theorem sampleLogisticM_pos {q : ℝ} (hq : q ∈ Set.Icc (2 : ℝ) 4) :
    0 < sampleLogisticM q :=
  zero_lt_one.trans_le (one_le_sampleLogisticM hq)

/-- Simultaneous local-norm Hölder smoothness `IsLocalHolderSmoothQ sampleLogisticObj q
(sampleLogisticM q)` across all `q ∈ [2, 4]`. -/
theorem isLocalHolderSmoothQ_sampleLogisticObj_Icc {q : ℝ} (hq : q ∈ Set.Icc (2 : ℝ) 4) :
    IsLocalHolderSmoothQ sampleLogisticObj q (sampleLogisticM q) := by
  rw [sampleLogisticM_def]
  by_cases hq3 : q ≤ 3
  · simp only [hq3, ↓reduceIte]
    have hν : q - 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith⟩
    have hH := isLocalHessianHolder_logisticRegressionObj sampleLogisticData sampleLogisticLabels
      (by norm_num : (0 : ℝ) < 1 / 1000) hν
    rw [← sampleLogisticObj_def, logisticEigMax_sampleLogistic, logisticMoment3_sampleLogistic,
      show ((251 / 1000 : ℝ) - 1 / 1000) / (1 / 1000) = 250 by norm_num,
      ← sampleLogisticM3_def] at hH
    simpa [add_sub_cancel] using hH.isLocalHolderSmoothQ
  · simp only [hq3, ↓reduceIte]
    have hν : q - 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hq.2]⟩
    have hT := isLocalThirdDerivHolder_logisticRegressionObj sampleLogisticData sampleLogisticLabels
      (by norm_num : (0 : ℝ) < 1 / 1000) hν
    rw [← sampleLogisticObj_def, logisticMoment3_sampleLogistic, logisticMoment4_sampleLogistic,
      show (1 / 4 : ℝ) / (1 / 1000 : ℝ) ^ 2 = 250000 by norm_num,
      mul_div_assoc, ← sampleLogisticM3_def] at hT
    simpa [add_sub_cancel] using hT.isLocalHolderSmoothQ

/-- Explicit global minimizer existence, strict positivity of initial suboptimality and initial
dual gradient norm at `sampleLogisticInit`, bounded level-set diameter `D > 0`, and bounded
Hessian change `γ = 1 / 251` on `sampleLogisticObj`. -/
theorem sampleLogisticObj_setup (x : ℕ → EuclideanSpace ℝ (Fin 2)) :
    ∃ (x_star : EuclideanSpace ℝ (Fin 2)) (D : ℝ),
      IsMinOn sampleLogisticObj Set.univ x_star ∧
      0 < sampleLogisticObj sampleLogisticInit - sampleLogisticObj x_star ∧
      0 < localDualNorm sampleLogisticObj sampleLogisticInit
        (gradient sampleLogisticObj sampleLogisticInit) ∧
      0 < D ∧
      HasBoundedLevelSet sampleLogisticObj sampleLogisticInit D ∧
      HasBoundedHessianChange sampleLogisticObj x (1 / 251) ∧
      IsUniformlyStarConvex sampleLogisticObj x_star 2 (1 / 251) := by
  obtain ⟨x_star, hmin, -⟩ := exists_isMinOn_logisticRegressionObj
    sampleLogisticData sampleLogisticLabels (by norm_num : (0 : ℝ) < 1 / 1000)
  rw [← sampleLogisticObj_def] at hmin
  have hf := hasPosDefHessian_sampleLogisticObj
  have heig : ∀ z h, (1 / 1000 : ℝ) * ‖h‖ ^ 2 ≤ ⟪gradHessian sampleLogisticObj z h, h⟫_ℝ ∧
      ⟪gradHessian sampleLogisticObj z h, h⟫_ℝ ≤ (251 / 1000 : ℝ) * ‖h‖ ^ 2 := by
    intro z h
    have hb := (eigenvalue_bounds_logisticRegressionObj sampleLogisticData
      sampleLogisticLabels (by norm_num : (0 : ℝ) < 1 / 1000)).2 z h
    rw [← sampleLogisticObj_def, logisticEigMax_sampleLogistic] at hb
    simpa only [one_div] using hb
  have hgrad_init_ne : gradient sampleLogisticObj sampleLogisticInit ≠ 0 := by
    intro hzero
    have hg := gradient_logisticRegressionObj sampleLogisticData sampleLogisticLabels
      (1 / 1000) sampleLogisticInit
    rw [← sampleLogisticObj_def, hzero] at hg
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg.symm
    have hi0 : ⟪sampleLogisticLabels 0 • sampleLogisticData 0, sampleLogisticInit⟫_ℝ = 10 := by
      rw [sampleLogisticLabels_zero, sampleLogisticData_zero, sampleLogisticInit_def, one_smul,
        inner_smul_right, EuclideanSpace.inner_single_left]
      simp
    have hi1 : ⟪sampleLogisticLabels 1 • sampleLogisticData 1, sampleLogisticInit⟫_ℝ = -10 := by
      rw [sampleLogisticLabels_one, sampleLogisticData_one, sampleLogisticInit_def, neg_one_smul,
        inner_neg_left, inner_smul_right, EuclideanSpace.inner_single_left]
      simp
    rw [Fin.sum_univ_two, hi0, hi1, sampleLogisticLabels_zero, sampleLogisticLabels_one,
      sampleLogisticData_zero, sampleLogisticData_one, sampleLogisticInit_def] at hc1
    simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      one_smul, neg_one_smul, Fin.isValue] at hc1
    norm_num at hc1
    have hsig := logisticSigmoid_pos (-10)
    linarith
  have hg_init_pos : 0 < localDualNorm sampleLogisticObj sampleLogisticInit
      (gradient sampleLogisticObj sampleLogisticInit) :=
    (hf.localDualNorm_pos_iff sampleLogisticInit).mpr hgrad_init_ne
  have hsub_pos : 0 < sampleLogisticObj sampleLogisticInit - sampleLogisticObj x_star := by
    by_contra hle
    have heq : sampleLogisticObj sampleLogisticInit = sampleLogisticObj x_star :=
      le_antisymm (by linarith) (hmin (mem_univ sampleLogisticInit))
    have hmin_init : IsMinOn sampleLogisticObj Set.univ sampleLogisticInit := fun z _ ↦
      le_trans (le_of_eq heq) (hmin (mem_univ z))
    have hloc : IsLocalMin sampleLogisticObj sampleLogisticInit :=
      hmin_init.isLocalMin Filter.univ_mem
    have hfd := IsLocalMin.fderiv_eq_zero hloc
    have hg0 : gradient sampleLogisticObj sampleLogisticInit = 0 :=
      (hasGradientAt_iff_hasFDerivAt.mpr (by
        rw [map_zero, ← hfd]
        exact (hf.contDiff.differentiable (by norm_num) sampleLogisticInit).hasFDerivAt)).gradient
    exact hgrad_init_ne hg0
  let D := 2 * Real.sqrt (2 * ((251 / 1000 : ℝ) / (1 / 1000)) *
    (sampleLogisticObj sampleLogisticInit - sampleLogisticObj x_star))
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hD := hf.hasBoundedLevelSet_of_eigenvalue_bounds (μ := 1 / 1000) (L := 251 / 1000)
    (by norm_num) (by norm_num) heig hmin sampleLogisticInit
  have hγ := hf.hasBoundedHessianChange_of_eigenvalue_bounds (μ := 1 / 1000) (L := 251 / 1000)
    (by norm_num) (by norm_num) heig x
  have hμγ : (1 / 1000 : ℝ) / (251 / 1000) = 1 / 251 := by norm_num
  rw [hμγ] at hγ
  have hstar := hf.isUniformlyStarConvex_of_eigenvalue_bounds (μ := 1 / 1000) (L := 251 / 1000)
    (by norm_num) (by norm_num) heig x_star
  rw [hμγ] at hstar
  exact ⟨x_star, D, hmin, hsub_pos, hg_init_pos, hD_pos, hD, hγ, hstar⟩

/-- Joint non-vacuity on non-quadratic `sampleLogisticObj`: Theorems 3 & 4 (`rnSeq`), Theorem 5
(`unSeq` across all `q ∈ [2, 4]`), Corollary 1 (`grlsSeq` across all `q ∈ [2, 4]`), and Corollary 2
(`greedySeq` across all `q ∈ [2, 4]` with explicit `c_bar = 250` via Appendix B). -/
theorem sampleLogisticObj_global_and_superlinear_rates :
    ¬ (∀ x y : EuclideanSpace ℝ (Fin 2),
        gradHessian sampleLogisticObj x = gradHessian sampleLogisticObj y) ∧
    ∃ (x_star : EuclideanSpace ℝ (Fin 2)) (D : ℝ),
      IsMinOn sampleLogisticObj Set.univ x_star ∧
      0 < sampleLogisticObj sampleLogisticInit - sampleLogisticObj x_star ∧ 0 < D ∧
      HasBoundedLevelSet sampleLogisticObj sampleLogisticInit D ∧
      -- Theorem 3 (`q = 3`) & Theorem 4 (`q = 4`) for Root Newton (`rnSeq`):
      (∀ k : ℕ, localDualNorm sampleLogisticObj (rnSeq sampleLogisticObj 3 sampleLogisticM3
          sampleLogisticInit (k + 1))
          (gradient sampleLogisticObj (rnSeq sampleLogisticObj 3 sampleLogisticM3
            sampleLogisticInit (k + 1))) ≤
        (2 / (1 / 251 : ℝ)) * (9 * sampleLogisticM3) ^ (1 / ((3 : ℝ) - 1)) *
          localDualNorm sampleLogisticObj (rnSeq sampleLogisticObj 3 sampleLogisticM3
            sampleLogisticInit k)
            (gradient sampleLogisticObj (rnSeq sampleLogisticObj 3 sampleLogisticM3
              sampleLogisticInit k)) ^ (2 - 1 / ((3 : ℝ) - 1))) ∧
      (∀ k : ℕ, 1 ≤ k → sampleLogisticObj (rnSeq sampleLogisticObj 4 250000
          sampleLogisticInit k) - sampleLogisticObj x_star ≤
        9 * 250000 * D ^ (4 : ℝ) * (4 * (1 / 251 : ℝ)⁻¹ * (4 - 1)) ^ ((4 : ℝ) - 1) /
          (k : ℝ) ^ ((4 : ℝ) - 1) +
        localDualNorm sampleLogisticObj sampleLogisticInit
          (gradient sampleLogisticObj sampleLogisticInit) * D * Real.exp (-(k : ℝ) / 4)) ∧
      -- Theorem 5 (`unSeq` across all `q ∈ [2, 4]`):
      (let qf : Set.Icc (2 : ℝ) 4 → ℝ := fun q ↦ q.1
       let Mf : Set.Icc (2 : ℝ) 4 → ℝ := fun q ↦ sampleLogisticM q.1
       let σ₀ := universalParam sampleLogisticObj qf Mf 1 sampleLogisticInit
       let c := max 2 (2 / Real.sqrt (1 / 251))
       ∀ k : ℕ, 1 ≤ k →
         sampleLogisticObj (unSeq sampleLogisticObj 1 c sampleLogisticInit σ₀ k) -
             sampleLogisticObj x_star ≤
           (⨅ q : Set.Icc (2 : ℝ) 4, 9 * Mf q * D ^ (qf q) *
             (4 * c * (1 / 251 : ℝ)⁻¹ * (qf q - 1)) ^ (qf q - 1) / (k : ℝ) ^ (qf q - 1)) +
           localDualNorm sampleLogisticObj sampleLogisticInit
             (gradient sampleLogisticObj sampleLogisticInit) * D * Real.exp (-(k : ℝ) / 4)) ∧
      -- Corollary 1 (`grlsSeq` across all `q ∈ [2, 4]`):
      (let qf : Set.Icc (2 : ℝ) 4 → ℝ := fun q ↦ q.1
       let Mf : Set.Icc (2 : ℝ) 4 → ℝ := fun q ↦ sampleLogisticM q.1
       ∀ k : ℕ, 1 ≤ k →
         sampleLogisticObj (grlsSeq sampleLogisticObj sampleLogisticInit k) -
             sampleLogisticObj x_star ≤
           (⨅ q : Set.Icc (2 : ℝ) 4, 9 * Mf q * D ^ (qf q) *
             (4 * (1 / 251 : ℝ)⁻¹ * (qf q - 1)) ^ (qf q - 1) / (k : ℝ) ^ (qf q - 1)) +
           localDualNorm sampleLogisticObj sampleLogisticInit
             (gradient sampleLogisticObj sampleLogisticInit) * D * Real.exp (-(k : ℝ) / 4)) ∧
      -- Corollary 2 (`greedySeq` across all `q ∈ [2, 4]` with `c_bar = 250` via Appendix B):
      (let qf : Set.Icc (2 : ℝ) 4 → ℝ := fun q ↦ q.1
       let Mf : Set.Icc (2 : ℝ) 4 → ℝ := fun q ↦ sampleLogisticM q.1
       ∀ k : ℕ, 1 ≤ k →
         sampleLogisticObj (greedySeq sampleLogisticObj sampleLogisticInit k) -
             sampleLogisticObj x_star ≤
           (⨅ q : Set.Icc (2 : ℝ) 4, 9 * Mf q * D ^ (qf q) *
             (4 * (1 / 251 : ℝ)⁻¹ * (250 : ℝ) ^ 2 * (qf q - 1)) ^ (qf q - 1) /
               (k : ℝ) ^ (qf q - 1)) +
           localDualNorm sampleLogisticObj sampleLogisticInit
             (gradient sampleLogisticObj sampleLogisticInit) * D * Real.exp (-(k : ℝ) / 4)) := by
  refine ⟨not_const_gradHessian_sampleLogisticObj, ?_⟩
  obtain ⟨x_star, D, hmin, hsub_pos, hg_init_pos, hD_pos, hD, hγ_rn, -⟩ :=
    sampleLogisticObj_setup (rnSeq sampleLogisticObj 3 sampleLogisticM3 sampleLogisticInit)
  have hf3 := isLocalHolderSmoothQ_three_sampleLogisticObj
  have hf4 := isLocalHolderSmoothQ_four_sampleLogisticObj
  have hM3 := sampleLogisticM3_pos
  have : Nonempty (Set.Icc (2 : ℝ) 4) := ⟨⟨2, by norm_num, by norm_num⟩⟩
  have hfam : ∀ q : Set.Icc (2 : ℝ) 4, IsLocalHolderSmoothQ sampleLogisticObj q.1
      (sampleLogisticM q.1) := fun q ↦ isLocalHolderSmoothQ_sampleLogisticObj_Icc q.2
  have hMf_pos : ∀ q : Set.Icc (2 : ℝ) 4, 0 < sampleLogisticM q.1 :=
    fun q ↦ sampleLogisticM_pos q.2
  refine ⟨x_star, D, hmin, hsub_pos, hD_pos, hD, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k ↦ hf3.localDualNorm_rnSeq_succ_le hM3 sampleLogisticInit hγ_rn k
  · obtain ⟨-, -, -, -, -, -, -, hγ_rn4, -⟩ :=
      sampleLogisticObj_setup (rnSeq sampleLogisticObj 4 250000 sampleLogisticInit)
    exact fun k hk ↦ hf4.suboptimality_rnSeq_le (by norm_num) hmin hD hγ_rn4 hk
  · intro qf Mf σ₀ c k hk
    obtain ⟨-, -, -, -, -, -, -, hγ_un, -⟩ :=
      sampleLogisticObj_setup (unSeq sampleLogisticObj 1 c sampleLogisticInit σ₀)
    have hσ₀_pos : 0 < σ₀ := by
      let g₀ := localDualNorm sampleLogisticObj sampleLogisticInit
        (gradient sampleLogisticObj sampleLogisticInit)
      let m_lo := min (1 : ℝ) g₀⁻¹
      have hm_pos : 0 < m_lo := lt_min one_pos (inv_pos.mpr hg_init_pos)
      have hm_le : m_lo ≤ σ₀ := by
        rw [show σ₀ = universalParam sampleLogisticObj qf Mf 1 sampleLogisticInit from rfl,
          universalParam_def]
        refine le_ciInf fun q ↦ ?_
        rw [universalParamAt_def]
        have h1_le_9M : (1 : ℝ) ≤ 9 * Mf q := by linarith [one_le_sampleLogisticM q.2]
        have hq1_pos : (0 : ℝ) < q.1 - 1 := by linarith [q.2.1]
        have hq1_le : 1 / (q.1 - 1) ≤ 1 := (div_le_one hq1_pos).mpr (by linarith [q.2.1])
        have hpow1 : (1 : ℝ) ≤ (9 * Mf q) ^ (1 / (q.1 - 1)) :=
          Real.one_le_rpow h1_le_9M (by positivity)
        have hexp : (q.1 - 2) / (q.1 - 1) - 1 = -(1 / (q.1 - 1)) := by
          field_simp [hq1_pos.ne']; ring
        have hpow2 : m_lo ≤ g₀ ^ ((q.1 - 2) / (q.1 - 1) - 1) := by
          rw [hexp, Real.rpow_neg hg_init_pos.le, ← Real.inv_rpow hg_init_pos.le]
          by_cases hg1 : (1 : ℝ) ≤ g₀⁻¹
          · exact (min_le_left 1 _).trans (Real.one_le_rpow hg1 (by positivity))
          · push Not at hg1
            have hg_pow : g₀⁻¹ ≤ (g₀⁻¹) ^ (1 / (q.1 - 1)) := by
              simpa [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hg_init_pos) hg1.le hq1_le
            exact (min_le_right 1 _).trans hg_pow
        calc m_lo = 1 * m_lo := (one_mul _).symm
          _ ≤ (9 * Mf q) ^ (1 / (q.1 - 1)) * g₀ ^ ((q.1 - 2) / (q.1 - 1) - 1) :=
              mul_le_mul hpow1 hpow2 hm_pos.le (by positivity)
      exact lt_of_lt_of_le hm_pos hm_le
    have hc_gt : 1 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hc_ge : (max 1 (2 / Real.sqrt (1 / 251))) ^ (1 : ℝ) ≤ c := by
      rw [Real.rpow_one]
      exact max_le (le_trans (by norm_num) (le_max_left _ _)) (le_max_right _ _)
    exact suboptimality_unSeq_le hfam hmin hD hγ_un ⟨by norm_num, le_rfl⟩ hσ₀_pos le_rfl
      hc_gt hc_ge hk
  · intro qf Mf k hk
    obtain ⟨-, -, -, -, -, -, -, hγ_grls, -⟩ :=
      sampleLogisticObj_setup (grlsSeq sampleLogisticObj sampleLogisticInit)
    exact suboptimality_grlsSeq_le_ciInf hfam hMf_pos hmin hD hγ_grls hk
  · intro qf Mf k hk
    obtain ⟨-, -, -, -, -, -, -, hγ_gn, -⟩ :=
      sampleLogisticObj_setup (greedySeq sampleLogisticObj sampleLogisticInit)
    have h2_0 := isLocalHessianHolder_zero_logisticRegressionObj
      sampleLogisticData sampleLogisticLabels (by norm_num : (0 : ℝ) < 1 / 1000)
    rw [← sampleLogisticObj_def, logisticEigMax_sampleLogistic,
      show ((251 / 1000 : ℝ) - 1 / 1000) / (1 / 1000) = 250 by norm_num] at h2_0
    have hgrad_gn : ∀ t : ℕ, localDualNorm sampleLogisticObj
        (greedySeq sampleLogisticObj sampleLogisticInit t)
        (gradient sampleLogisticObj (greedySeq sampleLogisticObj sampleLogisticInit (t + 1))) ≤
        (250 : ℝ) * localDualNorm sampleLogisticObj
          (greedySeq sampleLogisticObj sampleLogisticInit t)
          (gradient sampleLogisticObj (greedySeq sampleLogisticObj sampleLogisticInit t)) := by
      intro t
      have hmem : greedySeq sampleLogisticObj sampleLogisticInit (t + 1) ∈
          newtonSegment sampleLogisticObj (greedySeq sampleLogisticObj sampleLogisticInit t) := by
        have hgseq := hasPosDefHessian_sampleLogisticObj.isGreedyNewtonSeq_greedySeq
          sampleLogisticInit
        exact (isGreedyNewtonStep_iff.mp (isGreedyNewtonSeq_iff.mp hgseq t)).1
      have hseg := h2_0.localDualNorm_newtonSegment_le_max
        (greedySeq sampleLogisticObj sampleLogisticInit t) hmem
      simpa only [Real.rpow_zero, add_zero, div_one, mul_one,
        max_eq_right (by norm_num : (1 : ℝ) ≤ 250)] using hseg
    exact suboptimality_greedySeq_le_ciInf hfam hMf_pos hmin hD hγ_gn (by norm_num) hgrad_gn hk

/-- Joint non-vacuity on `sampleLogisticObj` for Theorem 7 (`\label{th:optami_superlinear}`,
`StarConvexConvergence` at `s = 2` with superlinear convergence `q = 3` for `regTaylorSeq` and
`greedySeq`, and `q = 4` for `IsThirdOrderOptamiSeq`, including existence of a third-order OPTAMI
trajectory starting from `sampleLogisticInit`). -/
theorem sampleLogisticObj_theorem_six :
    ∃ x_star : EuclideanSpace ℝ (Fin 2),
      IsMinOn sampleLogisticObj Set.univ x_star ∧
      0 < sampleLogisticObj sampleLogisticInit - sampleLogisticObj x_star ∧
      IsUniformlyStarConvex sampleLogisticObj x_star 2 (1 / 251) ∧
      StarConvexConvergence sampleLogisticObj
        (regTaylorSeq sampleLogisticObj sampleLogisticM3 1 sampleLogisticInit)
        x_star 3 2 (1 / 251) (sampleLogisticM3 / 6 + sampleLogisticM3 / 3) ∧
      StarConvexConvergence sampleLogisticObj
        (greedySeq sampleLogisticObj sampleLogisticInit)
        x_star 3 2 (1 / 251) (2 * sampleLogisticM3 / 6) ∧
      (∀ x : ℕ → EuclideanSpace ℝ (Fin 2),
        IsThirdOrderOptamiSeq sampleLogisticObj (250000 / 6) 1 x →
        StarConvexConvergence sampleLogisticObj x x_star 4 2 (1 / 251)
          (250000 / 24 + (250000 / 6) / 4)) ∧
      (∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
        x 0 = sampleLogisticInit ∧
        IsThirdOrderOptamiSeq sampleLogisticObj 250000 1 x ∧
        StarConvexConvergence sampleLogisticObj x x_star 4 2 (1 / 251)
          (250000 / 24 + 250000 / 4)) := by
  obtain ⟨x_star, -, hmin, hsub_pos, -, -, -, -, hstar⟩ :=
    sampleLogisticObj_setup (greedySeq sampleLogisticObj sampleLogisticInit)
  have h21 := isLocalHessianHolder_one_logisticRegressionObj
    sampleLogisticData sampleLogisticLabels (by norm_num : (0 : ℝ) < 1 / 1000)
  rw [← sampleLogisticObj_def, logisticMoment3_sampleLogistic, ← sampleLogisticM3_def] at h21
  have h31 := isLocalThirdDerivHolder_one_logisticRegressionObj
    sampleLogisticData sampleLogisticLabels (by norm_num : (0 : ℝ) < 1 / 1000)
  rw [← sampleLogisticObj_def, logisticMoment4_sampleLogistic,
    show (1 / 4 : ℝ) / (1 / 1000 : ℝ) ^ 2 = 250000 by norm_num] at h31
  refine ⟨x_star, hmin, hsub_pos, hstar, ?_, ?_, ?_, ?_⟩
  · have hσ : sampleLogisticM3 / (1 + 1) ≤ sampleLogisticM3 := by
      have hM := sampleLogisticM3_pos; linarith
    have hsc := h21.regTaylorSeq_starConvex_convergence (x₀ := sampleLogisticInit) hσ hstar hmin
      (by norm_num) (by norm_num)
    rw [show (2 + (1 : ℝ)) = 3 by norm_num,
      show ((1 + (1 : ℝ)) * 3) = 6 by norm_num] at hsc
    exact hsc
  · have hgn := (hasPosDefHessian_sampleLogisticObj.isGreedyNewtonSeq_greedySeq
      sampleLogisticInit).starConvex_convergence h21 hstar hmin (by norm_num) (by norm_num)
    rw [show (2 + (1 : ℝ)) = 3 by norm_num,
      show ((1 + (1 : ℝ)) * 3) = 6 by norm_num] at hgn
    exact hgn
  · intro x hseq
    have hσ : (250000 : ℝ) / ((1 + 1) * (2 + 1)) ≤ 250000 / 6 := by norm_num
    have hopt := hseq.starConvex_convergence h31 hσ hstar hmin (by norm_num) (by norm_num)
    rw [show (3 + (1 : ℝ)) = 4 by norm_num,
      show ((1 + (1 : ℝ)) * (2 + 1) * 4) = 24 by norm_num] at hopt
    exact hopt
  · have hstep : ∀ z : EuclideanSpace ℝ (Fin 2),
        ∃ z_next, IsThirdOrderOptamiStep sampleLogisticObj 250000 1 z z_next :=
      fun z ↦ h31.exists_isThirdOrderOptamiStep (by norm_num) hmin z
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec sampleLogisticInit (fun _ cur ↦ (hstep cur).choose)
    have hxseq : IsThirdOrderOptamiSeq sampleLogisticObj 250000 1 x :=
      isThirdOrderOptamiSeq_iff.mpr fun k ↦ (hstep (x k)).choose_spec
    have hopt :=
      hxseq.starConvex_convergence h31 (by norm_num) hstar hmin (by norm_num) (by norm_num)
    rw [show (3 + (1 : ℝ)) = 4 by norm_num,
      show ((1 + (1 : ℝ)) * (2 + 1) * 4) = 24 by norm_num] at hopt
    exact ⟨x, rfl, hxseq, hopt⟩

private theorem sampleLogisticObj_rnSeq3_one_pos :
    let x₁ := rnSeq sampleLogisticObj 3 sampleLogisticM3 sampleLogisticInit 1
    0 < localDualNorm sampleLogisticObj x₁ (gradient sampleLogisticObj x₁) ∧
      ∀ {x_star : EuclideanSpace ℝ (Fin 2)},
        IsMinOn sampleLogisticObj Set.univ x_star →
        0 < sampleLogisticObj x₁ - sampleLogisticObj x_star := by
  intro x₁
  let f := sampleLogisticObj
  let x₀ := sampleLogisticInit
  have hf := hasPosDefHessian_sampleLogisticObj
  have hgrad1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      (gradient f z).ofLp 1 =
        (1 / 2 : ℝ) * logisticSigmoid (-z.ofLp 1) + (1 / 1000 : ℝ) * z.ofLp 1 := by
    intro z
    have hg := gradient_logisticRegressionObj sampleLogisticData sampleLogisticLabels (1 / 1000) z
    rw [← sampleLogisticObj_def] at hg
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg
    have hi0 : ⟪sampleLogisticLabels 0 • sampleLogisticData 0, z⟫_ℝ = z.ofLp 0 := by
      rw [sampleLogisticLabels_zero, sampleLogisticData_zero, one_smul,
        EuclideanSpace.inner_single_left]
      simp
    have hi1 : ⟪sampleLogisticLabels 1 • sampleLogisticData 1, z⟫_ℝ = -z.ofLp 1 := by
      rw [sampleLogisticLabels_one, sampleLogisticData_one, neg_one_smul, inner_neg_left,
        EuclideanSpace.inner_single_left]
      simp
    rw [Fin.sum_univ_two, hi0, hi1, sampleLogisticLabels_zero, sampleLogisticLabels_one,
      sampleLogisticData_zero, sampleLogisticData_one] at hc1
    have hs01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by simp
    have hs11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by simp
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, one_smul, neg_one_smul, Fin.isValue] at hc1
    rw [hs01, hs11] at hc1
    linarith
  let H₀ : ℝ := (1 / 2 : ℝ) * (deriv^[2] logisticLoss1D) (x₀.ofLp 0) + 1 / 1000
  let H₁ : ℝ := (1 / 2 : ℝ) * (deriv^[2] logisticLoss1D) (-x₀.ofLp 1) + 1 / 1000
  have hH_diag : ∀ h : EuclideanSpace ℝ (Fin 2),
      (gradHessian f x₀ h).ofLp 0 = H₀ * h.ofLp 0 ∧
      (gradHessian f x₀ h).ofLp 1 = H₁ * h.ofLp 1 := by
    intro h
    have hA := gradHessian_logisticRegressionObj_apply sampleLogisticData sampleLogisticLabels
      (1 / 1000) x₀ h
    rw [← sampleLogisticObj_def] at hA
    have hi0 : ⟪sampleLogisticLabels 0 • sampleLogisticData 0, x₀⟫_ℝ = x₀.ofLp 0 := by
      rw [sampleLogisticLabels_zero, sampleLogisticData_zero, one_smul,
        EuclideanSpace.inner_single_left]
      simp
    have hi1 : ⟪sampleLogisticLabels 1 • sampleLogisticData 1, x₀⟫_ℝ = -x₀.ofLp 1 := by
      rw [sampleLogisticLabels_one, sampleLogisticData_one, neg_one_smul, inner_neg_left,
        EuclideanSpace.inner_single_left]
      simp
    have hh0 : ⟪sampleLogisticLabels 0 • sampleLogisticData 0, h⟫_ℝ = h.ofLp 0 := by
      rw [sampleLogisticLabels_zero, sampleLogisticData_zero, one_smul,
        EuclideanSpace.inner_single_left]
      simp
    have hh1 : ⟪sampleLogisticLabels 1 • sampleLogisticData 1, h⟫_ℝ = -h.ofLp 1 := by
      rw [sampleLogisticLabels_one, sampleLogisticData_one, neg_one_smul, inner_neg_left,
        EuclideanSpace.inner_single_left]
      simp
    rw [Fin.sum_univ_two, hi0, hi1, hh0, hh1, sampleLogisticLabels_zero,
      sampleLogisticLabels_one, sampleLogisticData_zero, sampleLogisticData_one] at hA
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hA
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hA
    have hs00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by simp
    have hs01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by simp
    have hs10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by simp
    have hs11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by simp
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, one_smul, neg_one_smul, Fin.isValue] at h0 h1
    rw [hs00, hs10] at h0
    rw [hs01, hs11] at h1
    constructor
    · change ((gradHessian sampleLogisticObj x₀) h).ofLp 0 =
        ((1 / 2 : ℝ) * (deriv^[2] logisticLoss1D) (x₀.ofLp 0) + 1 / 1000) * h.ofLp 0
      linarith
    · change ((gradHessian sampleLogisticObj x₀) h).ofLp 1 =
        ((1 / 2 : ℝ) * (deriv^[2] logisticLoss1D) (-x₀.ofLp 1) + 1 / 1000) * h.ofLp 1
      linarith
  have hH₀_pos : 0 < H₀ := by
    change 0 < (1 / 2 : ℝ) * (deriv^[2] logisticLoss1D) (x₀.ofLp 0) + 1 / 1000
    linarith [deriv2_logisticLoss1D_pos (x₀.ofLp 0)]
  have hH₁_ge : (1 / 1000 : ℝ) ≤ H₁ := by
    change (1 / 1000 : ℝ) ≤ (1 / 2 : ℝ) * (deriv^[2] logisticLoss1D) (-x₀.ofLp 1) + 1 / 1000
    linarith [deriv2_logisticLoss1D_pos (-x₀.ofLp 1)]
  have hH₁_pos : 0 < H₁ := lt_of_lt_of_le (by norm_num) hH₁_ge
  let d := newtonDir f x₀
  have hd_eq := hf.gradHessian_newtonDir x₀
  have hHd1 : H₁ * d.ofLp 1 = (gradient f x₀).ofLp 1 := by
    rw [← (hH_diag d).2, hd_eq]
  have hx₀1 : x₀.ofLp 1 = 10 := by
    dsimp [x₀]; rw [sampleLogisticInit_def]; simp
  let g₁ := (gradient f x₀).ofLp 1
  have hg₁_eq : g₁ = (1 / 2 : ℝ) * logisticSigmoid (-10) + 1 / 100 := by
    dsimp [g₁]; rw [hgrad1 x₀, hx₀1]; norm_num
  have hg₁_pos : 0 < g₁ := by
    rw [hg₁_eq]; linarith [logisticSigmoid_pos (-10)]
  have hg₁_lt : g₁ < 1 := by
    rw [hg₁_eq]; linarith [logisticSigmoid_lt_one (-10)]
  have hd1_pos : 0 < d.ofLp 1 := by nlinarith
  have hd1_eq : d.ofLp 1 = g₁ / H₁ := eq_div_of_mul_eq hH₁_pos.ne' (by linarith)
  have hgnorm_sq : localDualNorm f x₀ (gradient f x₀) ^ 2 =
      H₀ * d.ofLp 0 ^ 2 + H₁ * d.ofLp 1 ^ 2 := by
    have hd0 := (hH_diag d).1
    have hd1 := (hH_diag d).2
    dsimp only [f] at hd0 hd1
    rw [← hf.localNorm_newtonDir x₀, hf.localNorm_sq x₀ d]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    rw [hd0, hd1]
    ring
  have hgnorm_ge : Real.sqrt H₁ * d.ofLp 1 ≤ localDualNorm f x₀ (gradient f x₀) := by
    have hsq_le : (Real.sqrt H₁ * d.ofLp 1) ^ 2 ≤ localDualNorm f x₀ (gradient f x₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hH₁_pos.le, hgnorm_sq]
      nlinarith [sq_nonneg (d.ofLp 0), hH₀_pos]
    nlinarith [Real.sqrt_nonneg H₁, localDualNorm_nonneg f x₀ (gradient f x₀)]
  let α := rnStepsize f 3 sampleLogisticM3 x₀
  have hM3 := sampleLogisticM3_pos
  have hg_pos : 0 < localDualNorm f x₀ (gradient f x₀) :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr hH₁_pos) hd1_pos) hgnorm_ge
  have hθ_sq : rnTheta f 3 sampleLogisticM3 x₀ ^ 2 =
      9 * sampleLogisticM3 * localDualNorm f x₀ (gradient f x₀) := by
    rw [rnTheta_def, show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num,
      show ((3 : ℝ) - 2) / (3 - 1) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hg_pos.le]
  have hθ_pos : 0 < rnTheta f 3 sampleLogisticM3 x₀ := by
    rw [rnTheta_def]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hg_pos _)
  have hα_pos : 0 < α := rnStepsize_pos f 3 hM3.le x₀
  have hα_le : α ≤ 1 / rnTheta f 3 sampleLogisticM3 x₀ := by
    dsimp [α]; rw [rnStepsize_def]
    exact one_div_le_one_div_of_le hθ_pos (by linarith)
  let step := α * d.ofLp 1
  have hstep_pos : 0 < step := mul_pos hα_pos hd1_pos
  have hH_three_half : (1 / 1000 : ℝ) ^ (3 / 2 : ℝ) ≤ H₁ * Real.sqrt H₁ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul hH₁_ge (Real.sqrt_le_sqrt hH₁_ge) (Real.sqrt_nonneg _) hH₁_pos.le
  have hden_ge : (9 / 4 : ℝ) ≤ 9 * sampleLogisticM3 * (H₁ * Real.sqrt H₁) := by
    have hcal : 9 * sampleLogisticM3 * (1 / 1000 : ℝ) ^ (3 / 2 : ℝ) = 9 / 4 := by
      rw [sampleLogisticM3_def]
      have hne : (1 / 1000 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [← hcal]
    exact mul_le_mul_of_nonneg_left hH_three_half (by positivity)
  have hstep_sq : step ^ 2 < 4 / 9 := by
    have hs1 : step ≤ d.ofLp 1 / rnTheta f 3 sampleLogisticM3 x₀ := by
      calc step = α * d.ofLp 1 := rfl
        _ ≤ (1 / rnTheta f 3 sampleLogisticM3 x₀) * d.ofLp 1 :=
            mul_le_mul_of_nonneg_right hα_le hd1_pos.le
        _ = d.ofLp 1 / rnTheta f 3 sampleLogisticM3 x₀ := by ring
    have hs2 : step ^ 2 ≤ d.ofLp 1 ^ 2 / (9 * sampleLogisticM3 * (Real.sqrt H₁ * d.ofLp 1)) := by
      calc step ^ 2 ≤ (d.ofLp 1 / rnTheta f 3 sampleLogisticM3 x₀) ^ 2 :=
            pow_le_pow_left₀ hstep_pos.le hs1 2
        _ = d.ofLp 1 ^ 2 / (9 * sampleLogisticM3 * localDualNorm f x₀ (gradient f x₀)) := by
            rw [div_pow, hθ_sq]
        _ ≤ d.ofLp 1 ^ 2 / (9 * sampleLogisticM3 * (Real.sqrt H₁ * d.ofLp 1)) := by
            refine div_le_div_of_nonneg_left (sq_nonneg _)
              (mul_pos (by positivity) (mul_pos (Real.sqrt_pos.mpr hH₁_pos) hd1_pos))
              (mul_le_mul_of_nonneg_left hgnorm_ge (by positivity))
    have hs3 : d.ofLp 1 ^ 2 / (9 * sampleLogisticM3 * (Real.sqrt H₁ * d.ofLp 1)) =
        g₁ / (9 * sampleLogisticM3 * (H₁ * Real.sqrt H₁)) := by
      rw [hd1_eq]
      have hsq_pos : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁_pos
      field_simp [hH₁_pos.ne', hM3.ne', hg₁_pos.ne', hsq_pos.ne']
    have hs4 : g₁ / (9 * sampleLogisticM3 * (H₁ * Real.sqrt H₁)) ≤ (4 / 9 : ℝ) * g₁ := by
      calc g₁ / (9 * sampleLogisticM3 * (H₁ * Real.sqrt H₁))
          ≤ g₁ / (9 / 4 : ℝ) := div_le_div_of_nonneg_left hg₁_pos.le (by norm_num) hden_ge
        _ = (4 / 9 : ℝ) * g₁ := by ring
    linarith
  have hstep_lt : step < 2 / 3 := by nlinarith
  have hx₁_eq : x₁ = x₀ - α • d := by
    dsimp [x₁, f, x₀, α, d]
    rw [rnSeq_succ, rnSeq_zero, rnStep_def]
  have hx₁_1 : 9 < x₁.ofLp 1 := by
    have hcoord : x₁.ofLp 1 = x₀.ofLp 1 - step := by
      rw [hx₁_eq]; simp [step]
    linarith
  have hgrad_x₁_pos : 0 < (gradient f x₁).ofLp 1 := by
    rw [hgrad1 x₁]
    linarith [logisticSigmoid_pos (-x₁.ofLp 1)]
  have hgrad_x₁_ne : gradient f x₁ ≠ 0 := by
    intro h0
    rw [h0, WithLp.ofLp_zero, Pi.zero_apply] at hgrad_x₁_pos
    exact lt_irrefl _ hgrad_x₁_pos
  refine ⟨(hf.localDualNorm_pos_iff x₁).mpr hgrad_x₁_ne, fun hmin ↦ ?_⟩
  by_contra hle
  have heq : f x₁ = f _ := le_antisymm (by linarith) (hmin (mem_univ x₁))
  have hmin_x₁ : IsMinOn f Set.univ x₁ := fun z _ ↦ le_trans (le_of_eq heq) (hmin (mem_univ z))
  have hloc : IsLocalMin f x₁ := hmin_x₁.isLocalMin Filter.univ_mem
  have hfd := IsLocalMin.fderiv_eq_zero hloc
  have hg0 : gradient f x₁ = 0 :=
    (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_zero, ← hfd]
      exact (hf.contDiff.differentiable (by norm_num) x₁).hasFDerivAt)).gradient
  exact hgrad_x₁_ne hg0

/-- Joint non-vacuity on `sampleLogisticObj` for Section 6 (`HasBoundedBregman`,
`HasBoundedRelativeSize` at `s = 2`, Theorem 6/8 `\label{th:doikov_linear_from_main}` at
`s = q = 2`, and Theorem 10 `\label{th:linrate2}` at `s = 2 < q = 3` — with an explicit `k = 1`
non-vacuous witness for `rnSeq` plus all four universal `rnSeq`, `unSeq`, `grlsSeq`, `greedySeq`
bounds). -/
theorem sampleLogisticObj_relative_size_and_linear_rates :
    ∃ (x_star : EuclideanSpace ℝ (Fin 2)) (D V D₂ : ℝ),
      IsMinOn sampleLogisticObj Set.univ x_star ∧
      0 < D ∧ 0 < V ∧ 0 < D₂ ∧
      HasBoundedLevelSet sampleLogisticObj sampleLogisticInit D ∧
      HasBoundedBregman sampleLogisticObj sampleLogisticInit V ∧
      HasBoundedRelativeSize sampleLogisticObj sampleLogisticInit 2 V D₂ ∧
      -- Theorem 10 (`\label{th:linrate2}`, `s = 2 < q = 3`) explicit `k = 1` non-vacuous witness:
      (∃ ε δ : ℝ, 0 < ε ∧ ε ≤ linrateThreshold 2 V D D₂ ∧
        (∀ t ≤ (1 : ℕ), ε ≤ sampleLogisticObj (rnSeq sampleLogisticObj 3 sampleLogisticM3
          sampleLogisticInit t) - sampleLogisticObj x_star) ∧
        0 < δ ∧
        (∀ t ≤ (1 : ℕ), δ ≤ localDualNorm sampleLogisticObj (rnSeq sampleLogisticObj 3
          sampleLogisticM3 sampleLogisticInit t)
          (gradient sampleLogisticObj (rnSeq sampleLogisticObj 3 sampleLogisticM3
            sampleLogisticInit t))) ∧
        ((1 : ℕ) : ℝ) ≤
          2 * (1 / 251 : ℝ)⁻¹ * (3 / 2) * ((2 - 1) / 2) ^ ((2 - 1) / ((3 : ℝ) - 1)) *
              (9 * sampleLogisticM3 * D₂ ^ (2 : ℝ) * D ^ ((3 : ℝ) - 2) / V) ^
                (1 / ((3 : ℝ) - 1)) *
              (2 * (3 - 1) / (3 - 2)) *
              (1 - (2 / 3) * (((2 - 1) / 2) ^ ((2 : ℝ) - 1) * D₂ ^ (2 : ℝ) * ε /
                (V * D ^ (2 : ℝ))) ^ (((3 : ℝ) - 2) / (2 * ((3 : ℝ) - 1)))) +
            2 * Real.log (localDualNorm sampleLogisticObj sampleLogisticInit
              (gradient sampleLogisticObj sampleLogisticInit) / δ)) ∧
      -- Theorem 10 (`\label{th:linrate2}`, `s = 2 < q = 3`) for `RN`, `UN`, `GRLS`, `GN`:
      (∀ (k : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ linrateThreshold 2 V D D₂ →
        (∀ t ≤ k, ε ≤ sampleLogisticObj (rnSeq sampleLogisticObj 3 sampleLogisticM3
          sampleLogisticInit t) - sampleLogisticObj x_star) →
        0 < δ →
        (∀ t ≤ k, δ ≤ localDualNorm sampleLogisticObj (rnSeq sampleLogisticObj 3
          sampleLogisticM3 sampleLogisticInit t)
          (gradient sampleLogisticObj (rnSeq sampleLogisticObj 3 sampleLogisticM3
            sampleLogisticInit t))) →
        (k : ℝ) ≤
          2 * (1 / 251 : ℝ)⁻¹ * (3 / 2) * ((2 - 1) / 2) ^ ((2 - 1) / ((3 : ℝ) - 1)) *
              (9 * sampleLogisticM3 * D₂ ^ (2 : ℝ) * D ^ ((3 : ℝ) - 2) / V) ^
                (1 / ((3 : ℝ) - 1)) *
              (2 * (3 - 1) / (3 - 2)) *
              (1 - (2 / 3) * (((2 - 1) / 2) ^ ((2 : ℝ) - 1) * D₂ ^ (2 : ℝ) * ε /
                (V * D ^ (2 : ℝ))) ^ (((3 : ℝ) - 2) / (2 * ((3 : ℝ) - 1)))) +
            2 * Real.log (localDualNorm sampleLogisticObj sampleLogisticInit
              (gradient sampleLogisticObj sampleLogisticInit) / δ)) ∧
      (let c := max 2 (2 / Real.sqrt (1 / 251))
       let σ₀ := universalParamAt sampleLogisticObj 3 sampleLogisticM3 1 sampleLogisticInit
       ∀ (k : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ linrateThreshold 2 V D D₂ →
         (∀ t ≤ k, ε ≤ sampleLogisticObj (unSeq sampleLogisticObj 1 c sampleLogisticInit σ₀ t) -
           sampleLogisticObj x_star) →
         0 < δ →
         (∀ t ≤ k, δ ≤ localDualNorm sampleLogisticObj
           (unSeq sampleLogisticObj 1 c sampleLogisticInit σ₀ t)
           (gradient sampleLogisticObj (unSeq sampleLogisticObj 1 c sampleLogisticInit σ₀ t))) →
         (k : ℝ) ≤
           2 * (1 / 251 : ℝ)⁻¹ * c * (3 / 2) * ((2 - 1) / 2) ^ ((2 - 1) / ((3 : ℝ) - 1)) *
               (9 * sampleLogisticM3 * D₂ ^ (2 : ℝ) * D ^ ((3 : ℝ) - 2) / V) ^
                 (1 / ((3 : ℝ) - 1)) *
               (2 * (3 - 1) / (3 - 2)) *
               (1 - (2 / 3) * (((2 - 1) / 2) ^ ((2 : ℝ) - 1) * D₂ ^ (2 : ℝ) * ε /
                 (V * D ^ (2 : ℝ))) ^ (((3 : ℝ) - 2) / (2 * ((3 : ℝ) - 1)))) +
             2 * Real.log (localDualNorm sampleLogisticObj sampleLogisticInit
               (gradient sampleLogisticObj sampleLogisticInit) / δ)) ∧
      (∀ (k : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ linrateThreshold 2 V D D₂ →
        (∀ t ≤ k, ε ≤ sampleLogisticObj (grlsSeq sampleLogisticObj sampleLogisticInit t) -
          sampleLogisticObj x_star) →
        0 < δ →
        (∀ t ≤ k, δ ≤ localDualNorm sampleLogisticObj
          (grlsSeq sampleLogisticObj sampleLogisticInit t)
          (gradient sampleLogisticObj (grlsSeq sampleLogisticObj sampleLogisticInit t))) →
        (k : ℝ) ≤
          2 * (1 / 251 : ℝ)⁻¹ * (3 / 2) * ((2 - 1) / 2) ^ ((2 - 1) / ((3 : ℝ) - 1)) *
              (9 * sampleLogisticM3 * D₂ ^ (2 : ℝ) * D ^ ((3 : ℝ) - 2) / V) ^
                (1 / ((3 : ℝ) - 1)) *
              (2 * (3 - 1) / (3 - 2)) *
              (1 - (2 / 3) * (((2 - 1) / 2) ^ ((2 : ℝ) - 1) * D₂ ^ (2 : ℝ) * ε /
                (V * D ^ (2 : ℝ))) ^ (((3 : ℝ) - 2) / (2 * ((3 : ℝ) - 1)))) +
            2 * Real.log (localDualNorm sampleLogisticObj sampleLogisticInit
              (gradient sampleLogisticObj sampleLogisticInit) / δ)) ∧
      (∀ (k : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ linrateThreshold 2 V D D₂ →
        (∀ t ≤ k, ε ≤ sampleLogisticObj (greedySeq sampleLogisticObj sampleLogisticInit t) -
          sampleLogisticObj x_star) →
        0 < δ →
        (∀ t ≤ k, δ ≤ localDualNorm sampleLogisticObj
          (greedySeq sampleLogisticObj sampleLogisticInit t)
          (gradient sampleLogisticObj (greedySeq sampleLogisticObj sampleLogisticInit t))) →
        (k : ℝ) ≤
          2 * (1 / 251 : ℝ)⁻¹ * (250 : ℝ) ^ 2 * (3 / 2) *
              ((2 - 1) / 2) ^ ((2 - 1) / ((3 : ℝ) - 1)) *
              (9 * sampleLogisticM3 * D₂ ^ (2 : ℝ) * D ^ ((3 : ℝ) - 2) / V) ^
                (1 / ((3 : ℝ) - 1)) *
              (2 * (3 - 1) / (3 - 2)) *
              (1 - (2 / 3) * (((2 - 1) / 2) ^ ((2 : ℝ) - 1) * D₂ ^ (2 : ℝ) * ε /
                (V * D ^ (2 : ℝ))) ^ (((3 : ℝ) - 2) / (2 * ((3 : ℝ) - 1)))) +
            2 * Real.log (localDualNorm sampleLogisticObj sampleLogisticInit
              (gradient sampleLogisticObj sampleLogisticInit) / δ)) ∧
      -- Theorem 6/8 (`\label{th:doikov_linear_from_main}`, `s = q = 2`)
      -- for `RN`, `UN`, `GRLS`, `GN`:
      (∀ (ε : ℝ) (k : ℕ), 0 < ε →
        2 * (1 / 251 : ℝ)⁻¹ * ((2 - 1) / 2) *
            (9 * 250 * D₂ ^ (2 : ℝ) / V) ^ (1 / ((2 : ℝ) - 1)) *
            Real.log ((sampleLogisticObj sampleLogisticInit - sampleLogisticObj x_star) / ε) +
          2 * Real.log (localDualNorm sampleLogisticObj sampleLogisticInit
            (gradient sampleLogisticObj sampleLogisticInit) * D / ε) < (k : ℝ) →
        sampleLogisticObj (rnSeq sampleLogisticObj 2 250 sampleLogisticInit k) -
          sampleLogisticObj x_star ≤ ε) ∧
      (let c := max 2 (2 / Real.sqrt (1 / 251))
       let σ₀ := universalParamAt sampleLogisticObj 2 250 1 sampleLogisticInit
       ∀ (ε : ℝ) (k : ℕ), 0 < ε →
         2 * (1 / 251 : ℝ)⁻¹ * c * ((2 - 1) / 2) * (9 * 250 * D₂ ^ (2 : ℝ) / V) ^
             (1 / ((2 : ℝ) - 1)) *
             Real.log ((sampleLogisticObj sampleLogisticInit - sampleLogisticObj x_star) / ε) +
           2 * Real.log (localDualNorm sampleLogisticObj sampleLogisticInit
             (gradient sampleLogisticObj sampleLogisticInit) * D / ε) < (k : ℝ) →
         sampleLogisticObj (unSeq sampleLogisticObj 1 c sampleLogisticInit σ₀ k) -
           sampleLogisticObj x_star ≤ ε) ∧
      (∀ (ε : ℝ) (k : ℕ), 0 < ε →
        2 * (1 / 251 : ℝ)⁻¹ * ((2 - 1) / 2) *
            (9 * 250 * D₂ ^ (2 : ℝ) / V) ^ (1 / ((2 : ℝ) - 1)) *
            Real.log ((sampleLogisticObj sampleLogisticInit - sampleLogisticObj x_star) / ε) +
          2 * Real.log (localDualNorm sampleLogisticObj sampleLogisticInit
            (gradient sampleLogisticObj sampleLogisticInit) * D / ε) < (k : ℝ) →
        sampleLogisticObj (grlsSeq sampleLogisticObj sampleLogisticInit k) -
          sampleLogisticObj x_star ≤ ε) ∧
      (∀ (ε : ℝ) (k : ℕ), 0 < ε →
        2 * (1 / 251 : ℝ)⁻¹ * (250 : ℝ) ^ 2 * ((2 - 1) / 2) *
            (9 * 250 * D₂ ^ (2 : ℝ) / V) ^ (1 / ((2 : ℝ) - 1)) *
            Real.log ((sampleLogisticObj sampleLogisticInit - sampleLogisticObj x_star) / ε) +
          2 * Real.log (localDualNorm sampleLogisticObj sampleLogisticInit
            (gradient sampleLogisticObj sampleLogisticInit) * D / ε) < (k : ℝ) →
        sampleLogisticObj (greedySeq sampleLogisticObj sampleLogisticInit k) -
          sampleLogisticObj x_star ≤ ε) := by
  obtain ⟨x_star, D, hmin, hsub_pos, hg_init_pos, hD_pos, hD, hγ_rn, -⟩ :=
    sampleLogisticObj_setup (rnSeq sampleLogisticObj 2 250 sampleLogisticInit)
  have hrel_pair := hasBoundedRelativeSize_two_logisticRegressionObj
    sampleLogisticData sampleLogisticLabels (by norm_num : (0 : ℝ) < 1 / 1000)
    (by rwa [← sampleLogisticObj_def])
  rw [← sampleLogisticObj_def, logisticEigMax_sampleLogistic] at hrel_pair
  dsimp only at hrel_pair
  rw [show (251 / 1000 : ℝ) / (1 / 1000) = 251 by norm_num] at hrel_pair
  let V := (251 : ℝ) * D ^ 2
  let D₂ := (251 : ℝ) * D
  have hV_pos : 0 < V := by dsimp [V]; positivity
  have hD₂_pos : 0 < D₂ := by dsimp [D₂]; positivity
  have hf2 := isLocalHolderSmoothQ_two_sampleLogisticObj
  have hf3 := isLocalHolderSmoothQ_three_sampleLogisticObj
  have hM3 := sampleLogisticM3_pos
  obtain ⟨-, -, -, -, -, -, -, hγ_rn3, -⟩ :=
    sampleLogisticObj_setup (rnSeq sampleLogisticObj 3 sampleLogisticM3 sampleLogisticInit)
  have hrn3_one := sampleLogisticObj_rnSeq3_one_pos
  have hgn_grad : ∀ t : ℕ, localDualNorm sampleLogisticObj
      (greedySeq sampleLogisticObj sampleLogisticInit t)
      (gradient sampleLogisticObj (greedySeq sampleLogisticObj sampleLogisticInit (t + 1))) ≤
      (250 : ℝ) * localDualNorm sampleLogisticObj
        (greedySeq sampleLogisticObj sampleLogisticInit t)
        (gradient sampleLogisticObj (greedySeq sampleLogisticObj sampleLogisticInit t)) := by
    have h2_0 := isLocalHessianHolder_zero_logisticRegressionObj
      sampleLogisticData sampleLogisticLabels (by norm_num : (0 : ℝ) < 1 / 1000)
    rw [← sampleLogisticObj_def, logisticEigMax_sampleLogistic,
      show ((251 / 1000 : ℝ) - 1 / 1000) / (1 / 1000) = 250 by norm_num] at h2_0
    intro t
    have hmem : greedySeq sampleLogisticObj sampleLogisticInit (t + 1) ∈
        newtonSegment sampleLogisticObj (greedySeq sampleLogisticObj sampleLogisticInit t) := by
      have hgseq := hasPosDefHessian_sampleLogisticObj.isGreedyNewtonSeq_greedySeq
        sampleLogisticInit
      exact (isGreedyNewtonStep_iff.mp (isGreedyNewtonSeq_iff.mp hgseq t)).1
    have hseg := h2_0.localDualNorm_newtonSegment_le_max
      (greedySeq sampleLogisticObj sampleLogisticInit t) hmem
    simpa only [Real.rpow_zero, add_zero, div_one, mul_one,
      max_eq_right (by norm_num : (1 : ℝ) ≤ 250)] using hseg
  refine ⟨x_star, D, V, D₂, hmin, hD_pos, hV_pos, hD₂_pos, hD, hrel_pair.1, hrel_pair.2, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let x₁ := rnSeq sampleLogisticObj 3 sampleLogisticM3 sampleLogisticInit 1
    let g1 := localDualNorm sampleLogisticObj x₁ (gradient sampleLogisticObj x₁)
    let ε := min (linrateThreshold 2 V D D₂)
      (min (sampleLogisticObj sampleLogisticInit - sampleLogisticObj x_star)
        (sampleLogisticObj x₁ - sampleLogisticObj x_star))
    let δ := min (localDualNorm sampleLogisticObj sampleLogisticInit
      (gradient sampleLogisticObj sampleLogisticInit)) g1
    have hthr : 0 < linrateThreshold 2 V D D₂ :=
      linrateThreshold_pos (by norm_num) hV_pos hD_pos hD₂_pos
    have hsub1 : 0 < sampleLogisticObj x₁ - sampleLogisticObj x_star := hrn3_one.2 hmin
    have hε : 0 < ε := lt_min hthr (lt_min hsub_pos hsub1)
    have hε_le : ε ≤ linrateThreshold 2 V D D₂ := min_le_left _ _
    have hε_t : ∀ t ≤ (1 : ℕ), ε ≤ sampleLogisticObj
        (rnSeq sampleLogisticObj 3 sampleLogisticM3 sampleLogisticInit t) -
        sampleLogisticObj x_star := fun t ht ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · rw [rnSeq_zero]; exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hδ : 0 < δ := lt_min hg_init_pos hrn3_one.1
    have hδ_t : ∀ t ≤ (1 : ℕ), δ ≤ localDualNorm sampleLogisticObj
        (rnSeq sampleLogisticObj 3 sampleLogisticM3 sampleLogisticInit t)
        (gradient sampleLogisticObj (rnSeq sampleLogisticObj 3 sampleLogisticM3
          sampleLogisticInit t)) := fun t ht ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · rw [rnSeq_zero]; exact min_le_left _ _
      · exact min_le_right _ _
    have hlin := hf3.linrate_two_lt_rnSeq hM3 hmin hD hrel_pair.2 hγ_rn3 (k := 1) (by norm_num)
      hε hε_le hε_t hδ hδ_t
    exact ⟨ε, δ, hε, hε_le, hε_t, hδ, hδ_t, hlin⟩
  · exact fun k ε δ hε hε_le hft hδ hg_ge ↦
      hf3.linrate_two_lt_rnSeq hM3 hmin hD hrel_pair.2 hγ_rn3 (by norm_num) hε hε_le hft hδ hg_ge
  · intro c σ₀ k ε δ hε hε_le hft hδ hg_ge
    obtain ⟨-, -, -, -, -, -, -, hγ_un3, -⟩ :=
      sampleLogisticObj_setup (unSeq sampleLogisticObj 1 c sampleLogisticInit σ₀)
    have hσ₀_pos : 0 < σ₀ := universalParamAt_pos 3 hM3 1 hg_init_pos
    have hc_gt : 1 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hc_ge : (max 1 (2 / Real.sqrt (1 / 251))) ^ (1 : ℝ) ≤ c := by
      rw [Real.rpow_one]
      exact max_le (le_trans (by norm_num) (le_max_left _ _)) (le_max_right _ _)
    exact hf3.linrate_two_lt_unSeq hM3 hmin hD hrel_pair.2 hγ_un3 ⟨by norm_num, le_rfl⟩ hσ₀_pos
      le_rfl hc_gt hc_ge (by norm_num) hε hε_le hft hδ hg_ge
  · intro k ε δ hε hε_le hft hδ hg_ge
    obtain ⟨-, -, -, -, -, -, -, hγ_grls, -⟩ :=
      sampleLogisticObj_setup (grlsSeq sampleLogisticObj sampleLogisticInit)
    simpa only [grlsSeq_zero] using
      ((hasPosDefHessian_sampleLogisticObj.isGRLSSeq_grlsSeq
        sampleLogisticInit).linrate_two_lt hf3 hM3 hmin
        (by simpa only [grlsSeq_zero] using hD)
        (by simpa only [grlsSeq_zero] using hrel_pair.2) hγ_grls (by norm_num) hε hε_le hft hδ
        (by simpa only [grlsSeq_zero] using hg_ge))
  · intro k ε δ hε hε_le hft hδ hg_ge
    obtain ⟨-, -, -, -, -, -, -, hγ_gn, -⟩ :=
      sampleLogisticObj_setup (greedySeq sampleLogisticObj sampleLogisticInit)
    simpa only [greedySeq_zero] using
      ((hasPosDefHessian_sampleLogisticObj.isGreedyNewtonSeq_greedySeq
        sampleLogisticInit).linrate_two_lt hf3 hM3 (by norm_num) hgn_grad hmin
        (by simpa only [greedySeq_zero] using hD)
        (by simpa only [greedySeq_zero] using hrel_pair.2) hγ_gn (by norm_num) hε hε_le hft hδ
        (by simpa only [greedySeq_zero] using hg_ge))
  · exact fun ε k hε hk ↦ hf2.sub_min_rnSeq_le_of_linrate_lt (by norm_num) hmin hD hrel_pair.2
      hγ_rn hε hk
  · intro c σ₀ ε k hε hk
    obtain ⟨-, -, -, -, -, -, -, hγ_un, -⟩ :=
      sampleLogisticObj_setup (unSeq sampleLogisticObj 1 c sampleLogisticInit σ₀)
    have hσ₀_pos : 0 < σ₀ := universalParamAt_pos 2 (by norm_num) 1 hg_init_pos
    have hc_gt : 1 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hc_ge : (max 1 (2 / Real.sqrt (1 / 251))) ^ (1 : ℝ) ≤ c := by
      rw [Real.rpow_one]
      exact max_le (le_trans (by norm_num) (le_max_left _ _)) (le_max_right _ _)
    exact hf2.sub_min_unSeq_le_of_linrate_lt (by norm_num) hmin hD hrel_pair.2 hγ_un
      ⟨by norm_num, le_rfl⟩ hσ₀_pos le_rfl hc_gt hc_ge hε hk
  · intro ε k hε hk
    obtain ⟨-, -, -, -, -, -, -, hγ_grls, -⟩ :=
      sampleLogisticObj_setup (grlsSeq sampleLogisticObj sampleLogisticInit)
    exact ((hasPosDefHessian_sampleLogisticObj.isGRLSSeq_grlsSeq
      sampleLogisticInit).sub_min_le_of_linrate_lt hf2 (by norm_num) hmin
      (by simpa only [grlsSeq_zero] using hD)
      (by simpa only [grlsSeq_zero] using hrel_pair.2) hγ_grls hε
      (by simpa only [grlsSeq_zero] using hk))
  · intro ε k hε hk
    obtain ⟨-, -, -, -, -, -, -, hγ_gn, -⟩ :=
      sampleLogisticObj_setup (greedySeq sampleLogisticObj sampleLogisticInit)
    exact ((hasPosDefHessian_sampleLogisticObj.isGreedyNewtonSeq_greedySeq
      sampleLogisticInit).sub_min_le_of_linrate_lt hf2 (by norm_num) (by norm_num) hgn_grad hmin
      (by simpa only [greedySeq_zero] using hD)
      (by simpa only [greedySeq_zero] using hrel_pair.2) hγ_gn hε
      (by simpa only [greedySeq_zero] using hk))

end SampleLogisticWitness

end Papers.arxiv_2405_18926
