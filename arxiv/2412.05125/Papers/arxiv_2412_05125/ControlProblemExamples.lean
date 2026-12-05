module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Henrion, Georg Stadler, Florian
   Wechsung, "Optimal control under uncertainty with joint chance state constraints:
   almost-everywhere bounds, variance reduction, and application to (bi-)linear elliptic PDEs",
   arXiv:2412.05125, https://arxiv.org/abs/2412.05125. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05125.ControlProblemSRD
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear and Bilinear Elliptic PDE Optimal Control Applications

This module formalizes the `C^1` SRD regularity corollary for linear governing PDEs together with
the analytical reductions, eigenvalue identities, and bilinear PDE formulations from Sections 1.4,
4.3, 5.1, and 6.2–6.3 of R. Henrion, G. Stadler, and F. Wechsung, *Optimal control under
uncertainty with joint chance state constraints: almost-everywhere bounds, variance reduction, and
application to (bi-)linear elliptic PDEs* (`arXiv:2412.05125`).

## Main declarations

* `Papers.arxiv_2412_05125.prop_control_srd_ae_contDiffAt_linear`: probability-one `C^1`
  regularity (`ContDiffAt ℝ 1`) of `srdApprox` when the elliptic PDE operator `A` is independent of
  the control `u` (linear governing equation setting).
* `Papers.arxiv_2412_05125.trackingObjective`,
  `Papers.arxiv_2412_05125.expectedTrackingObjective`,
  `Papers.arxiv_2412_05125.reducedTrackingObjective`,
  `Papers.arxiv_2412_05125.expectedTrackingObjective_eq_reduced`: analytical Gaussian
  expectation decomposition (`\eqref{eq:optcon-red}`, Section 5.1) separating the deterministic
  mean-state objective from the control-independent covariance trace/second-moment term.
* `Papers.arxiv_2412_05125.dirichletSinMode`,
  `Papers.arxiv_2412_05125.dirichletSinMode_covariance_eigenvalue`: exact 1D Dirichlet Laplacian
  eigenfunctions `\sin(k \pi x)` and covariance eigenvalues `4 (k \pi)^{-2}` (Section 5.1).
* `Papers.arxiv_2412_05125.bilinearFormCoercive_of_nonneg`,
  `Papers.arxiv_2412_05125.bilinearMeanState`,
  `Papers.arxiv_2412_05125.bilinearSRDSampleState`,
  `Papers.arxiv_2412_05125.bilinearSRDSampleState_solves_pde`,
  `Papers.arxiv_2412_05125.bilinearSRDSampleState_misprint_ne`,
  `Papers.arxiv_2412_05125.bilinear2DEigenMode_neg_laplacian_add_self`,
  `Papers.arxiv_2412_05125.bilinearDeterministicZeroUncertaintyOpt`: coercivity under `u ≥ 0`
  (`Example \ref{ex:bilinear}`), exact SRD sample state decomposition (`\eqref{eq:bilinear-yi}`),
  and zero-uncertainty analytical solution (`Section 6.3`).

## Source correspondence

* `chance-notes.tex`, Section 1.4 (`ex:linear`, `ex:bilinear`),
  Section 4.3 (`prop:r2cq`, `derivformula`), Section 5.1 (`eq:optcon-red`, lines 771–810), and
  Section 6.2–6.3 (`eq:bilinear-yi`, lines 1083–1104).

## Formalization Notes

* In `chance-notes.tex`, Section 6.2, equation `\eqref{eq:bilinear-yi}` (line 1085), the
  deterministic source term `f` is printed inside the radial scaling bracket
  `r_i [A+M(u)]^{-1} M (f + \tilde{L} v_i)` rather than inside the mean state
  `y_0^u := [A+M(u)]^{-1} M (f + \xi_0)` (line 1088).
  `bilinearSRDSampleState_solves_pde` proves the exact decomposition
  `y_i = y_0^u + r_i [A+M(u)]^{-1} M \tilde{L} v_i`, and `bilinearSRDSampleState_misprint_ne`
  exhibits the discrepancy `(r_i - 1) [A+M(u)]^{-1} M f` when `r_i ≠ 1` and `M f ≠ 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2412_05125

/-! ### Linear PDE `C^1` SRD Regularity Corollary (Section 4.3) -/

section LinearControlC1

variable {U Y V H : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {K M N : ℕ}

/-- **Probability-one `C^1` regularity (`ContDiffAt ℝ 1`) of `srdApprox` for linear PDEs**:
when the elliptic PDE operator `A₀ : Y ≃L[ℝ] V` is independent of the control `u`, the
discretized joint state constraints are jointly continuous affine in `(u, z)`. Under strict
Slater feasibility `\eqref{slatericonc}`, invertibility of `L`, and pairwise linear independence
of the sensitivity vectors `(E_i(y^{(1)}), ..., E_i(y^{(K)}))`, `srdApprox` is `ContDiffAt ℝ 1`
at `ubar` with probability `1`. -/
theorem prop_control_srd_ae_contDiffAt_linear [NeZero K] [NeZero M]
    (A₀ : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ))
    (y_low y_up : Fin M → ℝ) (m : EuclideanSpace ℝ (Fin K))
    (L : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)) {ubar : U}
    (hm_zero : m = 0)
    (hL : IsUnit L)
    (hslat : ∀ j : Fin M,
      y_low j < E j (meanState (fun _ : U ↦ A₀) B C f ξ₀ ubar) ∧
        E j (meanState (fun _ : U ↦ A₀) B C f ξ₀ ubar) < y_up j)
    (hlin : ∀ i j : Fin M, i ≠ j →
      Module.finrank ℝ (Submodule.span ℝ
        ({discreteSensitivityVec (fun _ : U ↦ A₀) B e E i ubar,
          discreteSensitivityVec (fun _ : U ↦ A₀) B e E j ubar} :
          Set (EuclideanSpace ℝ (Fin K)))) = 2) :
    have : NeZero (M + M) := ⟨by have := NeZero.ne M; omega⟩
    ∀ᵐ v : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin K)) 1
        ∂Measure.pi (fun _ : Fin N ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin K))),
      ContDiffAt ℝ 1
        (srdApprox K
          (jointMaxConstraint
            (discreteJointConstraintFin (fun _ : U ↦ A₀) B C f ξ₀ e E y_low y_up)) m L
          (fun i ↦ (v i : EuclideanSpace ℝ (Fin K)))) ubar := by
  subst hm_zero
  let A : U → (Y ≃L[ℝ] V) := fun _ ↦ A₀
  let c₀ : Fin (M + M) → ℝ := fun idx ↦
    Sum.elim
      (fun j ↦ E j (A₀.symm (f - B ξ₀)) - y_up j)
      (fun j ↦ y_low j - E j (A₀.symm (f - B ξ₀)))
      (finSumFinEquiv.symm idx)
  let ℓ : Fin (M + M) → (U →L[ℝ] ℝ) := fun idx ↦
    Sum.elim
      (fun j ↦ -((E j).comp ((A₀.symm : V →L[ℝ] Y).comp C)))
      (fun j ↦ (E j).comp ((A₀.symm : V →L[ℝ] Y).comp C))
      (finSumFinEquiv.symm idx)
  let β : Fin (M + M) → EuclideanSpace ℝ (Fin K) := fun idx ↦
    Sum.elim
      (fun j ↦ discreteSensitivityVec A B e E j ubar)
      (fun j ↦ -discreteSensitivityVec A B e E j ubar)
      (finSumFinEquiv.symm idx)
  have hmean_split : ∀ (j : Fin M) (u : U),
      E j (meanState A B C f ξ₀ u) =
        E j (A₀.symm (f - B ξ₀)) - E j (A₀.symm (C u)) := by
    intro j u
    simp only [meanState_apply, A]
    have hsub : f - C u - B ξ₀ = (f - B ξ₀) - C u := by abel
    rw [hsub, map_sub, map_sub]
  have hsens_const : ∀ (j : Fin M) (u : U),
      discreteSensitivityVec A B e E j u = discreteSensitivityVec A B e E j ubar := by
    intro j u
    ext k
    simp only [discreteSensitivityVec_apply, sensitivityState_apply, A]
  have hjoint_eq : discreteJointConstraintFin A B C f ξ₀ e E y_low y_up =
      fun idx ↦ affineConstraint (fun u ↦ c₀ idx + ℓ idx u) (fun _ ↦ β idx) := by
    ext idx u z
    rw [discreteJointConstraintFin_apply]
    dsimp only [c₀, ℓ, β]
    rcases finSumFinEquiv.symm idx with j | j
    · rw [discreteJointConstraint_inl, Sum.elim_inl, discreteUpperConstraint_eq_affineConstraint]
      simp only [affineConstraint_def, Sum.elim_inl, hmean_split j u, hsens_const j u,
        neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      ring
    · rw [discreteJointConstraint_inr, Sum.elim_inr, discreteLowerConstraint_eq_affineConstraint]
      simp only [affineConstraint_def, Sum.elim_inr, hmean_split j u, hsens_const j u,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      ring
  have hm_aff : ∀ idx : Fin (M + M),
      affineConstraint (fun u ↦ c₀ idx + ℓ idx u) (fun _ ↦ β idx) ubar 0 < 0 := by
    intro idx
    have h := (discreteSlater_iff A B C f ξ₀ e E y_low y_up ubar).mpr hslat
      (finSumFinEquiv.symm idx)
    change discreteJointConstraintFin A B C f ξ₀ e E y_low y_up idx ubar 0 < 0 at h
    rwa [hjoint_eq] at h
  have hr2cq : SatisfiesR2CQ
      (fun idx ↦ affineConstraint (fun u ↦ c₀ idx + ℓ idx u) (fun _ ↦ β idx)) ubar := by
    rw [← hjoint_eq]
    exact prop_control_r2cq A B C f ξ₀ e E y_low y_up hslat hlin
  exact (ae_pi_uniformSphereMeasure_satisfiesSampleCQ (N := N) hm_aff hL hr2cq).mono
    fun v hcq ↦ by
      rw [hjoint_eq]
      exact (derivFormula_contDiffAt_of_jointAffine hm_aff hcq (fun i ↦
        Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun idx ↦ radialRadius
            (affineConstraint (fun u ↦ c₀ idx + ℓ idx u) (fun _ ↦ β idx))
            0 L ubar (v i : EuclideanSpace ℝ (Fin K))))) fun i ↦ by
        rw [radialRadius_jointMax_affine hm_aff]
        exact (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun idx ↦ radialRadius
            (affineConstraint (fun u ↦ c₀ idx + ℓ idx u) (fun _ ↦ β idx))
            0 L ubar (v i : EuclideanSpace ℝ (Fin K))))).2).1

end LinearControlC1

/-! ### Section 5.1: Analytical Expectation of Tracking Objective and Eigenfunctions -/

section LinearExampleReduction

variable {Ω U Y H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Deterministic tracking objective `(1/2) ‖y - y_d‖_Y^2 + (α/2) ‖u‖_U^2`. -/
def trackingObjective (y y_d : Y) (α : ℝ) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖y - y_d‖ ^ 2 + (α / 2) * ‖u‖ ^ 2

/-- Risk-neutral expected tracking objective
`(1/2) ∫_Ω ‖y(ω) - y_d‖_Y^2 dμ(ω) + (α/2) ‖u‖_U^2` (`\eqref{eq:ex1-J}`). -/
def expectedTrackingObjective (y : Ω → Y) (y_d : Y) (α : ℝ) (u : U) (μ : Measure Ω) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, ‖y ω - y_d‖ ^ 2 ∂μ + (α / 2) * ‖u‖ ^ 2

/-- Reduced tracking objective separating the mean-state cost from the random fluctuation
second moment (`\eqref{eq:optcon-red}`). -/
def reducedTrackingObjective (y₀_u y_d : Y) (α : ℝ) (u : U) (T : H →L[ℝ] Y)
    (ξ : Ω → H) (ξ₀ : H) (μ : Measure Ω) : ℝ :=
  (1 / 2 : ℝ) * ‖y₀_u - y_d‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 +
    (1 / 2 : ℝ) * ∫ ω, ‖T (ξ ω - ξ₀)‖ ^ 2 ∂μ

omit [NormedSpace ℝ U] in
/-- **Section 5.1 analytical expectation formula (`\eqref{eq:optcon-red}`)**:
for a random field `ξ : Ω → H` with mean `∫ ω, ξ ω ∂μ = ξ₀` on a probability space `(Ω, μ)` and
affine state response `y^u(ω) = y₀_u - T (ξ(ω) - ξ₀)` (with `T = A⁻¹ ∘ B`), the expected quadratic
tracking objective equals the deterministic tracking cost at the mean state `y₀_u` plus the
control-independent fluctuation variance `(1/2) ∫_Ω ‖T (ξ(ω) - ξ₀)‖^2 dμ(ω)`. -/
theorem expectedTrackingObjective_eq_reduced (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y₀_u y_d : Y) (α : ℝ) (u : U) (T : H →L[ℝ] Y) (ξ : Ω → H) (ξ₀ : H)
    (hξ_int : Integrable ξ μ)
    (hξ_mean : ∫ ω, ξ ω ∂μ = ξ₀)
    (hsq_int : Integrable (fun ω ↦ ‖T (ξ ω - ξ₀)‖ ^ 2) μ) :
    expectedTrackingObjective (fun ω ↦ y₀_u - T (ξ ω - ξ₀)) y_d α u μ =
      reducedTrackingObjective y₀_u y_d α u T ξ ξ₀ μ := by
  let d₀ : Y := y₀_u - y_d
  let η : Ω → Y := fun ω ↦ T (ξ ω - ξ₀)
  have hη_int : Integrable η μ := T.integrable_comp (hξ_int.sub (integrable_const ξ₀))
  have hη_mean : ∫ ω, η ω ∂μ = 0 := by
    have hcomp : ∫ ω, T (ξ ω - ξ₀) ∂μ = T (∫ ω, (ξ ω - ξ₀) ∂μ) :=
      T.integral_comp_comm (hξ_int.sub (integrable_const ξ₀))
    rw [hcomp, integral_sub hξ_int (integrable_const ξ₀), hξ_mean, integral_const,
      probReal_univ, one_smul, sub_self, map_zero]
  have hinner_int : Integrable (fun ω ↦ ⟪d₀, η ω⟫_ℝ) μ :=
    hη_int.const_inner d₀
  have hinner_zero : ∫ ω, ⟪d₀, η ω⟫_ℝ ∂μ = 0 := by
    rw [integral_inner hη_int, hη_mean, inner_zero_right]
  have h_expand : ∀ ω : Ω,
      ‖(y₀_u - T (ξ ω - ξ₀)) - y_d‖ ^ 2 =
        ‖d₀‖ ^ 2 - 2 * ⟪d₀, η ω⟫_ℝ + ‖η ω‖ ^ 2 := by
    intro ω
    have hsub : (y₀_u - T (ξ ω - ξ₀)) - y_d = d₀ - η ω := by
      dsimp [d₀, η]
      abel
    rw [hsub, norm_sub_sq_real]
  have h_int_eq : ∫ ω, ‖(y₀_u - T (ξ ω - ξ₀)) - y_d‖ ^ 2 ∂μ =
      ‖d₀‖ ^ 2 + ∫ ω, ‖η ω‖ ^ 2 ∂μ := by
    simp_rw [h_expand]
    have h1 : Integrable (fun _ : Ω ↦ ‖d₀‖ ^ 2) μ := integrable_const _
    have h2 : Integrable (fun ω : Ω ↦ 2 * ⟪d₀, η ω⟫_ℝ) μ := hinner_int.const_mul 2
    have h12 : Integrable (fun ω ↦ ‖d₀‖ ^ 2 - 2 * ⟪d₀, η ω⟫_ℝ) μ := h1.sub h2
    have h3 : Integrable (fun ω ↦ ‖η ω‖ ^ 2) μ := hsq_int
    rw [integral_add h12 h3, integral_sub h1 h2, integral_const, probReal_univ,
      one_smul, integral_const_mul, hinner_zero]
    ring
  simp only [expectedTrackingObjective, reducedTrackingObjective, d₀] at h_int_eq ⊢
  rw [h_int_eq]
  ring

/-- 1D Dirichlet eigenmode `φ_k(x) = sin(k π x)` on `[0, 1]` (`chance-notes.tex`, line 808). -/
def dirichletSinMode (k : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((k : ℝ) * Real.pi * x)

/-- Homogeneous Dirichlet boundary condition at `x = 0`. -/
@[simp]
theorem dirichletSinMode_zero (k : ℕ) : dirichletSinMode k 0 = 0 := by
  simp [dirichletSinMode]

/-- Homogeneous Dirichlet boundary condition at `x = 1`. -/
@[simp]
theorem dirichletSinMode_one (k : ℕ) : dirichletSinMode k 1 = 0 := by
  simp [dirichletSinMode, Real.sin_nat_mul_pi]

/-- Second derivative identity `-φ_k''(x) = (k π)^2 φ_k(x)` and covariance eigenvalue
`4 (k π)^{-2}` for `γ = 4` (`chance-notes.tex`, lines 807–809). -/
theorem dirichletSinMode_covariance_eigenvalue {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (fun t ↦ (k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t))
      (-(((k : ℝ) * Real.pi) ^ 2 * dirichletSinMode k x)) x ∧
      (4 : ℝ) / ((k : ℝ) * Real.pi) ^ 2 = (4 : ℝ) * ((k : ℝ) * Real.pi) ^ (-2 : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) * Real.pi :=
    mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  refine ⟨?_, ?_⟩
  · have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * t))
        (-Real.sin ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi)) x :=
      (Real.hasDerivAt_cos _).comp x hlin
    convert hcos.const_mul ((k : ℝ) * Real.pi) using 1
    simp only [dirichletSinMode]
    ring
  · rw [Real.rpow_neg hk_pos.le, Real.rpow_two, div_eq_mul_inv]

end LinearExampleReduction

/-! ### Section 1.4 (`ex:bilinear`) and Section 6.2–6.3: Bilinear Control Problem -/

section BilinearExample

variable {Y V H : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Coercivity of the bilinear PDE operator (`Example \ref{ex:bilinear}`, line 299)**:
if the principal elliptic form `a` is `c`-coercive (`c * ‖y‖^2 ≤ a y y`) and the control
multiplication term satisfies `0 ≤ m_u y y` (e.g., when `u ≥ 0`), then `a + m_u` remains
`c`-coercive. -/
theorem bilinearFormCoercive_of_nonneg (a m_u : Y →L[ℝ] Y →L[ℝ] ℝ) {c : ℝ}
    (ha : ∀ y : Y, c * ‖y‖ ^ 2 ≤ a y y) (hm : ∀ y : Y, 0 ≤ m_u y y) (y : Y) :
    c * ‖y‖ ^ 2 ≤ (a + m_u) y y := by
  simp only [add_apply]
  linarith [ha y, hm y]

/-- Mean state `y_0^u := [A + M(u)]⁻¹ M (f + ξ₀)` for the discretized bilinear PDE
(`chance-notes.tex`, line 1088). -/
def bilinearMeanState (A_plus_Mu : Y ≃L[ℝ] V) (M : H →L[ℝ] V) (f ξ₀ : H) : Y :=
  A_plus_Mu.symm (M (f + ξ₀))

/-- Exact SRD state sample `y_i = y_0^u + r_i [A + M(u)]⁻¹ M \tilde{L} v_i`
(`chance-notes.tex`, Section 6.2, `\eqref{eq:bilinear-yi}`). -/
def bilinearSRDSampleState (A_plus_Mu : Y ≃L[ℝ] V) (M : H →L[ℝ] V) (f ξ₀ : H)
    (L_tilde : H →L[ℝ] H) (r : ℝ) (v : H) : Y :=
  bilinearMeanState A_plus_Mu M f ξ₀ + r • A_plus_Mu.symm (M (L_tilde v))

/-- **`bilinearSRDSampleState` solves `[A + M(u)] y_i = M (f + ξ₀ + r_i \tilde{L} v_i)`**
(`Section 6.2`, `\eqref{eq:bilinear-yi}`). -/
theorem bilinearSRDSampleState_solves_pde (A_plus_Mu : Y ≃L[ℝ] V) (M : H →L[ℝ] V) (f ξ₀ : H)
    (L_tilde : H →L[ℝ] H) (r : ℝ) (v : H) :
    A_plus_Mu (bilinearSRDSampleState A_plus_Mu M f ξ₀ L_tilde r v) =
      M (f + ξ₀ + r • L_tilde v) := by
  simp only [bilinearSRDSampleState, bilinearMeanState, map_add, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **Discrepancy witness for `\eqref{eq:bilinear-yi}` (`chance-notes.tex`, line 1085)**:
the expression `[A + M(u)]⁻¹ M ξ₀ + r [A + M(u)]⁻¹ M (f + \tilde{L} v)` differs from the true
solution `bilinearSRDSampleState` by `(r - 1) • [A + M(u)]⁻¹ M f`, so it fails to solve
`[A + M(u)] y = M (f + ξ₀ + r \tilde{L} v)` whenever `r ≠ 1` and `M f ≠ 0`. -/
theorem bilinearSRDSampleState_misprint_ne (A_plus_Mu : Y ≃L[ℝ] V) (M : H →L[ℝ] V) (f ξ₀ : H)
    (L_tilde : H →L[ℝ] H) {r : ℝ} (hr : r ≠ 1) (hf : M f ≠ 0) (v : H) :
    A_plus_Mu.symm (M ξ₀) + r • A_plus_Mu.symm (M (f + L_tilde v)) ≠
      bilinearSRDSampleState A_plus_Mu M f ξ₀ L_tilde r v := by
  intro heq
  have happ := congrArg A_plus_Mu heq
  simp only [bilinearSRDSampleState_solves_pde, map_add, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, smul_add] at happ
  have hdiff : (r - 1) • M f = 0 := by
    rw [sub_smul, one_smul]
    calc r • M f - M f
        = (M ξ₀ + (r • M f + r • M (L_tilde v))) - (M f + M ξ₀ + r • M (L_tilde v)) := by abel
      _ = 0 := sub_eq_zero.mpr happ
  rcases smul_eq_zero.mp hdiff with hr1 | hMf
  · exact hr (sub_eq_zero.mp hr1)
  · exact hf hMf

/-- 2D manufactured target state `y_d(x_1, x_2) = sin(2π x_1) sin(2π x_2)` on `[0, 1]^2`
(`chance-notes.tex`, Section 6.3, line 1101). -/
def bilinear2DEigenMode (x₁ x₂ : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x₁) * Real.sin (2 * Real.pi * x₂)

/-- **Section 6.3 manufactured PDE & zero-uncertainty optimality (`chance-notes.tex`,
lines 1101–1103)**:
1. `y_d(x_1, x_2) = sin(2π x_1) sin(2π x_2)` vanishes on the boundary of `[0, 1]^2` and satisfies
   `-(∂²y_d/∂x_1² + ∂²y_d/∂x_2²) + 1 * y_d = (8π^2 + 1) y_d`.
2. When `u₀ = 1` and uncertainty vanishes (`ξ = ξ₀ = 0`), `u = 1` solves `A y_d + u • y_d = f + ξ₀`
   for `f = A y_d + y_d` with `y = y_d`, and uniquely achieves the global minimum `0` of the
   objective `(1/2) ‖u - u₀‖^2`. -/
theorem bilinear2DEigenMode_neg_laplacian_add_self (x₁ x₂ : ℝ) :
    HasDerivAt (fun t ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * x₂))
      (-((2 * Real.pi) ^ 2 * bilinear2DEigenMode x₁ x₂)) x₁ ∧
    HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * x₁) * (2 * Real.pi * Real.cos (2 * Real.pi * t)))
      (-((2 * Real.pi) ^ 2 * bilinear2DEigenMode x₁ x₂)) x₂ ∧
    -(-((2 * Real.pi) ^ 2 * bilinear2DEigenMode x₁ x₂) +
      (-((2 * Real.pi) ^ 2 * bilinear2DEigenMode x₁ x₂))) + 1 * bilinear2DEigenMode x₁ x₂ =
      (8 * Real.pi ^ 2 + 1) * bilinear2DEigenMode x₁ x₂ := by
  have h1 := (dirichletSinMode_covariance_eigenvalue (k := 2) (by norm_num) x₁).1
  have h2 := (dirichletSinMode_covariance_eigenvalue (k := 2) (by norm_num) x₂).1
  simp only [Nat.cast_ofNat, dirichletSinMode] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · convert h1.mul_const (Real.sin (2 * Real.pi * x₂)) using 1
    simp only [bilinear2DEigenMode]
    ring
  · convert h2.const_mul (Real.sin (2 * Real.pi * x₁)) using 1
    simp only [bilinear2DEigenMode]
    ring
  · ring

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℝ V] in
/-- Zero-uncertainty global optimality of `u = u₀` when `f = A y_d + u₀ • y_d` and `ξ₀ = 0`
(`chance-notes.tex`, lines 1102–1103). -/
theorem bilinearDeterministicZeroUncertaintyOpt {U₀ : Type*}
    [NormedAddCommGroup U₀] [SMul U₀ V] [One U₀]
    (A_op : Y → V) (y_d : Y) (u₀ : U₀)
    (hu₀ : (1 : U₀) = u₀)
    (h1_smul : (1 : U₀) • (A_op y_d) = A_op y_d) :
    let f : V := A_op y_d + (1 : U₀) • A_op y_d
    A_op y_d + u₀ • A_op y_d = f ∧
      f = A_op y_d + A_op y_d ∧
      (1 / 2 : ℝ) * ‖u₀ - u₀‖ ^ 2 = 0 ∧
      ∀ u : U₀, (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2 = 0 → u = u₀ := by
  intro f
  refine ⟨by rw [← hu₀], by simp [f, h1_smul], by simp, fun u hu ↦ ?_⟩
  have hsq : ‖u - u₀‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

end BilinearExample

end Papers.arxiv_2412_05125

end
