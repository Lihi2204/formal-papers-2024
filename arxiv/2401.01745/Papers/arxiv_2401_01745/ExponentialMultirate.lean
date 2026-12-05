module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Rosilho de Souza, Marcus J. Grote,
   Simone Pezzuto, Rolf Krause, "Explicit stabilized multirate methods for the monodomain model
   in cardiac electrophysiology", arXiv:2401.01745, https://arxiv.org/abs/2401.01745. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevStageRecurrence
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import PaperLib.NumericalAnalysis.FiniteElement.LumpedMassGershgorin.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Exponential Multirate Explicit Stabilized Methods and IMEX-RL Baseline

Formalization of the exponential multirate Runge–Kutta–Chebyshev (emRKC) method and the baseline
IMEX-RL and EXEX-RL schemes from Sections 4.1–4.3 (`src/exp_mES.tex`) and Section 5
(`src/num_exp.tex`) of `arXiv:2401.01745`, using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Exponential Euler and $\varphi_1$ API (`eq:exp_E`, `algo:emRKC_expE_id`)**:
  `expPhi`, `expPhi_zero`, `expPhi_eq_div`, `expPhi_pos`, `expPhi_nonneg`,
  `expPhi_le_one_of_nonpos`, `matrix_phiSeries_diagonal`, `expPhi_diagonal`,
  `smul_phiSeries_one_mulVec_mulVec`, `expEuler_roundoff_id`, `expEulerStep`.
- **Split auxiliary problem and emRKC (`eq:auxp_exp`, `algo:emRKC`)**:
  `emrkcExpPoint`, `emrkcAuxFlow`, `emrkcExactAveragedForce`, `emrkcDefaultEps`,
  `emrkcGetStages`, `emrkcAveragedForce`, `emrkcStageIter`, `emrkcStep`, with quantitative
  $O(\eta^2)$ and $O(\eta)$ consistency bounds.
- **Progressive splitting (`rem:auxp_exp_progr`)**:
  `emrkcProgressiveAuxFlow`, `emrkcProgressiveAveragedForce`, and $O(\eta)$ agreement with both
  `emrkcExactAveragedForce` and `emrkcAveragedForce`.
- **Baseline IMEX-RL, EXEX-RL, and relative $L^2$ error (`algo:imexexp`, `src/num_exp.tex:77-79`)**:
  `imexRLMatrix`, `posDef_imexRLMatrix`, `isUnit_imexRLMatrix`, `isUnit_imexRLMatrix_galerkin`,
  `imexRLStep`, `exexRLStep`, `relL2Error`, and non-degenerate `Fin 2` witnesses.
-/

public section

open MeasureTheory
open scoped Matrix Topology NNReal

namespace Papers.arxiv_2401_01745

/-! ### Exponential Euler Method and Scalar/Matrix $\varphi_1$-Function API -/

section ExpPhi

/-- The entire $\varphi_1$-function $\varphi(a) = \sum_{k=0}^\infty \frac{a^k}{(k+1)!}$, defined
via `NumericalAnalysis.phiSeries 1`. -/
noncomputable def expPhi {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] (a : 𝔸) : 𝔸 :=
  NumericalAnalysis.phiSeries 1 a

/-- Definitional unfolding of `expPhi` as `NumericalAnalysis.phiSeries 1`. -/
theorem expPhi_def {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] :
    (expPhi : 𝔸 → 𝔸) = NumericalAnalysis.phiSeries 1 := by rfl

@[simp, grind =]
theorem expPhi_apply {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] (a : 𝔸) :
    expPhi a = NumericalAnalysis.phiSeries 1 a := by rfl

/-- Evaluation `expPhi 0 = 1` in any topological field of characteristic zero. -/
theorem expPhi_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [TopologicalSpace 𝕜] :
    expPhi (0 : 𝕜) = 1 := by
  rw [expPhi_apply, NumericalAnalysis.phiSeries_apply_zero_field 1]; norm_num

/-- Quotient formula `expPhi z = (NormedSpace.exp z - 1) / z` for `z ≠ 0`. -/
theorem expPhi_eq_div {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜]
    {z : 𝕜} (hz : z ≠ 0) : expPhi z = (NormedSpace.exp z - 1) / z := by
  rw [expPhi_apply, NumericalAnalysis.phiSeries_succ_eq_div 0 hz, NumericalAnalysis.phiSeries_zero]
  norm_num

/-- Real quotient formula `expPhi z = (Real.exp z - 1) / z` for `z ≠ 0`. -/
theorem expPhi_real_eq_div {z : ℝ} (hz : z ≠ 0) : expPhi z = (Real.exp z - 1) / z := by
  rw [expPhi_eq_div hz, Real.exp_eq_exp_ℝ]

/-- Invertibility-free real scalar identity `z * expPhi z = Real.exp z - 1`. -/
theorem mul_expPhi_real (z : ℝ) : z * expPhi z = Real.exp z - 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [expPhi_real_eq_div hz, mul_div_cancel₀ _ hz]

/-- Strict positivity of `expPhi z` for every `z : ℝ`. -/
theorem expPhi_pos (z : ℝ) : 0 < expPhi z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [expPhi_real_eq_div hz.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hz)) hz
  · rw [expPhi_zero]; exact zero_lt_one
  · rw [expPhi_real_eq_div hz.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)) hz

/-- Nonnegativity of `expPhi z` for every `z : ℝ`. -/
theorem expPhi_nonneg (z : ℝ) : 0 ≤ expPhi z := (expPhi_pos z).le

/-- Upper bound `expPhi z ≤ 1` for every nonpositive `z ≤ 0`. -/
theorem expPhi_le_one_of_nonpos {z : ℝ} (hz : z ≤ 0) : expPhi z ≤ 1 := by
  rcases hz.eq_or_lt with rfl | hneg
  · rw [expPhi_zero]
  · rw [expPhi_real_eq_div hneg.ne, div_le_iff_of_neg hneg]; linarith [Real.add_one_le_exp z]

private lemma exp_pi_apply {ι : Type*} [Finite ι] (v : ι → ℝ) (i : ι) :
    NormedSpace.exp v i = Real.exp (v i) := by
  cases nonempty_fintype ι
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • v ^ k) (NormedSpace.exp v) := by
    rw [NormedSpace.exp_eq_tsum ℝ]; exact (NormedSpace.expSeries_summable' v).hasSum
  have hreal : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • v i ^ k) (Real.exp (v i)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (v i)).hasSum
  exact ((Pi.hasSum.mp hsum) i).unique hreal

/-- Entrywise evaluation of `NumericalAnalysis.phiSeries` on diagonal matrices. -/
theorem matrix_phiSeries_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R] (j : ℕ) (d : ι → R) :
    NumericalAnalysis.phiSeries j (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ NumericalAnalysis.phiSeries j (d i)) := by
  ext i k
  have hs := NumericalAnalysis.matrix_phiSeries_entry_hasSum j (Matrix.diagonal d) i k
  by_cases hik : i = k
  · subst hik
    have hcongr : (fun n : ℕ ↦ (((n + j).factorial : ℚ)⁻¹) • ((Matrix.diagonal d) ^ n) i i) =
        fun n : ℕ ↦ (((n + j).factorial : ℚ)⁻¹) • d i ^ n := by
      ext n; rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply]
    rw [hcongr] at hs
    simpa [Matrix.diagonal_apply_eq] using hs.unique (NumericalAnalysis.hasSum_phiSeries j (d i))
  · have hzero : (fun n : ℕ ↦ (((n + j).factorial : ℚ)⁻¹) • ((Matrix.diagonal d) ^ n) i k) =
        0 := by ext n; simp [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hik]
    rw [hzero] at hs
    simpa [Matrix.diagonal_apply_ne _ hik] using hs.unique hasSum_zero

/-- Diagonal specialization of `expPhi` for matrices over a complete normed `ℚ`-ring. -/
theorem expPhi_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R] (d : ι → R) :
    expPhi (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ expPhi (d i)) :=
  matrix_phiSeries_diagonal 1 d

/-- Roundoff-avoiding exponential Euler identity (`algo:emRKC_expE_id`):
`η • (phiSeries 1 (η • Λ) *ᵥ (Λ *ᵥ v)) = (NormedSpace.exp (η • Λ) - 1) *ᵥ v`. -/
theorem smul_phiSeries_one_mulVec_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (η : ℝ) (v : ι → ℝ) :
    η • (NumericalAnalysis.phiSeries 1 (η • Λ) *ᵥ (Λ *ᵥ v)) =
      (NormedSpace.exp (η • Λ) - 1) *ᵥ v := by
  have hrec := NumericalAnalysis.matrix_phiSeries_succ_mul 0 (η • Λ)
  rw [NumericalAnalysis.phiSeries_zero] at hrec
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hrec
  calc η • (NumericalAnalysis.phiSeries 1 (η • Λ) *ᵥ (Λ *ᵥ v))
      = NumericalAnalysis.phiSeries 1 (η • Λ) *ᵥ ((η • Λ) *ᵥ v) := by
          rw [← Matrix.mulVec_smul, Matrix.smul_mulVec]
    _ = (NumericalAnalysis.phiSeries 1 (η • Λ) * (η • Λ)) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = (NormedSpace.exp (η • Λ) - 1) *ᵥ v := by rw [hrec]

/-- Roundoff-avoiding exponential Euler identity in difference form `y - y_inf`. -/
theorem expEuler_roundoff_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (η : ℝ) (y y_inf : ι → ℝ) :
    η • (NumericalAnalysis.phiSeries 1 (η • Λ) *ᵥ (Λ *ᵥ (y - y_inf))) =
      (NormedSpace.exp (η • Λ) - 1) *ᵥ (y - y_inf) :=
  smul_phiSeries_one_mulVec_mulVec Λ η (y - y_inf)

/-- One exponential Euler step (`eq:exp_E`) for `y' = Λ (y - y_∞)` with step size `η`. -/
noncomputable def expEulerStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (y_inf : ι → ℝ) (η : ℝ) (y : ι → ℝ) : ι → ℝ :=
  y + η • (expPhi (η • Λ) *ᵥ (Λ *ᵥ (y - y_inf)))

/-- Definitional unfolding of `expEulerStep`. -/
theorem expEulerStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (y_inf : ι → ℝ) (η : ℝ) :
    expEulerStep Λ y_inf η =
      fun y ↦ y + η • (expPhi (η • Λ) *ᵥ (Λ *ᵥ (y - y_inf))) := by rfl

@[simp, grind =]
theorem expEulerStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (y_inf : ι → ℝ) (η : ℝ) (y : ι → ℝ) (i : ι) :
    expEulerStep Λ y_inf η y i =
      y i + η * (expPhi (η • Λ) *ᵥ (Λ *ᵥ (y - y_inf))) i := by rfl

@[simp, grind =]
theorem expEulerStep_zero_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (y_inf y : ι → ℝ) : expEulerStep Λ y_inf 0 y = y := by ext i; simp

/-- Equivalence between the $\varphi_1$-form and matrix-exponential form of `expEulerStep`. -/
theorem expEulerStep_eq_exp_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (y_inf : ι → ℝ) (η : ℝ) (y : ι → ℝ) :
    expEulerStep Λ y_inf η y = y + (NormedSpace.exp (η • Λ) - 1) *ᵥ (y - y_inf) := by
  rw [expEulerStep_def]; simp only [expPhi_apply]; congr 1
  exact expEuler_roundoff_id Λ η y y_inf

/-- Componentwise scalar exponential Euler formula when `Λ = Matrix.diagonal d`. -/
theorem expEulerStep_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d y_inf : ι → ℝ) (η : ℝ) (y : ι → ℝ) (i : ι) :
    expEulerStep (Matrix.diagonal d) y_inf η y i =
      y i + (Real.exp (η * d i) - 1) * (y i - y_inf i) := by
  rw [expEulerStep_eq_exp_sub_one,
    show η • Matrix.diagonal d = Matrix.diagonal (η • d) from by
      ext j k; by_cases hjk : j = k <;> simp [hjk],
    Matrix.exp_diagonal]
  simp only [Pi.add_apply, Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.one_mulVec,
    Pi.sub_apply, exp_pi_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Componentwise $\varphi_1$-formula for `expEulerStep` when `Λ = Matrix.diagonal d`. -/
theorem expEulerStep_diagonal_phi_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d y_inf : ι → ℝ) (η : ℝ) (y : ι → ℝ) (i : ι) :
    expEulerStep (Matrix.diagonal d) y_inf η y i =
      y i + η * expPhi (η * d i) * (d i * (y i - y_inf i)) := by
  rw [expEulerStep_diagonal_apply, mul_assoc, ← mul_expPhi_real (η * d i)]; ring

end ExpPhi

/-! ### Split Auxiliary Problem, emRKC Algorithm, and First-Order Consistency -/

section EmrkcDefs

/-- Adding a constant preserves a Lipschitz bound. -/
private lemma lipschitzWith_add_const {E : Type*} [NormedAddCommGroup E] {f : E → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) (c : E) : LipschitzWith K (fun u ↦ f u + c) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using hf.dist_le_mul u v

/-- Exact solution flow of `u' = f_F u + f_S y_E` (`eq:auxp_exp_b`) via
`TauCeti.flowOfLipschitz`. -/
noncomputable def emrkcAuxFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (fF fS : E → E) {K : ℝ≥0} (hfF : LipschitzWith K fF) (yE : E) :
    Flow ℝ E :=
  TauCeti.flowOfLipschitz (fun u ↦ fF u + fS yE) (lipschitzWith_add_const hfF (fS yE))

/-- Definitional characterization of `emrkcAuxFlow` via `TauCeti.flowOfLipschitz_congr`. -/
theorem emrkcAuxFlow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (fF fS : E → E) {K : ℝ≥0} (hfF : LipschitzWith K fF) (yE : E)
    {K' : ℝ≥0} (hadd : LipschitzWith K' (fun u ↦ fF u + fS yE)) :
    emrkcAuxFlow fF fS hfF yE = TauCeti.flowOfLipschitz (fun u ↦ fF u + fS yE) hadd :=
  TauCeti.flowOfLipschitz_congr _ hadd

/-- Evaluation characterization of `emrkcAuxFlow`. -/
theorem emrkcAuxFlow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (fF fS : E → E) {K : ℝ≥0} (hfF : LipschitzWith K fF)
    (yE : E) {K' : ℝ≥0} (hadd : LipschitzWith K' (fun u ↦ fF u + fS yE)) (s : ℝ) (u₀ : E) :
    emrkcAuxFlow fF fS hfF yE s u₀ =
      TauCeti.flowOfLipschitz (fun u ↦ fF u + fS yE) hadd s u₀ := by
  rw [emrkcAuxFlow_def fF fS hfF yE hadd]

/-- Every trajectory of `emrkcAuxFlow` satisfies `u'(s) = f_F (u s) + f_S y_E`. -/
theorem hasDerivAt_emrkcAuxFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (fF fS : E → E) {K : ℝ≥0} (hfF : LipschitzWith K fF)
    (yE u₀ : E) (s : ℝ) :
    HasDerivAt (fun τ ↦ emrkcAuxFlow fF fS hfF yE τ u₀)
      (fF (emrkcAuxFlow fF fS hfF yE s u₀) + fS yE) s := by
  rw [emrkcAuxFlow_def fF fS hfF yE (lipschitzWith_add_const hfF (fS yE))]
  exact TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_add_const hfF (fS yE)) u₀ s

/-- Integral equation for `emrkcAuxFlow`. -/
theorem emrkcAuxFlow_eq_add_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (fF fS : E → E) {K : ℝ≥0} (hfF : LipschitzWith K fF)
    (yE u₀ : E) (s : ℝ) :
    emrkcAuxFlow fF fS hfF yE s u₀ =
      u₀ + ∫ τ in (0 : ℝ)..s, (fF (emrkcAuxFlow fF fS hfF yE τ u₀) + fS yE) := by
  rw [emrkcAuxFlow_def fF fS hfF yE (lipschitzWith_add_const hfF (fS yE))]
  exact TauCeti.flowOfLipschitz_eq_add_integral (lipschitzWith_add_const hfF (fS yE)) u₀ s

/-- Default RKC/emRKC damping parameter `ε = 0.05` (`1 / 20`). -/
noncomputable def emrkcDefaultEps : ℝ := 1 / 20

/-- Definitional unfolding of `emrkcDefaultEps`. -/
theorem emrkcDefaultEps_def : emrkcDefaultEps = (1 / 20 : ℝ) := by rfl

/-- The RKC stability factor `β(1 / 20)` equals `29 / 15`. -/
theorem rkcBeta_emrkcDefaultEps : NumericalAnalysis.rkcBeta emrkcDefaultEps = 29 / 15 := by
  rw [NumericalAnalysis.rkcBeta_def, emrkcDefaultEps_def]; norm_num

/-- Stage selection `get_stages(Δt, ρ, ε)` returning `(s, ℓ_s)` with
`s = max 1 ⌈√(Δt * ρ / β(ε))⌉` and `ℓ_s = β(ε) s²`. -/
noncomputable def emrkcGetStages (dt rho eps : ℝ) : ℕ × ℝ :=
  let s := max 1 (Nat.ceil (Real.sqrt (dt * rho / NumericalAnalysis.rkcBeta eps)))
  (s, NumericalAnalysis.rkcBeta eps * (s : ℝ) ^ 2)

/-- Definitional unfolding of `emrkcGetStages`. -/
theorem emrkcGetStages_def (dt rho eps : ℝ) :
    emrkcGetStages dt rho eps =
      let s := max 1 (Nat.ceil (Real.sqrt (dt * rho / NumericalAnalysis.rkcBeta eps)))
      (s, NumericalAnalysis.rkcBeta eps * (s : ℝ) ^ 2) := by rfl

/-- The stage count returned by `emrkcGetStages` is always at least `1`. -/
theorem one_le_emrkcGetStages (dt rho eps : ℝ) : 1 ≤ (emrkcGetStages dt rho eps).1 := by
  rw [emrkcGetStages_def]; exact le_max_left _ _

@[simp, grind =]
theorem emrkcGetStages_snd (dt rho eps : ℝ) :
    (emrkcGetStages dt rho eps).2 =
      NumericalAnalysis.rkcBeta eps * ((emrkcGetStages dt rho eps).1 : ℝ) ^ 2 := by rfl

/-- Stage selection ensures `dt * ρ ≤ β(ε) * s²` when `0 ≤ dt`, `0 ≤ rho`, and `eps < 3 / 2`. -/
theorem mul_le_emrkcGetStages_snd {dt rho eps : ℝ} (hdt : 0 ≤ dt) (hrho : 0 ≤ rho)
    (heps : eps < 3 / 2) : dt * rho ≤ (emrkcGetStages dt rho eps).2 := by
  have hbeta : 0 < NumericalAnalysis.rkcBeta eps := by
    rw [NumericalAnalysis.rkcBeta_def]; linarith
  rw [emrkcGetStages_snd]
  have hsqrt_le : Real.sqrt (dt * rho / NumericalAnalysis.rkcBeta eps) ≤
      ((emrkcGetStages dt rho eps).1 : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast le_max_right 1
        (Nat.ceil (Real.sqrt (dt * rho / NumericalAnalysis.rkcBeta eps))))
  have hsq := (Real.sq_sqrt (div_nonneg (mul_nonneg hdt hrho) hbeta.le)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2)
  exact (div_le_iff₀' hbeta).mp hsq

section VectorEmrkc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))

/-- Exponential Euler initial state `y_E = y + (exp (η • Λ y) - 1) *ᵥ (y - y_∞ y)`
(`eq:auxp_exp_a`). -/
noncomputable def emrkcExpPoint (η : ℝ) (y : ι → ℝ) : ι → ℝ :=
  y + (NormedSpace.exp (η • Λ y) - 1) *ᵥ (y - y_inf y)

/-- Definitional unfolding of `emrkcExpPoint`. -/
theorem emrkcExpPoint_def (η : ℝ) :
    emrkcExpPoint Λ y_inf η =
      fun y ↦ y + (NormedSpace.exp (η • Λ y) - 1) *ᵥ (y - y_inf y) := by rfl

@[simp, grind =]
theorem emrkcExpPoint_apply (η : ℝ) (y : ι → ℝ) (i : ι) :
    emrkcExpPoint Λ y_inf η y i =
      y i + ((NormedSpace.exp (η • Λ y) - 1) *ᵥ (y - y_inf y)) i := by rfl

@[simp, grind =]
theorem emrkcExpPoint_zero (y : ι → ℝ) : emrkcExpPoint Λ y_inf 0 y = y := by
  rw [emrkcExpPoint_def]; dsimp only
  rw [zero_smul, NormedSpace.exp_zero, sub_self, Matrix.zero_mulVec, add_zero]

/-- Representation of `emrkcExpPoint` via `NumericalAnalysis.phiSeries 1`. -/
theorem emrkcExpPoint_eq_add_smul_phiSeries (η : ℝ) (y : ι → ℝ) :
    emrkcExpPoint Λ y_inf η y =
      y + η • (NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ (Λ y *ᵥ (y - y_inf y))) := by
  rw [emrkcExpPoint_def]; exact (congrArg (y + ·) (expEuler_roundoff_id (Λ y) η y (y_inf y))).symm

/-- Exact averaged force `η⁻¹ • (u(η) - y)` of the split auxiliary problem, guarded to `0` at
`η = 0`. -/
noncomputable def emrkcExactAveragedForce (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) (η : ℝ) (y : ι → ℝ) : ι → ℝ :=
  if η = 0 then 0
  else
    let yE := emrkcExpPoint Λ y_inf η y
    η⁻¹ • (emrkcAuxFlow fF fS hfF yE η yE - y)

/-- Definitional unfolding of `emrkcExactAveragedForce`. -/
theorem emrkcExactAveragedForce_def (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) (η : ℝ) (y : ι → ℝ) :
    emrkcExactAveragedForce Λ y_inf fF fS hfF η y =
      if η = 0 then 0
      else η⁻¹ • (emrkcAuxFlow fF fS hfF (emrkcExpPoint Λ y_inf η y) η
        (emrkcExpPoint Λ y_inf η y) - y) := by rfl

@[simp, grind =]
theorem emrkcExactAveragedForce_zero (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) (y : ι → ℝ) :
    emrkcExactAveragedForce Λ y_inf fF fS hfF 0 y = 0 := by
  simp [emrkcExactAveragedForce_def]

@[simp, grind =]
theorem emrkcExactAveragedForce_of_ne_zero (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) {η : ℝ} (hη : η ≠ 0) (y : ι → ℝ) :
    emrkcExactAveragedForce Λ y_inf fF fS hfF η y =
      η⁻¹ • (emrkcAuxFlow fF fS hfF (emrkcExpPoint Λ y_inf η y) η
        (emrkcExpPoint Λ y_inf η y) - y) := by
  simp [emrkcExactAveragedForce_def, hη]

/-- Numerical averaged force `Averaged_Force` in `algo:emRKC` via `m`-stage inner RKC. -/
noncomputable def emrkcAveragedForce (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps : ℝ) (m : ℕ)
    (t η : ℝ) (y : ι → ℝ) : ι → ℝ :=
  if η = 0 then 0
  else
    let yE := emrkcExpPoint Λ y_inf η y
    let uEta := NumericalAnalysis.rkcStageIter m eps η (fun r u ↦ fF r u + fS t yE) t yE m
    η⁻¹ • (uEta - y)

/-- Definitional unfolding of `emrkcAveragedForce`. -/
theorem emrkcAveragedForce_def (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps : ℝ) (m : ℕ)
    (t η : ℝ) (y : ι → ℝ) :
    emrkcAveragedForce Λ y_inf fF fS eps m t η y =
      if η = 0 then 0
      else
        let yE := emrkcExpPoint Λ y_inf η y
        let uEta := NumericalAnalysis.rkcStageIter m eps η (fun r u ↦ fF r u + fS t yE) t yE m
        η⁻¹ • (uEta - y) := by rfl

@[simp, grind =]
theorem emrkcAveragedForce_zero (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps : ℝ) (m : ℕ)
    (t : ℝ) (y : ι → ℝ) : emrkcAveragedForce Λ y_inf fF fS eps m t 0 y = 0 := by
  simp [emrkcAveragedForce_def]

@[simp, grind =]
theorem emrkcAveragedForce_of_ne_zero (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps : ℝ) (m : ℕ)
    (t : ℝ) {η : ℝ} (hη : η ≠ 0) (y : ι → ℝ) :
    emrkcAveragedForce Λ y_inf fF fS eps m t η y =
      η⁻¹ • (NumericalAnalysis.rkcStageIter m eps η
          (fun r u ↦ fF r u + fS t (emrkcExpPoint Λ y_inf η y))
          t (emrkcExpPoint Λ y_inf η y) m - y) := by
  simp [emrkcAveragedForce_def, hη]

/-- Outer stage iteration of the emRKC method (`algo:emRKC`). -/
noncomputable def emrkcStageIter (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS t dt : ℝ)
    (y : ι → ℝ) (j : ℕ) : ι → ℝ :=
  let (s, ellS) := emrkcGetStages dt rhoS eps
  let η := 2 * dt / ellS
  let m := (emrkcGetStages η rhoF eps).1
  NumericalAnalysis.rkcStageIter s eps dt
    (fun τ w ↦ emrkcAveragedForce Λ y_inf fF fS eps m τ η w) t y j

/-- Definitional unfolding of `emrkcStageIter`. -/
theorem emrkcStageIter_def (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS t dt : ℝ)
    (y : ι → ℝ) (j : ℕ) :
    emrkcStageIter Λ y_inf fF fS eps rhoF rhoS t dt y j =
      let (s, ellS) := emrkcGetStages dt rhoS eps
      let η := 2 * dt / ellS
      let m := (emrkcGetStages η rhoF eps).1
      NumericalAnalysis.rkcStageIter s eps dt
        (fun τ w ↦ emrkcAveragedForce Λ y_inf fF fS eps m τ η w) t y j := by rfl

@[simp, grind =]
theorem emrkcStageIter_zero (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS t dt : ℝ)
    (y : ι → ℝ) : emrkcStageIter Λ y_inf fF fS eps rhoF rhoS t dt y 0 = y := by rfl

/-- One full time step of `emRKC_Step` (`algo:emRKC`). -/
noncomputable def emrkcStep (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS t dt : ℝ)
    (y : ι → ℝ) : ι → ℝ :=
  emrkcStageIter Λ y_inf fF fS eps rhoF rhoS t dt y (emrkcGetStages dt rhoS eps).1

/-- Definitional unfolding of `emrkcStep`. -/
theorem emrkcStep_def (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS t dt : ℝ)
    (y : ι → ℝ) :
    emrkcStep Λ y_inf fF fS eps rhoF rhoS t dt y =
      emrkcStageIter Λ y_inf fF fS eps rhoF rhoS t dt y
        (emrkcGetStages dt rhoS eps).1 := by rfl

@[simp, grind =]
theorem emrkcStep_apply (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS t dt : ℝ)
    (y : ι → ℝ) :
    emrkcStep Λ y_inf fF fS eps rhoF rhoS t dt y =
      let (s, ellS) := emrkcGetStages dt rhoS eps
      let η := 2 * dt / ellS
      let m := (emrkcGetStages η rhoF eps).1
      NumericalAnalysis.rkcStageIter s eps dt
        (fun τ w ↦ emrkcAveragedForce Λ y_inf fF fS eps m τ η w) t y s := by rfl

/-- Zero-step identity for `emrkcStep`. -/
theorem emrkcStep_zero_dt (fF fS : ℝ → (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS t : ℝ)
    (y : ι → ℝ) : emrkcStep Λ y_inf fF fS eps rhoF rhoS t 0 y = y := by
  rw [emrkcStep_apply, emrkcGetStages_def]; simp [NumericalAnalysis.rkcStageIter_one]

end VectorEmrkc

end EmrkcDefs

section EmrkcAccuracy

private lemma factorial_mul_factorial_le_add (j k : ℕ) :
    j.factorial * k.factorial ≤ (k + j).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_right_comm, Nat.factorial_succ, Nat.factorial_succ]
    calc j.factorial * ((k + 1) * k.factorial)
        = (j.factorial * k.factorial) * (k + 1) := by ring
      _ ≤ (k + j).factorial * (k + 1) := Nat.mul_le_mul_right _ ih
      _ ≤ (k + j).factorial * (k + j + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (k + j + 1) * (k + j).factorial := by ring

private lemma norm_matrix_pow_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ v : ι → ℝ, ‖A *ᵥ v‖ ≤ M * ‖v‖)
    (k : ℕ) (v : ι → ℝ) : ‖(A ^ k) *ᵥ v‖ ≤ M ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
    calc ‖A *ᵥ ((A ^ k) *ᵥ v)‖ ≤ M * ‖(A ^ k) *ᵥ v‖ := hA _
      _ ≤ M * (M ^ k * ‖v‖) := mul_le_mul_of_nonneg_left ih hM
      _ = (M * M ^ k) * ‖v‖ := by ring

private lemma exists_matrix_mulVec_bound {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ι → ℝ, ‖A *ᵥ v‖ ≤ M * ‖v‖ := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    { toLinearMap := Matrix.mulVecLin A
      cont := continuous_pi fun _ ↦
        continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j) }
  exact ⟨‖L‖, norm_nonneg L, fun v ↦ L.le_opNorm v⟩

private lemma norm_phiSeries_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ℕ) (A : Matrix ι ι ℝ) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ v : ι → ℝ, ‖A *ᵥ v‖ ≤ M * ‖v‖)
    (s : ℝ) (v : ι → ℝ) :
    ‖NumericalAnalysis.phiSeries j (s • A) *ᵥ v‖ ≤
      ((j.factorial : ℝ)⁻¹) * Real.exp (|s| * M) * ‖v‖ := by
  have hs := NumericalAnalysis.matrix_phiSeries_mulVec_hasSum j (s • A) v
  let g : ℕ → ℝ := fun k ↦ ((j.factorial : ℝ)⁻¹ * ‖v‖) * ((|s| * M) ^ k / (k.factorial : ℝ))
  have hg_sum : Summable g :=
    (Real.summable_pow_div_factorial (|s| * M)).mul_left ((j.factorial : ℝ)⁻¹ * ‖v‖)
  have hle : ∀ k : ℕ, ‖(((k + j).factorial : ℚ)⁻¹) • ((s • A) ^ k *ᵥ v)‖ ≤ g k := fun k ↦ by
    have hinv_le : (((k + j).factorial : ℝ)⁻¹) ≤
        ((j.factorial : ℝ)⁻¹) * ((k.factorial : ℝ)⁻¹) := by
      have hpos : (0 : ℝ) < (j.factorial : ℝ) * (k.factorial : ℝ) := by positivity
      rw [← mul_inv, inv_le_inv₀ (by positivity) hpos]
      exact_mod_cast factorial_mul_factorial_le_add j k
    rw [← inv_natCast_smul_eq ℝ ℚ ((k + j).factorial), norm_smul,
      Real.norm_of_nonneg (by positivity), smul_pow, Matrix.smul_mulVec, norm_smul,
      Real.norm_eq_abs, abs_pow]
    calc (((k + j).factorial : ℝ)⁻¹) * (|s| ^ k * ‖(A ^ k) *ᵥ v‖)
        ≤ (((j.factorial : ℝ)⁻¹) * ((k.factorial : ℝ)⁻¹)) * (|s| ^ k * (M ^ k * ‖v‖)) :=
            mul_le_mul hinv_le
              (mul_le_mul_of_nonneg_left (norm_matrix_pow_mulVec_le A hM hA k v) (by positivity))
              (by positivity) (by positivity)
      _ = g k := by dsimp [g]; rw [mul_pow]; ring
  have hfn_sum : Summable fun k ↦ ‖(((k + j).factorial : ℚ)⁻¹) • ((s • A) ^ k *ᵥ v)‖ :=
    hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hnorm_sum := (norm_tsum_le_tsum_norm hfn_sum).trans (hfn_sum.tsum_le_tsum hle hg_sum)
  rw [hs.tsum_eq] at hnorm_sum
  refine hnorm_sum.trans_eq ?_
  dsimp [g]; rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp only [smul_eq_mul, div_eq_inv_mul]; ring

private lemma norm_flowOfLipschitz_sub_self_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖TauCeti.flowOfLipschitz F hF t x - x‖ ≤ 2 * t * Real.exp ((K : ℝ) * t) * ‖F x‖ := by
  let φ := TauCeti.flowOfLipschitz F hF
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * t * (K : ℝ))
    let n : ℕ := max 1 n₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_K : 2 * t * (K : ℝ) ≤ (n : ℝ) := hn₀.le.trans (by exact_mod_cast le_max_right 1 n₀)
    let h : ℝ := t / (n : ℝ)
    have hh_pos : 0 < h := div_pos ht_pos hn_pos
    have hK_le : h * (K : ℝ) ≤ 1 / 2 := by
      dsimp [h]; rw [div_mul_eq_mul_div, div_le_div_iff₀ hn_pos two_pos]; linarith
    let M : ℝ := 2 * ‖F x‖
    have hbound : ∀ w ∈ Metric.closedBall x (h * M), ‖F w‖ ≤ M := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hdist : ‖F w - F x‖ ≤ (K : ℝ) * ‖w - x‖ := by
        simpa [dist_eq_norm] using hF.dist_le_mul w x
      have hlip : ‖F w - F x‖ ≤ (K : ℝ) * (h * M) :=
        hdist.trans (mul_le_mul_of_nonneg_left hw K.coe_nonneg)
      have htri : ‖F w‖ ≤ ‖F w - F x‖ + ‖F x‖ :=
        (congrArg norm (sub_add_cancel (F w) (F x))).symm.trans_le (norm_add_le _ _)
      have hKM : (K : ℝ) * (h * M) ≤ ‖F x‖ := by
        calc (K : ℝ) * (h * (2 * ‖F x‖)) = 2 * (h * (K : ℝ)) * ‖F x‖ := by ring
          _ ≤ 2 * (1 / 2) * ‖F x‖ := by gcongr
          _ = ‖F x‖ := by ring
      dsimp [M]; linarith
    have hstep := NumericalAnalysis.norm_flowOfLipschitz_sub_le_of_ball hF hh_pos.le
      (by positivity : 0 ≤ M) le_rfl hbound h ⟨hh_pos.le, le_rfl⟩
    have hnh : (n : ℝ) * h = t := mul_div_cancel₀ t hn_pos.ne'
    have hsum_eq : φ t x - x =
        ∑ k ∈ Finset.range n, (φ (((k + 1 : ℕ) : ℝ) * h) x - φ ((k : ℝ) * h) x) := by
      have htel := Finset.sum_range_sub (fun k : ℕ ↦ φ ((k : ℝ) * h) x) n
      rw [Nat.cast_zero, zero_mul, show φ 0 x = x from Flow.map_zero_apply φ x, hnh] at htel
      exact htel.symm
    have hpiece : ∀ k ∈ Finset.range n,
        ‖φ (((k + 1 : ℕ) : ℝ) * h) x - φ ((k : ℝ) * h) x‖ ≤
          Real.exp ((K : ℝ) * t) * (h * M) := fun k hk ↦ by
      have hk_le : (k : ℝ) * h ≤ t :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le)
          hh_pos.le).trans_eq hnh
      rw [show φ (((k + 1 : ℕ) : ℝ) * h) x = φ ((k : ℝ) * h) (φ h x) by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Flow.map_add]]
      have hdist : ‖φ ((k : ℝ) * h) (φ h x) - φ ((k : ℝ) * h) x‖ ≤
          Real.exp ((K : ℝ) * ((k : ℝ) * h)) * ‖φ h x - x‖ := by
        have hlip := (TauCeti.lipschitzWith_flowOfLipschitz hF ((k : ℝ) * h)).dist_le_mul
          (φ h x) x
        rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)] at hlip
      exact hdist.trans (mul_le_mul
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk_le K.coe_nonneg))
        hstep (norm_nonneg _) (Real.exp_pos _).le)
    calc ‖φ t x - x‖
        ≤ ∑ k ∈ Finset.range n, ‖φ (((k + 1 : ℕ) : ℝ) * h) x - φ ((k : ℝ) * h) x‖ := by
            rw [hsum_eq]; exact norm_sum_le _ _
      _ ≤ (n : ℝ) * (Real.exp ((K : ℝ) * t) * (h * M)) :=
            (Finset.sum_le_sum hpiece).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      _ = 2 * t * Real.exp ((K : ℝ) * t) * ‖F x‖ := by
            calc (n : ℝ) * (Real.exp ((K : ℝ) * t) * (h * (2 * ‖F x‖)))
                = 2 * ((n : ℝ) * h) * Real.exp ((K : ℝ) * t) * ‖F x‖ := by ring
              _ = 2 * t * Real.exp ((K : ℝ) * t) * ‖F x‖ := by rw [hnh]

private lemma norm_flowOfLipschitz_sub_euler_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (x : E) {η₀ η : ℝ} (hη0 : 0 ≤ η) (hηη₀ : η ≤ η₀) :
    ‖TauCeti.flowOfLipschitz F hF η x - (x + η • F x)‖ ≤
      (K : ℝ) * Real.exp ((K : ℝ) * η₀) * ‖F x‖ * η ^ 2 := by
  let φ := TauCeti.flowOfLipschitz F hF
  have hcont : Continuous fun s : ℝ ↦ φ s x :=
    continuous_iff_continuousAt.mpr fun s ↦ (TauCeti.hasDerivAt_flowOfLipschitz hF x s).continuousAt
  have hint_F : IntervalIntegrable (fun s : ℝ ↦ F (φ s x)) volume 0 η :=
    (hF.continuous.comp hcont).intervalIntegrable 0 η
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ F x) volume 0 η :=
    continuous_const.intervalIntegrable 0 η
  have hφ_int : φ η x = x + ∫ s in (0 : ℝ)..η, F (φ s x) :=
    TauCeti.flowOfLipschitz_eq_add_integral hF x η
  have hint_eq : φ η x - (x + η • F x) = ∫ s in (0 : ℝ)..η, (F (φ s x) - F x) := by
    calc φ η x - (x + η • F x) = (φ η x - x) - η • F x := by abel
      _ = (∫ s in (0 : ℝ)..η, F (φ s x)) - ∫ _ in (0 : ℝ)..η, F x := by
          rw [hφ_int, add_sub_cancel_left]; simp
      _ = ∫ s in (0 : ℝ)..η, (F (φ s x) - F x) :=
          (intervalIntegral.integral_sub hint_F hint_c).symm
  have hnorm_on : ∀ s ∈ Set.Icc (0 : ℝ) η,
      ‖F (φ s x) - F x‖ ≤ (2 * (K : ℝ) * Real.exp ((K : ℝ) * η₀) * ‖F x‖) * s := fun s hs ↦ by
    have h1 : ‖F (φ s x) - F x‖ ≤ (K : ℝ) * ‖φ s x - x‖ := by
      simpa [dist_eq_norm] using hF.dist_le_mul (φ s x) x
    have h2 := norm_flowOfLipschitz_sub_self_le hF x hs.1
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hηη₀) K.coe_nonneg)
    have hs_nn := hs.1
    calc ‖F (φ s x) - F x‖
        ≤ (K : ℝ) * (2 * s * Real.exp ((K : ℝ) * s) * ‖F x‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
      _ ≤ (K : ℝ) * (2 * s * Real.exp ((K : ℝ) * η₀) * ‖F x‖) := by gcongr
      _ = (2 * (K : ℝ) * Real.exp ((K : ℝ) * η₀) * ‖F x‖) * s := by ring
  rw [hint_eq]
  calc ‖∫ s in (0 : ℝ)..η, (F (φ s x) - F x)‖
      ≤ ∫ s in (0 : ℝ)..η, ‖F (φ s x) - F x‖ := intervalIntegral.norm_integral_le_integral_norm hη0
    _ ≤ ∫ s in (0 : ℝ)..η, (2 * (K : ℝ) * Real.exp ((K : ℝ) * η₀) * ‖F x‖) * s :=
        intervalIntegral.integral_mono_on hη0 (hint_F.sub hint_c).norm
          ((continuous_const.mul continuous_id).intervalIntegrable 0 η) hnorm_on
    _ = (K : ℝ) * Real.exp ((K : ℝ) * η₀) * ‖F x‖ * η ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- Displacement bound for `emrkcExpPoint`: if `∀ v, ‖Λ y *ᵥ v‖ ≤ MΛ * ‖v‖`, then
`‖y_E - y‖ ≤ |η| * Real.exp (|η| * MΛ) * ‖Λ y *ᵥ (y - y_∞ y)‖`. -/
theorem emrkcExpPoint_sub_self_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ)) {MΛ : ℝ} (hMΛ : 0 ≤ MΛ)
    (y : ι → ℝ) (hΛ : ∀ v : ι → ℝ, ‖Λ y *ᵥ v‖ ≤ MΛ * ‖v‖) (η : ℝ) :
    ‖emrkcExpPoint Λ y_inf η y - y‖ ≤ |η| * Real.exp (|η| * MΛ) * ‖Λ y *ᵥ (y - y_inf y)‖ := by
  rw [emrkcExpPoint_eq_add_smul_phiSeries, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hphi := norm_phiSeries_mulVec_le 1 (Λ y) hMΛ hΛ η (Λ y *ᵥ (y - y_inf y))
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul] at hphi
  exact (mul_le_mul_of_nonneg_left hphi (abs_nonneg η)).trans_eq (by ring)

private lemma emrkcExpPoint_bound_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    {MΛ : ℝ} (hMΛ : 0 ≤ MΛ) (y : ι → ℝ) (hΛ : ∀ v : ι → ℝ, ‖Λ y *ᵥ v‖ ≤ MΛ * ‖v‖)
    {η₀ η : ℝ} (hη0 : 0 ≤ η) (hηη₀ : η ≤ η₀) :
    let D := Real.exp (η₀ * MΛ) * ‖Λ y *ᵥ (y - y_inf y)‖
    let yE := emrkcExpPoint Λ y_inf η y
    ‖yE - y‖ ≤ η * D ∧
      ‖fF yE + fS yE‖ ≤ ‖fF y + fS y‖ + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D) := by
  intro D yE
  have hyE_self : ‖yE - y‖ ≤ η * D := by
    have h1 := emrkcExpPoint_sub_self_le Λ y_inf hMΛ y hΛ η
    rw [abs_of_nonneg hη0] at h1
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hηη₀ hMΛ)
    exact h1.trans (by dsimp [D]; rw [mul_assoc]; gcongr)
  have hF_lip : ‖fF yE - fF y‖ ≤ (KF : ℝ) * ‖yE - y‖ := by
    simpa [dist_eq_norm] using hfF.dist_le_mul yE y
  have hS_lip : ‖fS yE - fS y‖ ≤ (KS : ℝ) * ‖yE - y‖ := by
    simpa [dist_eq_norm] using hfS.dist_le_mul yE y
  have htri1 : ‖fF yE + fS yE‖ ≤ ‖fF y + fS y‖ + ‖(fF yE - fF y) + (fS yE - fS y)‖ :=
    (show fF yE + fS yE = (fF y + fS y) + ((fF yE - fF y) + (fS yE - fS y)) by abel) ▸
      norm_add_le _ _
  have htri2 := norm_add_le (fF yE - fF y) (fS yE - fS y)
  have hmul : η * D ≤ η₀ * D := mul_le_mul_of_nonneg_right hηη₀ (by positivity)
  refine ⟨hyE_self, by nlinarith [KF.coe_nonneg, KS.coe_nonneg]⟩

/-- Quantitative $O(\eta^2)$ comparison between `emrkcExpPoint` and explicit Euler for `f_E`. -/
theorem emrkcExpPoint_sub_euler_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ)) {MΛ : ℝ} (hMΛ : 0 ≤ MΛ)
    (y : ι → ℝ) (hΛ : ∀ v : ι → ℝ, ‖Λ y *ᵥ v‖ ≤ MΛ * ‖v‖) (η : ℝ) :
    let fE := Λ y *ᵥ (y - y_inf y)
    ‖emrkcExpPoint Λ y_inf η y - (y + η • fE)‖ ≤
      (1 / 2 : ℝ) * Real.exp (|η| * MΛ) * ‖Λ y *ᵥ fE‖ * η ^ 2 := by
  intro fE
  have hrec := NumericalAnalysis.matrix_phiSeries_succ_mul 1 (η • Λ y)
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at hrec
  have hdiff : emrkcExpPoint Λ y_inf η y - (y + η • fE) =
      η ^ 2 • (NumericalAnalysis.phiSeries 2 (η • Λ y) *ᵥ (Λ y *ᵥ fE)) := by
    rw [emrkcExpPoint_eq_add_smul_phiSeries]
    calc (y + η • (NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ fE)) - (y + η • fE)
        = η • ((NumericalAnalysis.phiSeries 1 (η • Λ y) - 1) *ᵥ fE) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, smul_sub]; abel
      _ = η • ((NumericalAnalysis.phiSeries 2 (η • Λ y) * (η • Λ y)) *ᵥ fE) := by rw [← hrec]
      _ = η • (NumericalAnalysis.phiSeries 2 (η • Λ y) *ᵥ (η • (Λ y *ᵥ fE))) := by
            rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      _ = η ^ 2 • (NumericalAnalysis.phiSeries 2 (η • Λ y) *ᵥ (Λ y *ᵥ fE)) := by
            rw [Matrix.mulVec_smul, smul_smul, ← sq]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_sq]
  have hphi := norm_phiSeries_mulVec_le 2 (Λ y) hMΛ hΛ η (Λ y *ᵥ fE)
  rw [show (((2 : ℕ).factorial : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num] at hphi
  calc η ^ 2 * ‖NumericalAnalysis.phiSeries 2 (η • Λ y) *ᵥ (Λ y *ᵥ fE)‖
      ≤ η ^ 2 * ((1 / 2 : ℝ) * Real.exp (|η| * MΛ) * ‖Λ y *ᵥ fE‖) :=
          mul_le_mul_of_nonneg_left hphi (sq_nonneg η)
    _ = (1 / 2 : ℝ) * Real.exp (|η| * MΛ) * ‖Λ y *ᵥ fE‖ * η ^ 2 := by ring

/-- Existential $O(\eta^2)$ Taylor expansion `y_E = y + η f_E y + O(η²)` on `[-η₀, η₀]`. -/
theorem emrkcExpPoint_sub_euler_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    (y : ι → ℝ) (η₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Icc (-η₀) η₀,
      ‖emrkcExpPoint Λ y_inf η y - (y + η • (Λ y *ᵥ (y - y_inf y)))‖ ≤ C * η ^ 2 := by
  obtain ⟨MΛ, hMΛ, hΛ⟩ := exists_matrix_mulVec_bound (Λ y)
  refine ⟨(1 / 2 : ℝ) * Real.exp (η₀ * MΛ) * ‖Λ y *ᵥ (Λ y *ᵥ (y - y_inf y))‖,
    by positivity, fun η hη ↦ ?_⟩
  have h1 := emrkcExpPoint_sub_euler_le Λ y_inf hMΛ y hΛ η
  have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_le.mpr hη) hMΛ)
  exact h1.trans (by gcongr)

/-- First-order Taylor expansion of the split auxiliary flow `u(η)` (`eq:acc_1`):
`u(η) = y + η (f_F y + f_S y + f_E y) + O(η²)` uniformly for `η ∈ [0, η₀]`. -/
theorem emrkcAuxFlow_sub_euler_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    (y : ι → ℝ) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Icc (0 : ℝ) η₀,
      let yE := emrkcExpPoint Λ y_inf η y
      let fE := Λ y *ᵥ (y - y_inf y)
      ‖emrkcAuxFlow fF fS hfF yE η yE - (y + η • (fF y + fS y + fE))‖ ≤ C * η ^ 2 := by
  obtain ⟨MΛ, hMΛ, hΛ⟩ := exists_matrix_mulVec_bound (Λ y)
  let fE := Λ y *ᵥ (y - y_inf y)
  let D := Real.exp (η₀ * MΛ) * ‖fE‖
  let M0 := ‖fF y + fS y‖ + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D)
  let C1 := (1 / 2 : ℝ) * Real.exp (η₀ * MΛ) * ‖Λ y *ᵥ fE‖
  let C2 := (KF : ℝ) * Real.exp ((KF : ℝ) * η₀) * M0
  let C3 := ((KF : ℝ) + (KS : ℝ)) * D
  refine ⟨C1 + C2 + C3, by positivity, fun η hη ↦ ?_⟩
  let yE := emrkcExpPoint Λ y_inf η y
  obtain ⟨hyE_self, hFS_yE⟩ := emrkcExpPoint_bound_aux Λ y_inf hfF hfS hMΛ y hΛ hη.1 hη.2
  have hyE_eul : ‖yE - (y + η • fE)‖ ≤ C1 * η ^ 2 := by
    have h1 := emrkcExpPoint_sub_euler_le Λ y_inf hMΛ y hΛ η
    rw [abs_of_nonneg hη.1] at h1
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη.2 hMΛ)
    exact h1.trans (by dsimp [C1]; gcongr)
  have hu_eul : ‖emrkcAuxFlow fF fS hfF yE η yE - (yE + η • (fF yE + fS yE))‖ ≤ C2 * η ^ 2 := by
    have h1 := norm_flowOfLipschitz_sub_euler_le (lipschitzWith_add_const hfF (fS yE)) yE hη.1 hη.2
    rw [← emrkcAuxFlow_apply fF fS hfF yE (lipschitzWith_add_const hfF (fS yE)) η yE] at h1
    exact h1.trans (by dsimp [C2]; gcongr)
  have hFS_diff : ‖η • ((fF yE + fS yE) - (fF y + fS y))‖ ≤ C3 * η ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη.1]
    have hF_lip : ‖fF yE - fF y‖ ≤ (KF : ℝ) * ‖yE - y‖ := by
      simpa [dist_eq_norm] using hfF.dist_le_mul yE y
    have hS_lip : ‖fS yE - fS y‖ ≤ (KS : ℝ) * ‖yE - y‖ := by
      simpa [dist_eq_norm] using hfS.dist_le_mul yE y
    have hlip : ‖(fF yE + fS yE) - (fF y + fS y)‖ ≤ ((KF : ℝ) + (KS : ℝ)) * (η * D) := by
      have h1 := (show (fF yE + fS yE) - (fF y + fS y) =
        (fF yE - fF y) + (fS yE - fS y) by abel) ▸ norm_add_le (fF yE - fF y) (fS yE - fS y)
      nlinarith [KF.coe_nonneg, KS.coe_nonneg]
    exact (mul_le_mul_of_nonneg_left hlip hη.1).trans_eq (by dsimp [C3]; ring)
  have hdecomp : emrkcAuxFlow fF fS hfF yE η yE - (y + η • (fF y + fS y + fE)) =
      (emrkcAuxFlow fF fS hfF yE η yE - (yE + η • (fF yE + fS yE))) +
        (yE - (y + η • fE)) + η • ((fF yE + fS yE) - (fF y + fS y)) := by
    rw [smul_sub, smul_add, smul_add, smul_add]; abel
  have ht1 := hdecomp ▸ norm_add_le
    ((emrkcAuxFlow fF fS hfF yE η yE - (yE + η • (fF yE + fS yE))) + (yE - (y + η • fE)))
    (η • ((fF yE + fS yE) - (fF y + fS y)))
  have ht2 := norm_add_le
    (emrkcAuxFlow fF fS hfF yE η yE - (yE + η • (fF yE + fS yE))) (yE - (y + η • fE))
  linarith

/-- First-order `O(η)` closeness of `emrkcExactAveragedForce` to `f_F y + f_S y + f_E y`. -/
theorem emrkcExactAveragedForce_sub_rhs_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    (y : ι → ℝ) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      ‖emrkcExactAveragedForce Λ y_inf fF fS hfF η y -
        (fF y + fS y + Λ y *ᵥ (y - y_inf y))‖ ≤ C * η := by
  obtain ⟨C, hC, hbound⟩ := emrkcAuxFlow_sub_euler_isBigO Λ y_inf hfF hfS y hη₀
  refine ⟨C, hC, fun η hη ↦ ?_⟩
  rw [emrkcExactAveragedForce_of_ne_zero Λ y_inf fF fS hfF hη.1.ne']
  let yE := emrkcExpPoint Λ y_inf η y
  let rhs := fF y + fS y + Λ y *ᵥ (y - y_inf y)
  have hrew : η⁻¹ • (emrkcAuxFlow fF fS hfF yE η yE - y) - rhs =
      η⁻¹ • (emrkcAuxFlow fF fS hfF yE η yE - (y + η • rhs)) := by
    rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hη.1.ne', one_smul]; abel
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη.1)]
  calc η⁻¹ * ‖emrkcAuxFlow fF fS hfF yE η yE - (y + η • rhs)‖
      ≤ η⁻¹ * (C * η ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound η ⟨hη.1.le, hη.2⟩) (inv_pos.mpr hη.1).le
    _ = C * η := by field_simp [hη.1.ne']

/-- First-order `O(η)` closeness of `emrkcAveragedForce` (`m ≥ 1` inner RKC stages) to
`f_F y + f_S y + f_E y` (`eq:acc_tfe`). -/
theorem emrkcAveragedForce_sub_rhs_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    {eps : ℝ} (heps : 0 ≤ eps) {m : ℕ} (hm : 1 ≤ m) (t : ℝ)
    (y : ι → ℝ) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hsmall : 2 * (KF : ℝ) * η₀ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      ‖emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m t η y -
        (fF y + fS y + Λ y *ᵥ (y - y_inf y))‖ ≤ C * η := by
  obtain ⟨MΛ, hMΛ, hΛ⟩ := exists_matrix_mulVec_bound (Λ y)
  obtain ⟨C0, hC0, hbound0⟩ := emrkcExactAveragedForce_sub_rhs_isBigO Λ y_inf hfF hfS y hη₀
  let fE := Λ y *ᵥ (y - y_inf y)
  let D := Real.exp (η₀ * MΛ) * ‖fE‖
  let M0 := ‖fF y + fS y‖ + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D)
  let M := 2 * M0
  refine ⟨C0 + (3 / 2 : ℝ) * (KF : ℝ) * M, by positivity, fun η hη ↦ ?_⟩
  let yE := emrkcExpPoint Λ y_inf η y
  obtain ⟨_, hFS_yE⟩ := emrkcExpPoint_bound_aux Λ y_inf hfF hfS hMΛ y hΛ hη.1.le hη.2
  let r := η * M
  have hM_nn : 0 ≤ M := by positivity
  have hbound_ball : ∀ w ∈ Metric.closedBall yE r, ‖fF w + fS yE‖ ≤ M := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hF_dist : ‖fF w - fF yE‖ ≤ (KF : ℝ) * ‖w - yE‖ := by
      simpa [dist_eq_norm] using hfF.dist_le_mul w yE
    have hF_lip : ‖fF w - fF yE‖ ≤ (KF : ℝ) * r :=
      hF_dist.trans (mul_le_mul_of_nonneg_left hw KF.coe_nonneg)
    have htri : ‖fF w + fS yE‖ ≤ ‖fF w - fF yE‖ + ‖fF yE + fS yE‖ :=
      (show fF w + fS yE = (fF w - fF yE) + (fF yE + fS yE) by abel) ▸ norm_add_le _ _
    have hKr : (KF : ℝ) * r ≤ M0 := by
      have hη_le := hη.2; have hM0_nn : 0 ≤ M0 := by positivity
      calc (KF : ℝ) * (η * (2 * M0)) = (2 * (KF : ℝ) * η) * M0 := by ring
        _ ≤ (2 * (KF : ℝ) * η₀) * M0 := by gcongr
        _ ≤ 1 * M0 := mul_le_mul_of_nonneg_right hsmall hM0_nn
        _ = M0 := one_mul M0
    dsimp [M]; linarith
  have hloc := NumericalAnalysis.norm_localTruncationDefect_rkcStageIter_le
    (lipschitzWith_add_const hfF (fS yE)) hm heps (y := yE) (r := r) (M := M) (h := η)
    hη.1.le hM_nn le_rfl hbound_ball t
  rw [localTruncationDefect_apply] at hloc
  have hnum_sub :
      emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m t η y -
        emrkcExactAveragedForce Λ y_inf fF fS hfF η y =
      η⁻¹ • (NumericalAnalysis.rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) t yE m -
        TauCeti.flowOfLipschitz (fun u ↦ fF u + fS yE)
          (lipschitzWith_add_const hfF (fS yE)) η yE) := by
    rw [emrkcAveragedForce_of_ne_zero Λ y_inf _ _ eps m t hη.1.ne',
      emrkcExactAveragedForce_of_ne_zero Λ y_inf fF fS hfF hη.1.ne',
      emrkcAuxFlow_apply fF fS hfF _ (lipschitzWith_add_const hfF _), ← smul_sub]
    congr 1; abel
  have hnum_norm :
      ‖emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m t η y -
        emrkcExactAveragedForce Λ y_inf fF fS hfF η y‖ ≤ (3 / 2 : ℝ) * (KF : ℝ) * M * η := by
    rw [hnum_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη.1)]
    calc η⁻¹ * ‖NumericalAnalysis.rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) t yE m -
          TauCeti.flowOfLipschitz (fun u ↦ fF u + fS yE)
            (lipschitzWith_add_const hfF (fS yE)) η yE‖
        ≤ η⁻¹ * ((3 / 2 : ℝ) * (KF : ℝ) * M * η ^ 2) :=
            mul_le_mul_of_nonneg_left hloc (inv_pos.mpr hη.1).le
      _ = (3 / 2 : ℝ) * (KF : ℝ) * M * η := by field_simp [hη.1.ne']
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m t η y)
    (emrkcExactAveragedForce Λ y_inf fF fS hfF η y) (fF y + fS y + fE)
  linarith [hbound0 η hη]

end EmrkcAccuracy

/-! ### Progressive Splitting Variant (`rem:auxp_exp_progr`) -/

section ProgressiveSplitting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))

/-- Progressive auxiliary flow solving
`u' = f_F u + f_S y_E + phiSeries 1 (η • Λ y) *ᵥ (Λ y *ᵥ (y - y_∞ y))` from `u(0) = y`. -/
noncomputable def emrkcProgressiveAuxFlow (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) (η : ℝ) (y : ι → ℝ) : Flow ℝ (ι → ℝ) :=
  let yE := emrkcExpPoint Λ y_inf η y
  let phiFE := NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ (Λ y *ᵥ (y - y_inf y))
  TauCeti.flowOfLipschitz (fun u ↦ fF u + fS yE + phiFE)
    (lipschitzWith_add_const (lipschitzWith_add_const hfF _) _)

/-- Definitional characterization of `emrkcProgressiveAuxFlow` via
`TauCeti.flowOfLipschitz_congr`. -/
theorem emrkcProgressiveAuxFlow_def (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) (η : ℝ) (y : ι → ℝ) {K' : ℝ≥0}
    (hadd : LipschitzWith K' (fun u ↦ fF u + fS (emrkcExpPoint Λ y_inf η y) +
      NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ (Λ y *ᵥ (y - y_inf y)))) :
    emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y =
      TauCeti.flowOfLipschitz
        (fun u ↦ fF u + fS (emrkcExpPoint Λ y_inf η y) +
          NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ (Λ y *ᵥ (y - y_inf y)))
        hadd :=
  TauCeti.flowOfLipschitz_congr _ hadd

/-- Evaluation characterization of `emrkcProgressiveAuxFlow`. -/
theorem emrkcProgressiveAuxFlow_apply (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) (η : ℝ) (y : ι → ℝ) {K' : ℝ≥0}
    (hadd : LipschitzWith K' (fun u ↦ fF u + fS (emrkcExpPoint Λ y_inf η y) +
      NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ (Λ y *ᵥ (y - y_inf y))))
    (s : ℝ) (u₀ : ι → ℝ) :
    emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y s u₀ =
      TauCeti.flowOfLipschitz
        (fun u ↦ fF u + fS (emrkcExpPoint Λ y_inf η y) +
          NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ (Λ y *ᵥ (y - y_inf y)))
        hadd s u₀ := by
  rw [emrkcProgressiveAuxFlow_def Λ y_inf fF fS hfF η y hadd]

/-- Progressive averaged force `(u_progr(η) - y) / η` starting from `u_progr(0) = y`,
guarded to `0` at `η = 0`. -/
noncomputable def emrkcProgressiveAveragedForce (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) (η : ℝ) (y : ι → ℝ) : ι → ℝ :=
  if η = 0 then 0 else η⁻¹ • (emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y η y - y)

/-- Definitional unfolding of `emrkcProgressiveAveragedForce`. -/
theorem emrkcProgressiveAveragedForce_def (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) (η : ℝ) (y : ι → ℝ) :
    emrkcProgressiveAveragedForce Λ y_inf fF fS hfF η y =
      if η = 0 then 0
      else η⁻¹ • (emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y η y - y) := by rfl

@[simp, grind =]
theorem emrkcProgressiveAveragedForce_zero (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) (y : ι → ℝ) :
    emrkcProgressiveAveragedForce Λ y_inf fF fS hfF 0 y = 0 := by
  simp [emrkcProgressiveAveragedForce_def]

@[simp, grind =]
theorem emrkcProgressiveAveragedForce_of_ne_zero (fF fS : (ι → ℝ) → (ι → ℝ)) {K : ℝ≥0}
    (hfF : LipschitzWith K fF) {η : ℝ} (hη : η ≠ 0) (y : ι → ℝ) :
    emrkcProgressiveAveragedForce Λ y_inf fF fS hfF η y =
      η⁻¹ • (emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y η y - y) := by
  simp [emrkcProgressiveAveragedForce_def, hη]

/-- Exact integral cancellation identity between the progressive and split auxiliary endpoints. -/
theorem emrkcProgressiveAuxFlow_sub_emrkcAuxFlow_eq_integral
    {fF fS : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0} (hfF : LipschitzWith K fF) (η : ℝ) (y : ι → ℝ) :
    let yE := emrkcExpPoint Λ y_inf η y
    emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y η y - emrkcAuxFlow fF fS hfF yE η yE =
      ∫ s in (0 : ℝ)..η,
        (fF (emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y s y) -
          fF (emrkcAuxFlow fF fS hfF yE s yE)) := by
  intro yE
  let w := emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y
  let u := emrkcAuxFlow fF fS hfF yE
  let phiFE := NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ (Λ y *ᵥ (y - y_inf y))
  have hw_cont : Continuous fun s : ℝ ↦ w s y := continuous_iff_continuousAt.mpr fun s ↦ by
    change ContinuousAt (fun τ ↦ emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y τ y) s
    rw [emrkcProgressiveAuxFlow_def Λ y_inf fF fS hfF η y
      (lipschitzWith_add_const (lipschitzWith_add_const hfF _) _)]
    exact (TauCeti.hasDerivAt_flowOfLipschitz
      (lipschitzWith_add_const (lipschitzWith_add_const hfF _) _) y s).continuousAt
  have hu_cont : Continuous fun s : ℝ ↦ u s yE :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_emrkcAuxFlow fF fS hfF yE yE s).continuousAt
  have hw_int : w η y = y + ∫ s in (0 : ℝ)..η, (fF (w s y) + fS yE + phiFE) := by
    change emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y η y = _
    rw [emrkcProgressiveAuxFlow_def Λ y_inf fF fS hfF η y
      (lipschitzWith_add_const (lipschitzWith_add_const hfF _) _)]
    exact TauCeti.flowOfLipschitz_eq_add_integral
      (lipschitzWith_add_const (lipschitzWith_add_const hfF _) _) y η
  have hu_int : u η yE = yE + ∫ s in (0 : ℝ)..η, (fF (u s yE) + fS yE) :=
    emrkcAuxFlow_eq_add_integral fF fS hfF yE yE η
  have hyE_eq : yE = y + η • phiFE := emrkcExpPoint_eq_add_smul_phiSeries Λ y_inf η y
  have hint_w0 : IntervalIntegrable (fun s : ℝ ↦ fF (w s y) + fS yE) volume 0 η :=
    ((hfF.continuous.comp hw_cont).add continuous_const).intervalIntegrable 0 η
  have hint_u : IntervalIntegrable (fun s : ℝ ↦ fF (u s yE) + fS yE) volume 0 η :=
    ((hfF.continuous.comp hu_cont).add continuous_const).intervalIntegrable 0 η
  have hint_phi : IntervalIntegrable (fun _ : ℝ ↦ phiFE) volume 0 η :=
    continuous_const.intervalIntegrable 0 η
  have hphi_int : ∫ _ in (0 : ℝ)..η, phiFE = η • phiFE := by simp
  have hadd := intervalIntegral.integral_add hint_w0 hint_phi
  calc w η y - u η yE
      = (y + ((∫ s in (0 : ℝ)..η, (fF (w s y) + fS yE)) + η • phiFE)) -
          (y + η • phiFE + ∫ s in (0 : ℝ)..η, (fF (u s yE) + fS yE)) := by
          rw [hw_int, hu_int, hadd, hphi_int, hyE_eq]
    _ = (∫ s in (0 : ℝ)..η, (fF (w s y) + fS yE)) -
          ∫ s in (0 : ℝ)..η, (fF (u s yE) + fS yE) := by abel
    _ = ∫ s in (0 : ℝ)..η, ((fF (w s y) + fS yE) - (fF (u s yE) + fS yE)) :=
          (intervalIntegral.integral_sub hint_w0 hint_u).symm
    _ = ∫ s in (0 : ℝ)..η, (fF (w s y) - fF (u s yE)) :=
          intervalIntegral.integral_congr fun s _ ↦ by abel

/-- $O(\eta^2)$ agreement between the progressive and split auxiliary endpoints on `[0, η₀]`. -/
theorem emrkcProgressiveAuxFlow_sub_emrkcAuxFlow_isBigO
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    (y : ι → ℝ) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Icc (0 : ℝ) η₀,
      let yE := emrkcExpPoint Λ y_inf η y
      ‖emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y η y -
        emrkcAuxFlow fF fS hfF yE η yE‖ ≤ C * η ^ 2 := by
  obtain ⟨MΛ, hMΛ, hΛ⟩ := exists_matrix_mulVec_bound (Λ y)
  let fE := Λ y *ᵥ (y - y_inf y)
  let D := Real.exp (η₀ * MΛ) * ‖fE‖
  let Mu := ‖fF y + fS y‖ + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D)
  let Mw := ‖fF y + fS y‖ + (KS : ℝ) * (η₀ * D) + D
  let B := 2 * Real.exp ((KF : ℝ) * η₀) * Mw + 2 * Real.exp ((KF : ℝ) * η₀) * Mu + D
  refine ⟨(KF : ℝ) * B, by positivity, fun η hη ↦ ?_⟩
  let yE := emrkcExpPoint Λ y_inf η y
  let w := emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y
  let u := emrkcAuxFlow fF fS hfF yE
  obtain ⟨hyE_self, hMu⟩ := emrkcExpPoint_bound_aux Λ y_inf hfF hfS hMΛ y hΛ hη.1 hη.2
  have hphi_norm : ‖NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ fE‖ ≤ D := by
    have h1 := norm_phiSeries_mulVec_le 1 (Λ y) hMΛ hΛ η fE
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, abs_of_nonneg hη.1] at h1
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη.2 hMΛ)
    exact h1.trans (by dsimp [D]; gcongr)
  have hMw : ‖fF y + fS yE + NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ fE‖ ≤ Mw := by
    have hsp : fF y + fS yE + NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ fE =
        (fF y + fS y) + (fS yE - fS y) + NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ fE := by abel
    have hS_dist : ‖fS yE - fS y‖ ≤ (KS : ℝ) * ‖yE - y‖ := by
      simpa [dist_eq_norm] using hfS.dist_le_mul yE y
    have hS_lip : ‖fS yE - fS y‖ ≤ (KS : ℝ) * (η₀ * D) :=
      hS_dist.trans (mul_le_mul_of_nonneg_left
        (hyE_self.trans (mul_le_mul_of_nonneg_right hη.2 (by positivity))) KS.coe_nonneg)
    have ht1 := hsp ▸ norm_add_le ((fF y + fS y) + (fS yE - fS y))
      (NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ fE)
    have ht2 := norm_add_le (fF y + fS y) (fS yE - fS y)
    dsimp [Mw]; linarith
  have hMw_nn : 0 ≤ Mw := by dsimp [Mw]; positivity
  have hMu_nn : 0 ≤ Mu := by dsimp [Mu]; positivity
  have hη0 := hη.1
  have hbound_s : ∀ s ∈ Set.Icc (0 : ℝ) η, ‖fF (w s y) - fF (u s yE)‖ ≤ (KF : ℝ) * B * η :=
    fun s hs ↦ by
      have hs_nn : 0 ≤ s := hs.1
      have hws : ‖w s y - y‖ ≤ 2 * s * Real.exp ((KF : ℝ) * s) * Mw := by
        have h1 : ‖w s y - y‖ ≤ 2 * s * Real.exp ((KF : ℝ) * s) *
            ‖fF y + fS yE + NumericalAnalysis.phiSeries 1 (η • Λ y) *ᵥ fE‖ := by
          dsimp [w]
          rw [emrkcProgressiveAuxFlow_def Λ y_inf fF fS hfF η y
            (lipschitzWith_add_const (lipschitzWith_add_const hfF _) _)]
          exact norm_flowOfLipschitz_sub_self_le
            (lipschitzWith_add_const (lipschitzWith_add_const hfF _) _) y hs_nn
        exact h1.trans (mul_le_mul_of_nonneg_left hMw (by positivity))
      have hus : ‖u s yE - yE‖ ≤ 2 * s * Real.exp ((KF : ℝ) * s) * Mu := by
        have h1 : ‖u s yE - yE‖ ≤ 2 * s * Real.exp ((KF : ℝ) * s) * ‖fF yE + fS yE‖ := by
          dsimp [u]
          rw [emrkcAuxFlow_def fF fS hfF yE (lipschitzWith_add_const hfF (fS yE))]
          exact norm_flowOfLipschitz_sub_self_le (lipschitzWith_add_const hfF (fS yE)) yE hs_nn
        exact h1.trans (mul_le_mul_of_nonneg_left hMu (by positivity))
      have hexp_le := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hs.2.trans hη.2) KF.coe_nonneg)
      have hs_η := hs.2
      have hws' : 2 * s * Real.exp ((KF : ℝ) * s) * Mw ≤ 2 * η * Real.exp ((KF : ℝ) * η₀) * Mw :=
        by gcongr
      have hus' : 2 * s * Real.exp ((KF : ℝ) * s) * Mu ≤ 2 * η * Real.exp ((KF : ℝ) * η₀) * Mu :=
        by gcongr
      have hdiff_wu : w s y - u s yE = (w s y - y) - (u s yE - yE) - (yE - y) := by abel
      have ht1 := hdiff_wu ▸ norm_sub_le ((w s y - y) - (u s yE - yE)) (yE - y)
      have ht2 := norm_sub_le (w s y - y) (u s yE - yE)
      have hwu : ‖w s y - u s yE‖ ≤ B * η := by dsimp [B]; linarith
      have hlip : ‖fF (w s y) - fF (u s yE)‖ ≤ (KF : ℝ) * ‖w s y - u s yE‖ := by
        simpa [dist_eq_norm] using hfF.dist_le_mul (w s y) (u s yE)
      exact hlip.trans ((mul_le_mul_of_nonneg_left hwu KF.coe_nonneg).trans_eq (by ring))
  change ‖w η y - u η yE‖ ≤ (KF : ℝ) * B * η ^ 2
  rw [show w η y - u η yE = ∫ s in (0 : ℝ)..η, (fF (w s y) - fF (u s yE)) from
    emrkcProgressiveAuxFlow_sub_emrkcAuxFlow_eq_integral Λ y_inf hfF η y]
  have hw_cont : Continuous fun s : ℝ ↦ w s y := continuous_iff_continuousAt.mpr fun s ↦ by
    dsimp [w]
    rw [emrkcProgressiveAuxFlow_def Λ y_inf fF fS hfF η y
      (lipschitzWith_add_const (lipschitzWith_add_const hfF _) _)]
    exact (TauCeti.hasDerivAt_flowOfLipschitz
      (lipschitzWith_add_const (lipschitzWith_add_const hfF _) _) y s).continuousAt
  have hu_cont : Continuous fun s : ℝ ↦ u s yE :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_emrkcAuxFlow fF fS hfF yE yE s).continuousAt
  have hint_int : IntervalIntegrable (fun s : ℝ ↦ ‖fF (w s y) - fF (u s yE)‖) volume 0 η :=
    ((hfF.continuous.comp hw_cont).sub (hfF.continuous.comp hu_cont)).norm.intervalIntegrable 0 η
  calc ‖∫ s in (0 : ℝ)..η, (fF (w s y) - fF (u s yE))‖
      ≤ ∫ s in (0 : ℝ)..η, ‖fF (w s y) - fF (u s yE)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hη.1
    _ ≤ ∫ _ in (0 : ℝ)..η, (KF : ℝ) * B * η :=
          intervalIntegral.integral_mono_on hη.1 hint_int
            (continuous_const.intervalIntegrable 0 η) hbound_s
    _ = (KF : ℝ) * B * η ^ 2 := by simp [sq]

/-- $O(\eta)$ agreement between `emrkcProgressiveAveragedForce` and `emrkcExactAveragedForce`
(`rem:auxp_exp_progr`). -/
theorem emrkcProgressiveAveragedForce_sub_exactAveragedForce_isBigO
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    (y : ι → ℝ) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      ‖emrkcProgressiveAveragedForce Λ y_inf fF fS hfF η y -
        emrkcExactAveragedForce Λ y_inf fF fS hfF η y‖ ≤ C * η := by
  obtain ⟨C, hC, hbound⟩ := emrkcProgressiveAuxFlow_sub_emrkcAuxFlow_isBigO Λ y_inf hfF hfS y hη₀
  refine ⟨C, hC, fun η hη ↦ ?_⟩
  rw [emrkcProgressiveAveragedForce_of_ne_zero Λ y_inf fF fS hfF hη.1.ne',
    emrkcExactAveragedForce_of_ne_zero Λ y_inf fF fS hfF hη.1.ne', ← smul_sub,
    show (emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y η y - y) -
      (emrkcAuxFlow fF fS hfF (emrkcExpPoint Λ y_inf η y) η (emrkcExpPoint Λ y_inf η y) - y) =
      emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y η y -
        emrkcAuxFlow fF fS hfF (emrkcExpPoint Λ y_inf η y) η (emrkcExpPoint Λ y_inf η y) by abel,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη.1)]
  calc η⁻¹ * ‖emrkcProgressiveAuxFlow Λ y_inf fF fS hfF η y η y -
        emrkcAuxFlow fF fS hfF (emrkcExpPoint Λ y_inf η y) η (emrkcExpPoint Λ y_inf η y)‖
      ≤ η⁻¹ * (C * η ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound η ⟨hη.1.le, hη.2⟩) (inv_pos.mpr hη.1).le
    _ = C * η := by field_simp [hη.1.ne']

/-- $O(\eta)$ agreement between the progressive averaged force and `emrkcAveragedForce`
(`rem:auxp_exp_progr`). -/
theorem emrkcProgressiveAveragedForce_sub_averagedForce_isBigO
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    {eps : ℝ} (heps : 0 ≤ eps) {m : ℕ} (hm : 1 ≤ m) (t : ℝ)
    (y : ι → ℝ) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hsmall : 2 * (KF : ℝ) * η₀ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      ‖emrkcProgressiveAveragedForce Λ y_inf fF fS hfF η y -
        emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m t η y‖ ≤ C * η := by
  obtain ⟨C1, hC1, h1⟩ :=
    emrkcProgressiveAveragedForce_sub_exactAveragedForce_isBigO Λ y_inf hfF hfS y hη₀
  obtain ⟨C2, hC2, h2⟩ := emrkcExactAveragedForce_sub_rhs_isBigO Λ y_inf hfF hfS y hη₀
  obtain ⟨C3, hC3, h3⟩ := emrkcAveragedForce_sub_rhs_isBigO Λ y_inf hfF hfS heps hm t y hη₀ hsmall
  refine ⟨C1 + C2 + C3, by positivity, fun η hη ↦ ?_⟩
  have htri1 := norm_sub_le_norm_sub_add_norm_sub
    (emrkcProgressiveAveragedForce Λ y_inf fF fS hfF η y)
    (emrkcExactAveragedForce Λ y_inf fF fS hfF η y)
    (emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m t η y)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub
    (emrkcExactAveragedForce Λ y_inf fF fS hfF η y) (fF y + fS y + Λ y *ᵥ (y - y_inf y))
    (emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m t η y)
  rw [norm_sub_rev (fF y + fS y + Λ y *ᵥ (y - y_inf y))] at htri2
  linarith [h1 η hη, h2 η hη, h3 η hη]

end ProgressiveSplitting

/-! ### Baseline IMEX-RL, EXEX-RL, and Relative $L^2$ Error (`src/num_exp.tex`) -/

section BaselineIMEX

/-- Linear-implicit backward-Euler matrix `C_m • M - (Δt / χ) • A` in `algo:imexexp`. -/
noncomputable def imexRLMatrix {ι : Type*} (C_m chi dt : ℝ) (M A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  C_m • M - (dt / chi) • A

/-- Definitional unfolding of `imexRLMatrix`. -/
theorem imexRLMatrix_def {ι : Type*} (C_m chi dt : ℝ) (M A : Matrix ι ι ℝ) :
    imexRLMatrix C_m chi dt M A = C_m • M - (dt / chi) • A := by rfl

@[simp, grind =]
theorem imexRLMatrix_apply {ι : Type*} (C_m chi dt : ℝ) (M A : Matrix ι ι ℝ) (i j : ι) :
    imexRLMatrix C_m chi dt M A i j = C_m * M i j - (dt / chi) * A i j := by rfl

/-- Positive definiteness of `imexRLMatrix` whenever `M.PosDef`, `(-A).PosSemidef`,
`0 < C_m`, `0 < χ`, and `0 ≤ Δt`. -/
theorem posDef_imexRLMatrix {ι : Type*} {C_m chi dt : ℝ} {M A : Matrix ι ι ℝ}
    (hM : M.PosDef) (hA : (-A).PosSemidef) (hCm : 0 < C_m) (hchi : 0 < chi) (hdt : 0 ≤ dt) :
    (imexRLMatrix C_m chi dt M A).PosDef := by
  rw [show imexRLMatrix C_m chi dt M A = C_m • M + (dt / chi) • (-A) by
    rw [imexRLMatrix_def, smul_neg, sub_eq_add_neg]]
  exact (hM.smul hCm).add_posSemidef (hA.smul (div_nonneg hdt hchi.le))

/-- Unique solvability (`IsUnit`) of `imexRLMatrix` whenever `M.PosDef`, `(-A).PosSemidef`,
`0 < C_m`, `0 < χ`, and `0 ≤ Δt`. -/
theorem isUnit_imexRLMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C_m chi dt : ℝ} {M A : Matrix ι ι ℝ}
    (hM : M.PosDef) (hA : (-A).PosSemidef) (hCm : 0 < C_m) (hchi : 0 < chi) (hdt : 0 ≤ dt) :
    IsUnit (imexRLMatrix C_m chi dt M A) :=
  (posDef_imexRLMatrix hM hA hCm hchi hdt).isUnit

/-- Positive semidefiniteness of a symmetric nonnegative Galerkin stiffness matrix. -/
private theorem posSemidef_galerkinStiffness {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : ι → V}
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    (hnonneg : ∀ w ∈ Submodule.span ℝ (Set.range Φ), 0 ≤ a w w) :
    (Matrix.galerkinStiffness a Φ).PosSemidef := by
  cases nonempty_fintype ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_galerkinStiffness_of_span hsym)) fun c ↦ ?_
  rw [star_trivial, Matrix.dotProduct_mulVec_galerkinStiffness]
  exact hnonneg _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Unique solvability (`IsUnit`) of `imexRLMatrix` when `-A = Matrix.galerkinStiffness a Φ`. -/
theorem isUnit_imexRLMatrix_galerkin {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] {C_m chi dt : ℝ} {M : Matrix ι ι ℝ}
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : ι → V} (hM : M.PosDef)
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    (hnonneg : ∀ w ∈ Submodule.span ℝ (Set.range Φ), 0 ≤ a w w)
    (hCm : 0 < C_m) (hchi : 0 < chi) (hdt : 0 ≤ dt) :
    IsUnit (imexRLMatrix C_m chi dt M (-Matrix.galerkinStiffness a Φ)) :=
  isUnit_imexRLMatrix hM (by rw [neg_neg]; exact posSemidef_galerkinStiffness hsym hnonneg)
    hCm hchi hdt

section RLSteps

variable {ι ιE ιS : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιE] [DecidableEq ιE]

/-- One time step of the baseline IMEX-RL method (`algo:imexexp`). -/
noncomputable def imexRLStep (C_m chi : ℝ) (M A : Matrix ι ι ℝ)
    (Λ_E : (ι → ℝ) → Matrix ιE ιE ℝ) (z_inf : (ι → ℝ) → (ιE → ℝ))
    (g_S : (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ιS → ℝ))
    (I_stim : ℝ → ι → ℝ) (I_ion : ℝ → (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ι → ℝ))
    (t dt : ℝ) (V_n : ι → ℝ) (z_En : ιE → ℝ) (z_Sn : ιS → ℝ) :
    (ι → ℝ) × (ιE → ℝ) × (ιS → ℝ) :=
  let z_En1 := z_En + (NormedSpace.exp (dt • Λ_E V_n) - 1) *ᵥ (z_En - z_inf V_n)
  let z_Sn1 := z_Sn + dt • g_S V_n z_En1 z_Sn
  let rhs := C_m • (M *ᵥ V_n) + dt • (M *ᵥ (I_stim t - I_ion t V_n z_En1 z_Sn1))
  ((imexRLMatrix C_m chi dt M A)⁻¹ *ᵥ rhs, z_En1, z_Sn1)

/-- Definitional unfolding of `imexRLStep`. -/
theorem imexRLStep_def (C_m chi : ℝ) (M A : Matrix ι ι ℝ)
    (Λ_E : (ι → ℝ) → Matrix ιE ιE ℝ) (z_inf : (ι → ℝ) → (ιE → ℝ))
    (g_S : (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ιS → ℝ))
    (I_stim : ℝ → ι → ℝ) (I_ion : ℝ → (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ι → ℝ))
    (t dt : ℝ) (V_n : ι → ℝ) (z_En : ιE → ℝ) (z_Sn : ιS → ℝ) :
    imexRLStep C_m chi M A Λ_E z_inf g_S I_stim I_ion t dt V_n z_En z_Sn =
      let z_En1 := z_En + (NormedSpace.exp (dt • Λ_E V_n) - 1) *ᵥ (z_En - z_inf V_n)
      let z_Sn1 := z_Sn + dt • g_S V_n z_En1 z_Sn
      let rhs := C_m • (M *ᵥ V_n) + dt • (M *ᵥ (I_stim t - I_ion t V_n z_En1 z_Sn1))
      ((imexRLMatrix C_m chi dt M A)⁻¹ *ᵥ rhs, z_En1, z_Sn1) := by rfl

/-- The voltage component of `imexRLStep` solves the linear-implicit system (`algo:imexexp`). -/
theorem imexRLStep_solves_linear_system {C_m chi dt : ℝ} {M A : Matrix ι ι ℝ}
    (hM : M.PosDef) (hA : (-A).PosSemidef) (hCm : 0 < C_m) (hchi : 0 < chi) (hdt : 0 ≤ dt)
    (Λ_E : (ι → ℝ) → Matrix ιE ιE ℝ) (z_inf : (ι → ℝ) → (ιE → ℝ))
    (g_S : (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ιS → ℝ))
    (I_stim : ℝ → ι → ℝ) (I_ion : ℝ → (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ι → ℝ))
    (t : ℝ) (V_n : ι → ℝ) (z_En : ιE → ℝ) (z_Sn : ιS → ℝ) :
    let step := imexRLStep C_m chi M A Λ_E z_inf g_S I_stim I_ion t dt V_n z_En z_Sn
    imexRLMatrix C_m chi dt M A *ᵥ step.1 =
      C_m • (M *ᵥ V_n) + dt • (M *ᵥ (I_stim t - I_ion t V_n step.2.1 step.2.2)) := by
  have hu := isUnit_imexRLMatrix hM hA hCm hchi hdt
  rw [imexRLStep_def]; dsimp only
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mulVec]

/-- Uniqueness of the voltage solution `V_{n+1}` in `imexRLStep`. -/
theorem imexRLStep_unique_voltage {C_m chi dt : ℝ} {M A : Matrix ι ι ℝ}
    (hM : M.PosDef) (hA : (-A).PosSemidef) (hCm : 0 < C_m) (hchi : 0 < chi) (hdt : 0 ≤ dt)
    (Λ_E : (ι → ℝ) → Matrix ιE ιE ℝ) (z_inf : (ι → ℝ) → (ιE → ℝ))
    (g_S : (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ιS → ℝ))
    (I_stim : ℝ → ι → ℝ) (I_ion : ℝ → (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ι → ℝ))
    (t : ℝ) (V_n V' : ι → ℝ) (z_En : ιE → ℝ) (z_Sn : ιS → ℝ)
    (hsol : let step := imexRLStep C_m chi M A Λ_E z_inf g_S I_stim I_ion t dt V_n z_En z_Sn
      imexRLMatrix C_m chi dt M A *ᵥ V' =
        C_m • (M *ᵥ V_n) + dt • (M *ᵥ (I_stim t - I_ion t V_n step.2.1 step.2.2))) :
    V' = (imexRLStep C_m chi M A Λ_E z_inf g_S I_stim I_ion t dt V_n z_En z_Sn).1 :=
  Matrix.mulVec_injective_of_isUnit (isUnit_imexRLMatrix hM hA hCm hchi hdt)
    (hsol.trans (imexRLStep_solves_linear_system hM hA hCm hchi hdt
      Λ_E z_inf g_S I_stim I_ion t V_n z_En z_Sn).symm)

/-- At `Δt = 0`, `imexRLStep` returns `(V_n, z_En, z_Sn)` when `M.PosDef` and `0 < C_m`. -/
theorem imexRLStep_zero_dt {C_m chi : ℝ} {M A : Matrix ι ι ℝ} (hM : M.PosDef) (hCm : 0 < C_m)
    (Λ_E : (ι → ℝ) → Matrix ιE ιE ℝ) (z_inf : (ι → ℝ) → (ιE → ℝ))
    (g_S : (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ιS → ℝ))
    (I_stim : ℝ → ι → ℝ) (I_ion : ℝ → (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ι → ℝ))
    (t : ℝ) (V_n : ι → ℝ) (z_En : ιE → ℝ) (z_Sn : ιS → ℝ) :
    imexRLStep C_m chi M A Λ_E z_inf g_S I_stim I_ion t 0 V_n z_En z_Sn =
      (V_n, z_En, z_Sn) := by
  have hu : IsUnit (C_m • M) := (hM.smul hCm).isUnit
  rw [imexRLStep_def]
  simp only [zero_smul, NormedSpace.exp_zero, sub_self, Matrix.zero_mulVec, add_zero, zero_div,
    imexRLMatrix_def, sub_zero]
  congr 1
  rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]

/-- One time step of the fully explicit EXEX-RL reference integrator (`src/num_exp.tex:79`). -/
noncomputable def exexRLStep (C_m chi : ℝ) (M A : Matrix ι ι ℝ)
    (Λ_E : (ι → ℝ) → Matrix ιE ιE ℝ) (z_inf : (ι → ℝ) → (ιE → ℝ))
    (g_S : (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ιS → ℝ))
    (I_stim : ℝ → ι → ℝ) (I_ion : ℝ → (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ι → ℝ))
    (t dt : ℝ) (V_n : ι → ℝ) (z_En : ιE → ℝ) (z_Sn : ιS → ℝ) :
    (ι → ℝ) × (ιE → ℝ) × (ιS → ℝ) :=
  let z_En1 := z_En + (NormedSpace.exp (dt • Λ_E V_n) - 1) *ᵥ (z_En - z_inf V_n)
  let z_Sn1 := z_Sn + dt • g_S V_n z_En1 z_Sn
  let rhs := C_m • (M *ᵥ V_n) + (dt / chi) • (A *ᵥ V_n) +
    dt • (M *ᵥ (I_stim t - I_ion t V_n z_En1 z_Sn1))
  ((C_m • M)⁻¹ *ᵥ rhs, z_En1, z_Sn1)

/-- Definitional unfolding of `exexRLStep`. -/
theorem exexRLStep_def (C_m chi : ℝ) (M A : Matrix ι ι ℝ)
    (Λ_E : (ι → ℝ) → Matrix ιE ιE ℝ) (z_inf : (ι → ℝ) → (ιE → ℝ))
    (g_S : (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ιS → ℝ))
    (I_stim : ℝ → ι → ℝ) (I_ion : ℝ → (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ι → ℝ))
    (t dt : ℝ) (V_n : ι → ℝ) (z_En : ιE → ℝ) (z_Sn : ιS → ℝ) :
    exexRLStep C_m chi M A Λ_E z_inf g_S I_stim I_ion t dt V_n z_En z_Sn =
      let z_En1 := z_En + (NormedSpace.exp (dt • Λ_E V_n) - 1) *ᵥ (z_En - z_inf V_n)
      let z_Sn1 := z_Sn + dt • g_S V_n z_En1 z_Sn
      let rhs := C_m • (M *ᵥ V_n) + (dt / chi) • (A *ᵥ V_n) +
        dt • (M *ᵥ (I_stim t - I_ion t V_n z_En1 z_Sn1))
      ((C_m • M)⁻¹ *ᵥ rhs, z_En1, z_Sn1) := by rfl

/-- The gating components `(z_E, z_S)` updated by `exexRLStep` coincide with `imexRLStep`. -/
theorem exexRLStep_snd_eq_imexRLStep (C_m chi : ℝ) (M A : Matrix ι ι ℝ)
    (Λ_E : (ι → ℝ) → Matrix ιE ιE ℝ) (z_inf : (ι → ℝ) → (ιE → ℝ))
    (g_S : (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ιS → ℝ))
    (I_stim : ℝ → ι → ℝ) (I_ion : ℝ → (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ι → ℝ))
    (t dt : ℝ) (V_n : ι → ℝ) (z_En : ιE → ℝ) (z_Sn : ιS → ℝ) :
    (exexRLStep C_m chi M A Λ_E z_inf g_S I_stim I_ion t dt V_n z_En z_Sn).2 =
      (imexRLStep C_m chi M A Λ_E z_inf g_S I_stim I_ion t dt V_n z_En z_Sn).2 := by rfl

/-- The voltage component of `exexRLStep` solves the explicit mass-matrix system. -/
theorem exexRLStep_solves_explicit_system {C_m chi : ℝ} {M A : Matrix ι ι ℝ}
    (hM : M.PosDef) (hCm : 0 < C_m)
    (Λ_E : (ι → ℝ) → Matrix ιE ιE ℝ) (z_inf : (ι → ℝ) → (ιE → ℝ))
    (g_S : (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ιS → ℝ))
    (I_stim : ℝ → ι → ℝ) (I_ion : ℝ → (ι → ℝ) → (ιE → ℝ) → (ιS → ℝ) → (ι → ℝ))
    (t dt : ℝ) (V_n : ι → ℝ) (z_En : ιE → ℝ) (z_Sn : ιS → ℝ) :
    let step := exexRLStep C_m chi M A Λ_E z_inf g_S I_stim I_ion t dt V_n z_En z_Sn
    (C_m • M) *ᵥ step.1 =
      C_m • (M *ᵥ V_n) + (dt / chi) • (A *ᵥ V_n) +
        dt • (M *ᵥ (I_stim t - I_ion t V_n step.2.1 step.2.2)) := by
  have hu : IsUnit (C_m • M) := (hM.smul hCm).isUnit
  rw [exexRLStep_def]; dsimp only
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mulVec]

end RLSteps

/-- Relative $L^2$ error `‖V_ref - V_num‖_m / ‖V_ref‖_m` measured in `Matrix.lumpedMassNorm m`,
guarded to `0` when `Matrix.lumpedMassNorm m vRef = 0` (`src/num_exp.tex:77`). -/
noncomputable def relL2Error {ι : Type*} [Fintype ι] (m vRef vNum : ι → ℝ) : ℝ :=
  if Matrix.lumpedMassNorm m vRef = 0 then 0
  else Matrix.lumpedMassNorm m (vRef - vNum) / Matrix.lumpedMassNorm m vRef

/-- Definitional unfolding of `relL2Error`. -/
theorem relL2Error_def {ι : Type*} [Fintype ι] (m vRef vNum : ι → ℝ) :
    relL2Error m vRef vNum =
      if Matrix.lumpedMassNorm m vRef = 0 then 0
      else Matrix.lumpedMassNorm m (vRef - vNum) / Matrix.lumpedMassNorm m vRef := by rfl

@[simp, grind =]
theorem relL2Error_zero_ref {ι : Type*} [Fintype ι] (m vNum : ι → ℝ) :
    relL2Error m 0 vNum = 0 := by simp [relL2Error_def]

/-- Guarded value of `relL2Error` when `Matrix.lumpedMassNorm m vRef = 0`. -/
theorem relL2Error_of_norm_eq_zero {ι : Type*} [Fintype ι] {m vRef : ι → ℝ}
    (h : Matrix.lumpedMassNorm m vRef = 0) (vNum : ι → ℝ) :
    relL2Error m vRef vNum = 0 := by simp [relL2Error_def, h]

@[simp, grind =]
theorem relL2Error_of_norm_ne_zero {ι : Type*} [Fintype ι] {m vRef : ι → ℝ}
    (h : Matrix.lumpedMassNorm m vRef ≠ 0) (vNum : ι → ℝ) :
    relL2Error m vRef vNum =
      Matrix.lumpedMassNorm m (vRef - vNum) / Matrix.lumpedMassNorm m vRef := by
  simp [relL2Error_def, h]

@[simp, grind =]
theorem relL2Error_self {ι : Type*} [Fintype ι] (m v : ι → ℝ) : relL2Error m v v = 0 := by
  by_cases h : Matrix.lumpedMassNorm m v = 0
  · exact relL2Error_of_norm_eq_zero h v
  · simp [h]

/-- Nonnegativity of `relL2Error`. -/
theorem relL2Error_nonneg {ι : Type*} [Fintype ι] (m vRef vNum : ι → ℝ) :
    0 ≤ relL2Error m vRef vNum := by
  by_cases h : Matrix.lumpedMassNorm m vRef = 0
  · rw [relL2Error_of_norm_eq_zero h]
  · rw [relL2Error_of_norm_ne_zero h]
    exact div_nonneg (Matrix.lumpedMassNorm_nonneg _ _) (Matrix.lumpedMassNorm_nonneg _ _)

/-- For strictly positive lumped masses and `vRef ≠ 0`, `relL2Error m vRef vNum = 0 ↔ vNum = vRef`.
-/
theorem relL2Error_eq_zero_iff {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {vRef : ι → ℝ} (hv : vRef ≠ 0) (vNum : ι → ℝ) :
    relL2Error m vRef vNum = 0 ↔ vNum = vRef := by
  have hpos : 0 < Matrix.lumpedMassNorm m vRef := (Matrix.lumpedMassNorm_pos_iff hm).mpr hv
  rw [relL2Error_of_norm_ne_zero hpos.ne', div_eq_zero_iff, or_iff_left hpos.ne',
    Matrix.lumpedMassNorm_eq_zero_iff hm, sub_eq_zero, eq_comm]

/-- Consistency between `u ⬝ᵥ (diagonal m *ᵥ u)` and `Matrix.lumpedMassNorm m u ^ 2`. -/
theorem dotProduct_mulVec_diagonal_eq_lumpedMassNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (u : ι → ℝ) :
    dotProduct u (Matrix.diagonal m *ᵥ u) = Matrix.lumpedMassNorm m u ^ 2 := by
  rw [Matrix.lumpedMassNorm_sq hm, Matrix.lumpedMassInner_def]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end BaselineIMEX

/-! ### Non-Vacuity Witness on a Coupled Two-Node Monodomain System -/

section Witness

/-- Non-vacuity and separation witness on `Fin 2`: exhibits a strictly positive diagonal lumped
mass matrix `M`, coupled stiffness `A = -twoNodeLaplacian`, monodomain constants `(C_m, χ)`, and
Lipschitz `f_F, f_S`, verifying `IsUnit (imexRLMatrix C_m chi dt M A)`, distinct IMEX-RL and
EXEX-RL updates, and strictly positive `relL2Error`. -/
theorem exists_emrkc_splitting_and_imex_witness :
    ∃ (m : Fin 2 → ℝ) (M A : Matrix (Fin 2) (Fin 2) ℝ) (C_m chi dt : ℝ)
      (Λ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (y_inf : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (fF fS : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (KF KS : ℝ≥0),
      (∀ i, 0 < m i) ∧ M = Matrix.diagonal m ∧ M.PosDef ∧ (-A).PosSemidef ∧
        0 < C_m ∧ 0 < chi ∧ 0 < dt ∧ LipschitzWith KF fF ∧ LipschitzWith KS fS ∧
        IsUnit (imexRLMatrix C_m chi dt M A) ∧
        (let V_n : Fin 2 → ℝ := ![1, 0]
         let V_imex := (imexRLStep C_m chi M A (fun v ↦ Λ v) y_inf
           (fun _ _ _ ↦ (0 : Fin 1 → ℝ)) (fun _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
           0 dt V_n (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ)).1
         let V_exex := (exexRLStep C_m chi M A (fun v ↦ Λ v) y_inf
           (fun _ _ _ ↦ (0 : Fin 1 → ℝ)) (fun _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
           0 dt V_n (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ)).1
         V_imex ≠ V_exex ∧ 0 < relL2Error m V_exex V_imex) := by
  let m : Fin 2 → ℝ := ![1, 2]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal m
  let A : Matrix (Fin 2) (Fin 2) ℝ := -Matrix.twoNodeLaplacian
  let C_m : ℝ := 1 / 100
  let chi : ℝ := 140
  let dt : ℝ := 1 / 10
  let Λ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-2, -3]
  let y_inf : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1 / 2, 1 / 2]
  let fF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ A *ᵥ u
  let fS : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ ![u 1, u 0]
  have hm : ∀ i : Fin 2, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hM : M.PosDef := Matrix.PosDef.diagonal hm
  have hA : (-A).PosSemidef := by
    rw [show -A = Matrix.twoNodeLaplacian from neg_neg _]; exact Matrix.posSemidef_twoNodeLaplacian
  have hCm : 0 < C_m := by norm_num [C_m]
  have hchi : 0 < chi := by norm_num [chi]
  have hdt : 0 < dt := by norm_num [dt]
  have hfF : LipschitzWith 2 fF := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_pi_le_iff (by norm_num)]
    intro i
    rw [Real.dist_eq, show fF u i - fF v i = (A *ᵥ (u - v)) i by simp [fF, Matrix.mulVec_sub]]
    have hd0 : |u 0 - v 0| ≤ dist u v := by simpa [Real.dist_eq] using dist_le_pi_dist u v 0
    have hd1 : |u 1 - v 1| ≤ dist u v := by simpa [Real.dist_eq] using dist_le_pi_dist u v 1
    fin_cases i
    · simp only [A, Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.twoNodeLaplacian_apply,
        Pi.sub_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, ↓reduceIte, zero_ne_one,
        one_mul, neg_mul, neg_sub, Finset.sum_neg_distrib, neg_add_rev, NNReal.coe_ofNat]
      calc |u 1 - v 1 + (v 0 - u 0)| ≤ |u 1 - v 1| + |v 0 - u 0| := abs_add_le _ _
        _ ≤ ((2 : ℝ≥0) : ℝ) * dist u v := by
            rw [show v 0 - u 0 = -(u 0 - v 0) by ring, abs_neg]; norm_num; linarith
    · simp only [A, Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.twoNodeLaplacian_apply,
        Pi.sub_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_one, ↓reduceIte, one_ne_zero,
        one_mul, neg_mul, neg_sub, Finset.sum_neg_distrib, neg_add_rev, NNReal.coe_ofNat]
      calc |v 1 - u 1 + (u 0 - v 0)| ≤ |v 1 - u 1| + |u 0 - v 0| := abs_add_le _ _
        _ ≤ ((2 : ℝ≥0) : ℝ) * dist u v := by
            rw [show v 1 - u 1 = -(u 1 - v 1) by ring, abs_neg]; norm_num; linarith
  have hfS : LipschitzWith 1 fS := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_pi_le_iff (by norm_num)]
    intro i; fin_cases i <;> simpa [fS] using dist_le_pi_dist u v _
  have hunit := isUnit_imexRLMatrix hM hA hCm hchi hdt.le
  let V_n : Fin 2 → ℝ := ![1, 0]
  let V_imex := (imexRLStep C_m chi M A (fun v ↦ Λ v) y_inf
    (fun _ _ _ ↦ (0 : Fin 1 → ℝ)) (fun _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    0 dt V_n (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ)).1
  let V_exex := (exexRLStep C_m chi M A (fun v ↦ Λ v) y_inf
    (fun _ _ _ ↦ (0 : Fin 1 → ℝ)) (fun _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    0 dt V_n (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ)).1
  have hsys_exex := exexRLStep_solves_explicit_system (chi := chi) (A := A) hM hCm
    (fun v ↦ Λ v) y_inf (fun _ _ _ ↦ (0 : Fin 1 → ℝ)) (fun _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    0 dt V_n (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ)
  have hsys_imex := imexRLStep_solves_linear_system hM hA hCm hchi hdt.le
    (fun v ↦ Λ v) y_inf (fun _ _ _ ↦ (0 : Fin 1 → ℝ)) (fun _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    0 V_n (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ)
  simp only [sub_self, Matrix.mulVec_zero, smul_zero, add_zero] at hsys_exex hsys_imex
  have hEx0 : V_exex 0 = 1 - dt / (chi * C_m) := by
    have h0 := congrFun hsys_exex 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, M, Matrix.mulVec_diagonal, A,
      Matrix.neg_mulVec, Pi.neg_apply, V_n] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.twoNodeLaplacian_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, m] at h0
    norm_num [C_m, chi, dt] at h0 ⊢; linarith
  have hEx1 : V_exex 1 = dt / (2 * chi * C_m) := by
    have h1 := congrFun hsys_exex 1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, M, Matrix.mulVec_diagonal, A,
      Matrix.neg_mulVec, Pi.neg_apply, V_n] at h1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.twoNodeLaplacian_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, m] at h1
    norm_num [C_m, chi, dt] at h1 ⊢; linarith
  have hVex_ne : V_exex ≠ 0 := fun h0 ↦ by
    have h0' := congrFun h0 0; rw [hEx0] at h0'; norm_num [C_m, chi, dt] at h0'
  have hdiff : V_imex ≠ V_exex := fun heq ↦ by
    have hsys_exex' : C_m • (M *ᵥ V_exex) = C_m • (M *ᵥ V_n) + (dt / chi) • (A *ᵥ V_n) := by
      simpa only [Matrix.smul_mulVec] using hsys_exex
    change imexRLMatrix C_m chi dt M A *ᵥ V_imex = C_m • (M *ᵥ V_n) at hsys_imex
    rw [heq, imexRLMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hsys_exex'] at hsys_imex
    have hA0 := congrFun hsys_imex 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, Matrix.mulVec_diagonal,
      A, Matrix.neg_mulVec, Pi.neg_apply, V_n] at hA0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.twoNodeLaplacian_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, m] at hA0
    rw [hEx0, hEx1] at hA0; norm_num [C_m, chi, dt] at hA0
  have herr_pos : 0 < relL2Error m V_exex V_imex :=
    lt_of_le_of_ne (relL2Error_nonneg _ _ _) fun h0 ↦
      hdiff ((relL2Error_eq_zero_iff hm hVex_ne V_imex).mp h0.symm)
  exact ⟨m, M, A, C_m, chi, dt, Λ, y_inf, fF, fS, 2, 1,
    hm, rfl, hM, hA, hCm, hchi, hdt, hfF, hfS, hunit, hdiff, herr_pos⟩

end Witness

end Papers.arxiv_2401_01745
