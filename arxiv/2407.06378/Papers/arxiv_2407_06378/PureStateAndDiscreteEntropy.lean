module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gough, Nina H. Amini, "An Exact
   Formula for Quantum Entropy Production along Quantum Trajectories", arXiv:2407.06378 (v1),
   https://arxiv.org/abs/2407.06378. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import Papers.arxiv_2407_06378.PaychaEntropySeries
public import Papers.arxiv_2407_06378.TrajectoryEntropy

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.LinearAlgebra.Matrix.Pauli
import TauCeti.Probability.BrownianMotion.QuadraticVariation

/-!
# Pure-State Stochastic Schrödinger Equation and Discrete Conditional Entropy Expansion

Formalization of Section 1.1 (`main.tex`, ll. 164–173) and Section 4.2 (`main.tex`, ll. 620–674)
of John E. Gough and Nina H. Amini, *An Exact Formula for Quantum Entropy Production along Quantum
Trajectories* (`arXiv:2407.06378v1`):

- **Pure-state SSE (Section 1.1, `main.tex`, ll. 164–173)**:
  `heisenbergGKLS_single_eq_commutator`, `pureStateDensity` (linked to `CStarMatrix.pureState`),
  `vonNeumannEntropy_pureStateDensity`, `sseSignal`, `sseDriftVec`, `sseDiffVec`,
  `IsPureStateSSE`, pushforward to the $\eta = 1$ homodyne SME via the bilinear Itô product rule
  (`isFiniteDimItoProcess_pureStateDensity_of_sse` and
  `isFiniteDimItoProcess_pureStateDensity_of_sse_continuous`), and the stochastic `Fin 2` witness
  `exists_nontrivial_stochastic_pureStateSSE`.
- **Discrete second-order conditional expansion (Section 4.2, `main.tex`, ll. 620–674)**:
  `exists_abs_vonNeumannEntropy_condStepState_homodyne_sub_le` and its repaired Paycha-series
  corollaries (`exists_abs_vonNeumannEntropy_condStepState_homodyne_antidiag_sub_le` and
  `exists_abs_vonNeumannEntropy_condStepState_homodyne_tsum_sub_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder NNReal ENNReal Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2407_06378

/-! ### Section 1.1: Pure-State Stochastic Schrödinger Equation and SME Pushforward -/

section PureStateSSE

/-- Single-channel Heisenberg GKLS commutator representation (`main.tex`, l. 165):
$\mathcal{L}(X) = -i[X, H] + \frac{1}{2}[L^\ast, X] L + \frac{1}{2} L^\ast [X, L]$. -/
theorem heisenbergGKLS_single_eq_commutator {s : Type*} [Fintype s]
    (H L X : Matrix s s ℂ) :
    heisenbergGKLS H (fun _ : Unit ↦ L) X =
      (-Complex.I) • (X * H - H * X) +
        (1 / 2 : ℂ) • ((Lᴴ * X - X * Lᴴ) * L) +
        (1 / 2 : ℂ) • (Lᴴ * (X * L - L * X)) := by
  rw [heisenbergGKLS_eq_commutator_sum, Fintype.sum_unique, add_assoc]

/-- Pure-state density matrix $|\psi\rangle\langle\psi| = \psi\,\psi^\ast$ corresponding to
`CStarMatrix.pureState ψ`. -/
def pureStateDensity {s : Type*} (ψ : s → ℂ) : Matrix s s ℂ :=
  CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ)

theorem pureStateDensity_def {s : Type*} (ψ : s → ℂ) :
    pureStateDensity ψ = CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ) := by rfl

@[simp, grind =] theorem pureStateDensity_apply {s : Type*} (ψ : s → ℂ) (i j : s) :
    pureStateDensity ψ i j = ψ i * star (ψ j) := by rfl

theorem pureStateDensity_eq_vecMulVec {s : Type*} (ψ : s → ℂ) :
    pureStateDensity ψ = Matrix.vecMulVec ψ (star ψ) := by
  ext i j; simp [Matrix.vecMulVec_apply]

theorem ofMatrix_pureStateDensity {s : Type*} (ψ : s → ℂ) :
    CStarMatrix.ofMatrix (pureStateDensity ψ) = CStarMatrix.pureState ψ := by
  simp [pureStateDensity_def]

theorem isHermitian_pureStateDensity {s : Type*} (ψ : s → ℂ) :
    (pureStateDensity ψ).IsHermitian := by
  ext i j; simp [mul_comm]

theorem posSemidef_pureStateDensity {s : Type*} [Finite s] (ψ : s → ℂ) :
    (pureStateDensity ψ).PosSemidef := by
  rw [pureStateDensity_eq_vecMulVec]
  exact Matrix.posSemidef_vecMulVec_self_star ψ

theorem trace_pureStateDensity {s : Type*} [Fintype s] (ψ : s → ℂ) :
    (pureStateDensity ψ).trace = ∑ i : s, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, pureStateDensity_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.mul_conj, ← map_pow]; rfl

theorem isDensityMatrix_pureStateDensity {s : Type*} [Fintype s] {ψ : s → ℂ}
    (hψ : ∑ i : s, ‖ψ i‖ ^ 2 = 1) : (pureStateDensity ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_pureStateDensity ψ, by
    rw [trace_pureStateDensity]; exact_mod_cast hψ⟩

/-- The von Neumann entropy of any normalized pure state $|\psi\rangle\langle\psi|$ vanishes
(`main.tex`, l. 172). -/
@[simp, grind =] theorem vonNeumannEntropy_pureStateDensity {s : Type*} [Fintype s] [DecidableEq s]
    {ψ : s → ℂ} (hψ : ∑ i : s, ‖ψ i‖ ^ 2 = 1) :
    (pureStateDensity ψ).vonNeumannEntropy = 0 := by
  let W : Matrix s Unit ℂ := Matrix.of fun i _ ↦ ψ i
  have hW : Wᴴ * W = 1 := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply,
      Matrix.one_apply, ↓reduceIte]
    calc ∑ k : s, star (ψ k) * ψ k = ∑ k : s, ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_comm, RCLike.star_def, RCLike.mul_conj, ← map_pow]; rfl
      _ = 1 := by exact_mod_cast hψ
  have hconj : W * (1 : Matrix Unit Unit ℂ) * Wᴴ = pureStateDensity ψ := by
    ext i j; simp [W, pureStateDensity_apply, Matrix.mul_apply]
  rw [← hconj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW,
    Matrix.vonNeumannEntropy_one]

/-- Pure-state homodyne signal expectation
$\lambda_\psi = \mathrm{Re}\,\langle \psi, (L + L^\ast)\psi\rangle$. -/
def sseSignal {s : Type*} [Fintype s] (L : Matrix s s ℂ) (ψ : s → ℂ) : ℝ :=
  RCLike.re (star ψ ⬝ᵥ (L + Lᴴ) *ᵥ ψ)

theorem sseSignal_def {s : Type*} [Fintype s] (L : Matrix s s ℂ) (ψ : s → ℂ) :
    sseSignal L ψ = RCLike.re (star ψ ⬝ᵥ (L + Lᴴ) *ᵥ ψ) := by rfl

theorem sseSignal_eq_homodyneSignal {s : Type*} [Fintype s] (L : Matrix s s ℂ) (ψ : s → ℂ) :
    sseSignal L ψ = homodyneSignal L (pureStateDensity ψ) := by
  rw [sseSignal_def, homodyneSignal_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    pureStateDensity_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pure-state stochastic Schrödinger equation drift vector (`main.tex`, l. 169):
$-\bigl(i H + \frac{1}{2}(L^\ast L - \lambda_\psi L +
\frac{1}{4}\lambda_\psi^2 I)\bigr)|\psi\rangle$. -/
def sseDriftVec {s : Type*} [Fintype s] [DecidableEq s]
    (H L : Matrix s s ℂ) (ψ : s → ℂ) : s → ℂ :=
  -(Complex.I • H + (1 / 2 : ℂ) • (Lᴴ * L - (sseSignal L ψ : ℂ) • L +
      (((1 / 4 : ℝ) * (sseSignal L ψ) ^ 2 : ℝ) : ℂ) • (1 : Matrix s s ℂ))) *ᵥ ψ

theorem sseDriftVec_def {s : Type*} [Fintype s] [DecidableEq s]
    (H L : Matrix s s ℂ) (ψ : s → ℂ) :
    sseDriftVec H L ψ =
      -(Complex.I • H + (1 / 2 : ℂ) • (Lᴴ * L - (sseSignal L ψ : ℂ) • L +
        (((1 / 4 : ℝ) * (sseSignal L ψ) ^ 2 : ℝ) : ℂ) • (1 : Matrix s s ℂ))) *ᵥ ψ := by
  rfl

/-- Pure-state stochastic Schrödinger equation diffusion vector (`main.tex`, l. 170):
$\bigl(L - \frac{1}{2}\lambda_\psi I\bigr)|\psi\rangle$. -/
def sseDiffVec {s : Type*} [Fintype s] [DecidableEq s]
    (L : Matrix s s ℂ) (ψ : s → ℂ) : s → ℂ :=
  (L - (((1 / 2 : ℝ) * sseSignal L ψ : ℝ) : ℂ) • (1 : Matrix s s ℂ)) *ᵥ ψ

theorem sseDiffVec_def {s : Type*} [Fintype s] [DecidableEq s]
    (L : Matrix s s ℂ) (ψ : s → ℂ) :
    sseDiffVec L ψ =
      (L - (((1 / 2 : ℝ) * sseSignal L ψ : ℝ) : ℂ) • (1 : Matrix s s ℂ)) *ᵥ ψ := by
  rfl

/-- Pure-state homodyne stochastic Schrödinger equation (`main.tex`, ll. 169–170) for unit-norm
state vectors $|\psi_t\rangle$. -/
structure IsPureStateSSE {s Ω : Type*} [Fintype s] [DecidableEq s]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (H L : Matrix s s ℂ)
    (ψ₀ : Ω → s → ℂ) (ψ : ℝ≥0 → Ω → s → ℂ) : Prop where
  hH : H.IsHermitian
  ito : ProbabilityTheory.IsFiniteDimItoProcess hW ψ₀
    (fun t ω ↦ sseDriftVec H L (ψ t ω)) (fun t ω ↦ sseDiffVec L (ψ t ω)) ψ
  unit_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∑ i : s, ‖ψ t ω i‖ ^ 2 = 1

@[simp, grind =] theorem isPureStateSSE_iff {s Ω : Type*} [Fintype s] [DecidableEq s]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {H L : Matrix s s ℂ}
    {ψ₀ : Ω → s → ℂ} {ψ : ℝ≥0 → Ω → s → ℂ} :
    IsPureStateSSE hW H L ψ₀ ψ ↔
      H.IsHermitian ∧
      ProbabilityTheory.IsFiniteDimItoProcess hW ψ₀
        (fun t ω ↦ sseDriftVec H L (ψ t ω)) (fun t ω ↦ sseDiffVec L (ψ t ω)) ψ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∑ i : s, ‖ψ t ω i‖ ^ 2 = 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

private def pureStateBilinCLM (s : Type*) [Fintype s] :
    (s → ℂ) →L[ℝ] ((s → ℂ) →L[ℝ] Matrix s s ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ Matrix.of fun i j ↦ u i * star (v j)
          map_add' := fun v₁ v₂ ↦ by ext i j; simp [mul_add]
          map_smul' := fun r v ↦ by ext i j; simp [Complex.real_smul]; ring }
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by ext i j; simp [add_mul]
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun v ↦ by
        ext i j; simp [Complex.real_smul]; ring }

private lemma pureStateBilinCLM_apply {s : Type*} [Fintype s] (u v : s → ℂ) (i j : s) :
    pureStateBilinCLM s u v i j = u i * star (v j) := by rfl

private lemma pureStateBilinCLM_self {s : Type*} [Fintype s] (ψ : s → ℂ) :
    pureStateBilinCLM s ψ ψ = pureStateDensity ψ := by
  ext i j; simp [pureStateBilinCLM_apply]

private lemma pureStateBilinCLM_mulVec_left {s : Type*} [Fintype s]
    (A : Matrix s s ℂ) (u v : s → ℂ) :
    pureStateBilinCLM s (A *ᵥ u) v = A * pureStateBilinCLM s u v := by
  ext i j
  simp only [pureStateBilinCLM_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma pureStateBilinCLM_mulVec_right {s : Type*} [Fintype s]
    (u v : s → ℂ) (A : Matrix s s ℂ) :
    pureStateBilinCLM s u (A *ᵥ v) = pureStateBilinCLM s u v * Aᴴ := by
  ext i j
  simp only [pureStateBilinCLM_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum, star_sum, star_mul']
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma pureStateBilinCLM_sse_drift {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (L : Matrix s s ℂ) (ψ : s → ℂ) :
    pureStateBilinCLM s (sseDriftVec H L ψ) ψ + pureStateBilinCLM s ψ (sseDriftVec H L ψ) +
        pureStateBilinCLM s (sseDiffVec L ψ) (sseDiffVec L ψ) =
      singleGKLS H L (pureStateDensity ψ) := by
  set lam : ℝ := sseSignal L ψ
  set A : Matrix s s ℂ :=
    -(Complex.I • H + (1 / 2 : ℂ) • (Lᴴ * L - (lam : ℂ) • L +
      (((1 / 4 : ℝ) * lam ^ 2 : ℝ) : ℂ) • (1 : Matrix s s ℂ)))
  set B : Matrix s s ℂ := L - (((1 / 2 : ℝ) * lam : ℝ) : ℂ) • (1 : Matrix s s ℂ)
  have hA_adj : Aᴴ =
      Complex.I • H - (1 / 2 : ℂ) • (Lᴴ * L - (lam : ℂ) • Lᴴ +
        (((1 / 4 : ℝ) * lam ^ 2 : ℝ) : ℂ) • (1 : Matrix s s ℂ)) := by
    simp only [A, Matrix.conjTranspose_neg, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, hH.eq, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal,
      map_div₀, map_one, map_ofNat]
    ext i j; simp; ring
  have hB_adj : Bᴴ = Lᴴ - (((1 / 2 : ℝ) * lam : ℝ) : ℂ) • (1 : Matrix s s ℂ) := by
    simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, Complex.conj_ofReal]
  have hdrift_eq : sseDriftVec H L ψ = A *ᵥ ψ := rfl
  have hdiff_eq : sseDiffVec L ψ = B *ᵥ ψ := rfl
  rw [hdrift_eq, hdiff_eq, pureStateBilinCLM_mulVec_left, pureStateBilinCLM_mulVec_right,
    pureStateBilinCLM_mulVec_left, pureStateBilinCLM_mulVec_right, pureStateBilinCLM_self,
    singleGKLS_apply]
  set ρ := pureStateDensity ψ
  simp only [A, B, hA_adj, hB_adj]
  ext i j
  simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Matrix.mul_assoc]
  ring

private lemma pureStateBilinCLM_sse_diff {s : Type*} [Fintype s] [DecidableEq s]
    (L : Matrix s s ℂ) (ψ : s → ℂ) :
    pureStateBilinCLM s (sseDiffVec L ψ) ψ + pureStateBilinCLM s ψ (sseDiffVec L ψ) =
      innovationDiffOp 1 L (pureStateDensity ψ) := by
  set lam : ℝ := sseSignal L ψ
  set B : Matrix s s ℂ := L - (((1 / 2 : ℝ) * lam : ℝ) : ℂ) • (1 : Matrix s s ℂ)
  have hB_adj : Bᴴ = Lᴴ - (((1 / 2 : ℝ) * lam : ℝ) : ℂ) • (1 : Matrix s s ℂ) := by
    simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, Complex.conj_ofReal]
  have hdiff_eq : sseDiffVec L ψ = B *ᵥ ψ := rfl
  rw [hdiff_eq, pureStateBilinCLM_mulVec_left, pureStateBilinCLM_mulVec_right,
    pureStateBilinCLM_self, innovationDiffOp_def, Real.sqrt_one, Complex.ofReal_one, one_smul,
    ← sseSignal_eq_homodyneSignal L ψ]
  set ρ := pureStateDensity ψ
  simp only [B, hB_adj]
  ext i j
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Along any pure-state SSE solution, $|\psi_t\rangle\langle\psi_t|$ is `P`-a.s. a density
matrix with vanishing von Neumann entropy (`main.tex`, l. 172). -/
theorem ae_forall_isDensityMatrix_and_vonNeumannEntropy_eq_zero_of_sse
    {s Ω : Type*} [Fintype s] [DecidableEq s]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {H L : Matrix s s ℂ}
    {ψ₀ : Ω → s → ℂ} {ψ : ℝ≥0 → Ω → s → ℂ}
    (hSSE : IsPureStateSSE hW H L ψ₀ ψ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (pureStateDensity (ψ t ω)).IsDensityMatrix ∧
      (pureStateDensity (ψ t ω)).vonNeumannEntropy = 0 :=
  hSSE.unit_ae.mono fun _ hω t ↦
    ⟨isDensityMatrix_pureStateDensity (hω t), vonNeumannEntropy_pureStateDensity (hω t)⟩

/-- General Itô-product pushforward of `IsPureStateSSE` (`predictableLeftSample` form via
`IsFiniteDimItoProcess.bilin_leftSample`): $\hat{\rho}_t = |\psi_t\rangle\langle\psi_t|$ satisfies
the $\eta = 1$ homodyne SME drift `singleGKLS H L`. -/
theorem isFiniteDimItoProcess_pureStateDensity_of_sse
    {s Ω : Type*} [Fintype s] [DecidableEq s]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H L : Matrix s s ℂ} {ψ₀ : Ω → s → ℂ} {ψ : ℝ≥0 → Ω → s → ℂ}
    (hSSE : IsPureStateSSE hW H L ψ₀ ψ) :
    ProbabilityTheory.IsFiniteDimItoProcess hW (fun ω ↦ pureStateDensity (ψ₀ ω))
      (fun t ω ↦ singleGKLS H L (pureStateDensity (ψ t ω)))
      (fun t ω ↦
        Matrix.vecMulVec (sseDiffVec L (ψ t ω))
          (star (ProbabilityTheory.predictableLeftSample ψ t ω)) +
        Matrix.vecMulVec (ProbabilityTheory.predictableLeftSample ψ t ω)
          (star (sseDiffVec L (ψ t ω))))
      (fun t ω ↦ pureStateDensity (ψ t ω)) := by
  have hbil := hSSE.ito.bilin_leftSample hW_cont hSSE.ito (pureStateBilinCLM s)
  have hvec (u v : s → ℂ) : pureStateBilinCLM s u v = Matrix.vecMulVec u (star v) := by
    ext i j; simp [pureStateBilinCLM_apply, Matrix.vecMulVec_apply]
  have hdrift : (fun t ω ↦
      pureStateBilinCLM s (sseDriftVec H L (ψ t ω)) (ψ t ω) +
      pureStateBilinCLM s (ψ t ω) (sseDriftVec H L (ψ t ω)) +
      pureStateBilinCLM s (sseDiffVec L (ψ t ω)) (sseDiffVec L (ψ t ω))) =
      fun t ω ↦ singleGKLS H L (pureStateDensity (ψ t ω)) :=
    funext₂ fun t ω ↦ pureStateBilinCLM_sse_drift hSSE.hH L (ψ t ω)
  have h0 : (fun ω ↦ pureStateBilinCLM s (ψ₀ ω) (ψ₀ ω)) = fun ω ↦ pureStateDensity (ψ₀ ω) :=
    funext fun ω ↦ pureStateBilinCLM_self (ψ₀ ω)
  have hX : (fun t ω ↦ pureStateBilinCLM s (ψ t ω) (ψ t ω)) =
      fun t ω ↦ pureStateDensity (ψ t ω) :=
    funext₂ fun t ω ↦ pureStateBilinCLM_self (ψ t ω)
  simp_rw [h0, hX, hdrift, hvec] at hbil
  exact hbil

/-- Continuous-path pushforward of `IsPureStateSSE` (`main.tex`, ll. 167–170): whenever all paths
$t \mapsto \psi_t(\omega)$ are continuous, $\hat{\rho}_t = |\psi_t\rangle\langle\psi_t|$ solves
the $\eta = 1$ homodyne SME SDE with exact drift `singleGKLS H L` and exact diffusion
`innovationDiffOp 1 L`. -/
theorem isFiniteDimItoProcess_pureStateDensity_of_sse_continuous
    {s Ω : Type*} [Fintype s] [DecidableEq s]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H L : Matrix s s ℂ} {ψ₀ : Ω → s → ℂ} {ψ : ℝ≥0 → Ω → s → ℂ}
    (hSSE : IsPureStateSSE hW H L ψ₀ ψ)
    (hcψ : ∀ ω, Continuous (fun t ↦ ψ t ω)) :
    ProbabilityTheory.IsFiniteDimItoProcess hW (fun ω ↦ pureStateDensity (ψ₀ ω))
      (fun t ω ↦ singleGKLS H L (pureStateDensity (ψ t ω)))
      (fun t ω ↦ innovationDiffOp 1 L (pureStateDensity (ψ t ω)))
      (fun t ω ↦ pureStateDensity (ψ t ω)) := by
  have hpred : ∀ ℓ : (s → ℂ) →L[ℝ] ℝ, IsStronglyPredictable ℱ (fun t ω ↦ ℓ (ψ t ω)) :=
    fun ℓ ↦ StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (hSSE.ito.adapted_linear ℓ t).stronglyMeasurable)
      fun ω ↦ ℓ.continuous.comp (hcψ ω)
  have hbil := hSSE.ito.bilin hW_cont hSSE.ito hpred hpred (pureStateBilinCLM s)
  have hdrift : (fun t ω ↦
      pureStateBilinCLM s (sseDriftVec H L (ψ t ω)) (ψ t ω) +
      pureStateBilinCLM s (ψ t ω) (sseDriftVec H L (ψ t ω)) +
      pureStateBilinCLM s (sseDiffVec L (ψ t ω)) (sseDiffVec L (ψ t ω))) =
      fun t ω ↦ singleGKLS H L (pureStateDensity (ψ t ω)) :=
    funext₂ fun t ω ↦ pureStateBilinCLM_sse_drift hSSE.hH L (ψ t ω)
  have hdiff : (fun t ω ↦
      pureStateBilinCLM s (sseDiffVec L (ψ t ω)) (ψ t ω) +
      pureStateBilinCLM s (ψ t ω) (sseDiffVec L (ψ t ω))) =
      fun t ω ↦ innovationDiffOp 1 L (pureStateDensity (ψ t ω)) :=
    funext₂ fun t ω ↦ pureStateBilinCLM_sse_diff L (ψ t ω)
  have h0 : (fun ω ↦ pureStateBilinCLM s (ψ₀ ω) (ψ₀ ω)) = fun ω ↦ pureStateDensity (ψ₀ ω) :=
    funext fun ω ↦ pureStateBilinCLM_self (ψ₀ ω)
  have hX : (fun t ω ↦ pureStateBilinCLM s (ψ t ω) (ψ t ω)) =
      fun t ω ↦ pureStateDensity (ψ t ω) :=
    funext₂ fun t ω ↦ pureStateBilinCLM_self (ψ t ω)
  rwa [h0, hX, hdrift, hdiff] at hbil

private lemma pos_measure_gaussian_Ioo_pure {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1) (Set.Ioo a b) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioo]
  refine setLIntegral_pos_iff (measurable_gaussianPDFReal 0 1).ennreal_ofReal |>.mpr ?_
  have hsub : Set.Ioo a b ⊆
      (Function.support fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) ∩ Set.Ioo a b :=
    fun x hx ↦ ⟨ne_of_gt (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 x one_ne_zero)), hx⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

/-- **Genuine non-trivial stochastic `IsPureStateSSE` witness**: with $H = 0$, $L = i\sigma_x$,
$\psi_0 = |1\rangle$, and $\psi_t(\omega) = \cos(W_t(\omega))|1\rangle +
i\sin(W_t(\omega))|0\rangle$, `IsPureStateSSE` holds, $[L, |\psi_0\rangle\langle\psi_0|] \neq 0$,
the pushforward $|\psi_t\rangle\langle\psi_t|$ solves the $\eta = 1$ homodyne SME with vanishing
von Neumann entropy everywhere, and $P(\{\omega \mid |\psi_1\rangle\langle\psi_1| \neq
|\psi_0\rangle\langle\psi_0|\}) > 0$. -/
theorem exists_nontrivial_stochastic_pureStateSSE :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P)
      (H L : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ : Fin 2 → ℂ) (ψ : ℝ≥0 → Ω → Fin 2 → ℂ),
      IsPureStateSSE hW H L (fun _ ↦ ψ₀) ψ ∧
      (∀ ω, Continuous (fun t ↦ ψ t ω)) ∧
      (¬ Commute L (pureStateDensity ψ₀)) ∧
      ProbabilityTheory.IsFiniteDimItoProcess hW (fun _ ↦ pureStateDensity ψ₀)
        (fun t ω ↦ singleGKLS H L (pureStateDensity (ψ t ω)))
        (fun t ω ↦ innovationDiffOp 1 L (pureStateDensity (ψ t ω)))
        (fun t ω ↦ pureStateDensity (ψ t ω)) ∧
      (∀ t ω, (pureStateDensity (ψ t ω)).IsDensityMatrix ∧
        (pureStateDensity (ψ t ω)).vonNeumannEntropy = 0) ∧
      0 < P {ω | pureStateDensity (ψ 1 ω) ≠ pureStateDensity ψ₀} := by
  have hm := fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let P := stdWienerInfinitePi
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW : ∀ ω, Continuous (fun t ↦ gluedWienerProcess t ω) := continuous_gluedWienerProcess
  have hcW_ae : ∀ᵐ ω ∂P, Continuous (fun t ↦ gluedWienerProcess t ω) := .of_forall hcW
  let sx : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
  have hsx_herm : sx.IsHermitian := TauCeti.isHermitian_pauli ![1, 0, 0]
  have hsx2 : sx * sx = 1 := by
    simpa [sx, dotProduct, Fin.sum_univ_three] using TauCeti.pauli_mul_self ![1, 0, 0]
  let H : Matrix (Fin 2) (Fin 2) ℂ := 0
  let L : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • sx
  let ψ₀ : Fin 2 → ℂ := ![1, 0]
  let v : ℝ → (Fin 2 → ℂ) := fun θ ↦
    (Real.cos θ : ℂ) • ![1, 0] + (Complex.I * Real.sin θ : ℂ) • ![0, 1]
  let ψ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → (Fin 2 → ℂ) :=
    fun t ω ↦ v (gluedWienerProcess t ω)
  have hL_adj : Lᴴ = -L := by
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_I, hsx_herm.eq, neg_smul]
  have hLL : Lᴴ * L = 1 := by
    rw [hL_adj, Matrix.neg_mul, smul_mul_smul_comm, hsx2]; simp
  have hlam (θ : ℝ) : sseSignal L (v θ) = 0 := by
    rw [sseSignal_def, hL_adj, add_neg_cancel, Matrix.zero_mulVec, dotProduct_zero, map_zero]
  have hv_unit (θ : ℝ) : ∑ i : Fin 2, ‖v θ i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    have h0 : ‖v θ 0‖ ^ 2 = Real.cos θ ^ 2 := by
      dsimp only [v]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        mul_one, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : ‖v θ 1‖ ^ 2 = Real.sin θ ^ 2 := by
      dsimp only [v]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h0, h1, Real.cos_sq_add_sin_sq]
  have hv_deriv1 (θ : ℝ) : HasDerivAt v (sseDiffVec L (v θ)) θ := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) (-(Real.sin θ : ℂ)) θ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)).congr_deriv
        (by simp)
    have h2 : HasDerivAt (fun u : ℝ ↦ Complex.I * (Real.sin u : ℂ))
        (Complex.I * (Real.cos θ : ℂ)) θ :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)).const_mul
        Complex.I).congr_deriv (by simp)
    refine ((h1.smul_const (![1, 0] : Fin 2 → ℂ)).add (h2.smul_const ![0, 1])).congr_deriv ?_
    rw [sseDiffVec_def, hlam θ, mul_zero, Complex.ofReal_zero, zero_smul, sub_zero]
    ext i; fin_cases i
    · dsimp only [v, L, sx]
      norm_num [TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring_nf; simp [Complex.I_sq]
    · dsimp only [v, L, sx]
      norm_num [TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv_deriv2 (θ : ℝ) :
      HasDerivAt (fun u ↦ sseDiffVec L (v u)) ((2 : ℝ) • sseDriftVec H L (v θ)) θ := by
    have hdiff_eq (u : ℝ) : sseDiffVec L (v u) =
        (-(Real.sin u : ℂ) : ℂ) • ![1, 0] + (Complex.I * (Real.cos u : ℂ)) • ![0, 1] := by
      rw [sseDiffVec_def, hlam u, mul_zero, Complex.ofReal_zero, zero_smul, sub_zero]
      ext i; fin_cases i
      · dsimp only [v, L, sx]
        norm_num [TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring_nf; simp [Complex.I_sq]
      · dsimp only [v, L, sx]
        norm_num [TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : HasDerivAt (fun u : ℝ ↦ -(Real.sin u : ℂ)) (-(Real.cos θ : ℂ)) θ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)).neg.congr_deriv
        (by simp)
    have h2 : HasDerivAt (fun u : ℝ ↦ Complex.I * (Real.cos u : ℂ))
        (Complex.I * -(Real.sin θ : ℂ)) θ :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)).const_mul
        Complex.I).congr_deriv (by simp)
    refine (((h1.smul_const (![1, 0] : Fin 2 → ℂ)).add
      (h2.smul_const ![0, 1])).congr_of_eventuallyEq
      (.of_forall fun u ↦ by simpa only [Pi.add_apply] using hdiff_eq u)).congr_deriv ?_
    rw [sseDriftVec_def, hlam θ, show H = 0 from rfl, smul_zero, zero_add, hLL]
    ext i; fin_cases i
    · dsimp only [v]
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.real_smul]; ring
    · dsimp only [v]
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.real_smul]; ring
  have hv_c2 : ContDiff ℝ 2 v :=
    ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.of_le le_top)).smul contDiff_const).add
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_sin.of_le le_top))).smul contDiff_const)
  have hcψ : ∀ ω, Continuous (fun t ↦ ψ t ω) := fun ω ↦ hv_c2.continuous.comp (hcW ω)
  have hv0 : v 0 = ψ₀ := by ext i; fin_cases i <;> simp [v, ψ₀]
  have h0_bi : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hW_brown : ProbabilityTheory.IsBrownianItoProcess hW 0 0 1 gluedWienerProcess :=
    isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero, h0_bi, h1_bi,
      fun t ↦ (hW.adapted t).stronglyMeasurable, hcW_ae, fun t ↦ by
        filter_upwards [(hW.itoIntegral_one_indist hcW_ae).ae_eq_eval t] with ω hI1
        have hI1' : hW.itoIntegral 1 t ω = gluedWienerProcess t ω := hI1
        simp [hI1']⟩
  have hW_fd : ProbabilityTheory.IsFiniteDimItoProcess hW 0 0 1 gluedWienerProcess :=
    hW_brown.isFiniteDimItoProcess hcW_ae
  have h_ito : ProbabilityTheory.IsFiniteDimItoProcess hW (fun _ ↦ ψ₀)
      (fun t ω ↦ sseDriftVec H L (ψ t ω)) (fun t ω ↦ sseDiffVec L (ψ t ω)) ψ := by
    refine ⟨hcW_ae.mono fun ω hc ↦ hv_c2.continuous.comp hc,
      .of_forall fun ω ↦ by simp [ψ, gluedWienerProcess_zero, hv0],
      fun ℓ t ↦ (ℓ.continuous.comp hv_c2.continuous).measurable.comp (hW.adapted t),
      fun ℓ ↦ .of_forall fun ω t ↦ ?_,
      fun ℓ ↦ ?_, fun ℓ t ↦ ?_⟩
    · refine Continuous.integrableOn_Ioc ?_
      have hdrift_cont : Continuous (fun θ : ℝ ↦ sseDriftVec H L (v θ)) := by
        have heq : (fun θ : ℝ ↦ sseDriftVec H L (v θ)) = fun θ ↦ (-(1 / 2 : ℂ)) • v θ := by
          ext θ i
          rw [sseDriftVec_def, hlam θ, show H = 0 from rfl, smul_zero, zero_add, hLL]
          fin_cases i
          · dsimp only [v]; norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · dsimp only [v]; norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [heq]; exact (continuous_const (y := (-(1 / 2 : ℂ)))).smul hv_c2.continuous
      exact ℓ.continuous.comp (hdrift_cont.comp (hcW ω))
    · have hcomp := hW_fd.comp_contDiff hcW_ae (ℓ.contDiff.comp hv_c2)
      have hdiff_eq : (fun (s : ℝ≥0) ω' ↦ fderiv ℝ (ℓ ∘ v)
          (ProbabilityTheory.predictableLeftSample gluedWienerProcess s ω')
            ((1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω')) =
          fun s ω' ↦ ℓ (sseDiffVec L (ψ s ω')) := by
        ext s ω'
        rw [ProbabilityTheory.predictableLeftSample_eq_of_continuous (hcW ω') s,
          (ℓ.hasFDerivAt.comp (gluedWienerProcess s ω')
            (hv_deriv1 (gluedWienerProcess s ω')).hasFDerivAt).fderiv]
        simp; rfl
      simpa only [ContinuousLinearMap.id_apply, hdiff_eq] using
        hcomp.diff_locallyBrownianIntegrable (ContinuousLinearMap.id ℝ ℝ)
    · have hito := (hW_fd.ito_formula_contDiff hcW_ae (ℓ.contDiff.comp hv_c2)).mono fun ω hω ↦ hω t
      have hdiff_eq : (fun (s : ℝ≥0) ω' ↦ fderiv ℝ (ℓ ∘ v)
          (ProbabilityTheory.predictableLeftSample gluedWienerProcess s ω')
            ((1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω')) =
          fun s ω' ↦ ℓ (sseDiffVec L (ψ s ω')) := by
        ext s ω'
        rw [ProbabilityTheory.predictableLeftSample_eq_of_continuous (hcW ω') s,
          (ℓ.hasFDerivAt.comp (gluedWienerProcess s ω')
            (hv_deriv1 (gluedWienerProcess s ω')).hasFDerivAt).fderiv]
        simp; rfl
      have hdrift_eq (s : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
          fderiv ℝ (ℓ ∘ v) (gluedWienerProcess s ω) ((0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω) +
            (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (ℓ ∘ v)) (gluedWienerProcess s ω)
              ((1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω)
              ((1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω) =
            ℓ (sseDriftVec H L (ψ s ω)) := by
        simp only [Pi.zero_apply, Pi.one_apply, map_zero, zero_add]
        have hdf1_eq : fderiv ℝ (ℓ ∘ v) = fun θ ↦
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ℓ (sseDiffVec L (v θ))) := by
          ext θ
          have h1 : HasDerivAt (ℓ ∘ v) (ℓ (sseDiffVec L (v θ))) θ :=
            ℓ.hasFDerivAt.comp_hasDerivAt θ (hv_deriv1 θ)
          rw [h1.hasFDerivAt.fderiv]; simp
        have hd2_eq : fderiv ℝ (fderiv ℝ (ℓ ∘ v)) (gluedWienerProcess s ω) 1 1 =
            ℓ ((2 : ℝ) • sseDriftVec H L (v (gluedWienerProcess s ω))) := by
          have h2 : HasDerivAt (fun u ↦ ℓ (sseDiffVec L (v u)))
              (ℓ ((2 : ℝ) • sseDriftVec H L (v (gluedWienerProcess s ω))))
              (gluedWienerProcess s ω) :=
            ℓ.hasFDerivAt.comp_hasDerivAt _ (hv_deriv2 _)
          have hclm : HasDerivAt (fun u ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (ℓ (sseDiffVec L (v u))))
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
                (ℓ ((2 : ℝ) • sseDriftVec H L (v (gluedWienerProcess s ω)))))
              (gluedWienerProcess s ω) :=
            (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).hasFDerivAt.comp_hasDerivAt _ h2
          rw [hdf1_eq, hclm.hasFDerivAt.fderiv]; simp
        rw [hd2_eq, ℓ.map_smul, smul_eq_mul, ← mul_assoc]; norm_num [ψ]
      filter_upwards [hito] with ω hω
      simp only [Function.comp_apply, Pi.zero_apply, hv0, hdiff_eq] at hω
      refine hω.trans (congrArg (fun x ↦ ℓ ψ₀ + x +
        hW.localItoIntegral (fun s ω' ↦ ℓ (sseDiffVec L (ψ s ω'))) t ω)
        (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hdrift_eq s ω))
  have hSSE : IsPureStateSSE hW H L (fun _ ↦ ψ₀) ψ :=
    ⟨Matrix.isHermitian_zero, h_ito, .of_forall fun ω t ↦ hv_unit (gluedWienerProcess t ω)⟩
  have hnot_comm : ¬ Commute L (pureStateDensity ψ₀) := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h.eq
    norm_num [L, sx, ψ₀, pureStateDensity_apply, TauCeti.pauli_apply, Matrix.mul_apply,
      Fin.sum_univ_two] at h01
  have hSME_ito := isFiniteDimItoProcess_pureStateDensity_of_sse_continuous hcW_ae hSSE hcψ
  have hdm_ent : ∀ t ω, (pureStateDensity (ψ t ω)).IsDensityMatrix ∧
      (pureStateDensity (ψ t ω)).vonNeumannEntropy = 0 := fun t ω ↦
    ⟨isDensityMatrix_pureStateDensity (hv_unit (gluedWienerProcess t ω)),
      vonNeumannEntropy_pureStateDensity (hv_unit (gluedWienerProcess t ω))⟩
  have hpos_meas : 0 < P {ω | pureStateDensity (ψ 1 ω) ≠ pureStateDensity ψ₀} := by
    have hlaw := hW.toIsPreBrownianReal.hasLaw_sub_of_le (zero_le_one : (0 : ℝ≥0) ≤ 1)
    have hW1_eq : (gluedWienerProcess 1 - gluedWienerProcess 0) = gluedWienerProcess 1 := by
      ext ω; simp [gluedWienerProcess_zero]
    rw [hW1_eq, tsub_zero] at hlaw
    have hmap : P ((gluedWienerProcess 1) ⁻¹' Set.Ioo 0 Real.pi) =
        (gaussianReal 0 1) (Set.Ioo 0 Real.pi) := by
      calc P ((gluedWienerProcess 1) ⁻¹' Set.Ioo 0 Real.pi)
          = (Measure.map (gluedWienerProcess 1) P) (Set.Ioo 0 Real.pi) :=
              (Measure.map_apply (μ := P) ((hW.adapted 1).mono (ℱ.le 1) le_rfl)
                measurableSet_Ioo).symm
        _ = (gaussianReal 0 1) (Set.Ioo 0 Real.pi) := by rw [hlaw.map_eq]
    have hsub : (gluedWienerProcess 1) ⁻¹' Set.Ioo 0 Real.pi ⊆
        {ω | pureStateDensity (ψ 1 ω) ≠ pureStateDensity ψ₀} := by
      intro ω hω heq
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
      have hsin_pos : 0 < Real.sin (gluedWienerProcess 1 ω) :=
        Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
      have hv00 : pureStateDensity (ψ 1 ω) 0 0 =
          ((Real.cos (gluedWienerProcess 1 ω) ^ 2 : ℝ) : ℂ) := by
        simp only [pureStateDensity_apply, ψ, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, mul_one, mul_zero, add_zero, RCLike.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← sq]
      have h00_re := congrArg Complex.re (hv00 ▸ h00)
      simp only [pureStateDensity_apply, ψ₀, Matrix.cons_val_zero, star_one, mul_one,
        Complex.ofReal_re, Complex.one_re] at h00_re
      nlinarith [sq_pos_of_pos hsin_pos, Real.cos_sq_add_sin_sq (gluedWienerProcess 1 ω)]
    exact (pos_measure_gaussian_Ioo_pure Real.pi_pos).trans_le (hmap ▸ measure_mono hsub)
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, P, inferInstance, ℱ, gluedWienerProcess, hW,
    H, L, ψ₀, ψ, hSSE, hcψ, hnot_comm, hSME_ito, hdm_ent, hpos_meas⟩

end PureStateSSE

/-! ### Section 4.2: Discrete Second-Order Conditional Entropy Expansion -/

section DiscreteSecondOrder

private lemma norm_taylor2_remainder_le {s : Type*} [Fintype s] [DecidableEq s]
    {ρ ε : Matrix s s ℂ} {r₀ η : ℝ} (_hr₀ : 0 < r₀)
    (hball : Metric.closedBall ρ r₀ ⊆ posDefHermSet) (hε_norm : ‖ε‖ ≤ r₀)
    (hhess : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (vonNeumannEntropyHerm (s := s))) (ρ + (u : ℂ) • ε) -
        fderiv ℝ (fderiv ℝ (vonNeumannEntropyHerm (s := s))) ρ‖ ≤ η) :
    |vonNeumannEntropyHerm (ρ + ε) - vonNeumannEntropyHerm ρ -
        fderiv ℝ vonNeumannEntropyHerm ρ ε -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ vonNeumannEntropyHerm) ρ ε ε| ≤
      η * ‖ε‖ ^ 2 := by
  let F := vonNeumannEntropyHerm (s := s)
  have hdf_c1 : ContDiffOn ℝ 1 (fderiv ℝ F) posDefHermSet :=
    (contDiffOn_vonNeumannEntropyHerm.fderivWithin
      (isOpen_posDefHermSet.uniqueDiffOn) (m := 1) (by rfl)).congr
        fun _ hx ↦ (fderivWithin_of_isOpen isOpen_posDefHermSet hx).symm
  have hdF : ∀ X ∈ posDefHermSet, DifferentiableAt ℝ F X := fun X hX ↦
    ((contDiffOn_vonNeumannEntropyHerm.differentiableOn (by norm_num)).differentiableAt
      (isOpen_posDefHermSet.mem_nhds hX))
  have hdf2 : ∀ X ∈ posDefHermSet, DifferentiableAt ℝ (fderiv ℝ F) X := fun X hX ↦
    (hdf_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_posDefHermSet.mem_nhds hX)
  let γ : ℝ → Matrix s s ℂ := fun u ↦ ρ + (u : ℂ) • ε
  have hγ_mem {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : γ u ∈ posDefHermSet := by
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg ε) hu.2).trans hε_norm
  have hγ (u : ℝ) : HasDerivAt γ ε u := by
    have heq : γ = fun u : ℝ ↦ ρ + u • ε := funext fun u ↦ by simp [γ]
    rw [heq]; simpa using ((hasDerivAt_id u).smul_const ε).const_add ρ
  let ψ : ℝ → ℝ := fun u ↦ F (γ u)
  let ψ' : ℝ → ℝ := fun u ↦ fderiv ℝ F (γ u) ε
  let b0 : ℝ := fderiv ℝ (fderiv ℝ F) ρ ε ε
  have hψ (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt ψ (ψ' u) u :=
    (hdF (γ u) (hγ_mem hu)).hasFDerivAt.comp_hasDerivAt u (hγ u)
  have hψ' (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt ψ' (fderiv ℝ (fderiv ℝ F) (γ u) ε ε) u :=
    (((hdf2 (γ u) (hγ_mem hu)).hasFDerivAt.comp_hasDerivAt u (hγ u)).clm_apply
      (hasDerivAt_const u ε)).congr_deriv (by simp)
  have hg_bound (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : |ψ' u - ψ' 0 - u * b0| ≤ η * ‖ε‖ ^ 2 := by
    let g : ℝ → ℝ := fun v ↦ ψ' v - v * b0
    have hg_deriv (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) u) :
        HasDerivAt g (fderiv ℝ (fderiv ℝ F) (γ v) ε ε - b0) v :=
      (hψ' v ⟨hv.1, hv.2.trans hu.2⟩).sub (by simpa using (hasDerivAt_id v).mul_const b0)
    have hsub := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv ↦ (hg_deriv v hv).hasDerivWithinAt)
      (fun v hv ↦ by
        have hv1 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
        rw [Real.norm_eq_abs, ← sub_apply, ← sub_apply]
        calc ‖(fderiv ℝ (fderiv ℝ F) (γ v) - fderiv ℝ (fderiv ℝ F) ρ) ε ε‖
            ≤ ‖fderiv ℝ (fderiv ℝ F) (γ v) - fderiv ℝ (fderiv ℝ F) ρ‖ * ‖ε‖ * ‖ε‖ :=
              ContinuousLinearMap.le_opNorm₂ _ ε ε
          _ ≤ η * ‖ε‖ * ‖ε‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hhess v hv1) (norm_nonneg ε)) (norm_nonneg ε)
          _ = η * ‖ε‖ ^ 2 := by ring)
      ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
    have hgu : g u - g 0 = ψ' u - ψ' 0 - u * b0 := by simp [g]; ring
    rw [Real.norm_eq_abs, hgu, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hsub
    have hη_nn : 0 ≤ η * ‖ε‖ ^ 2 := by
      have h0 : 0 ≤ η := (norm_nonneg _).trans (hhess 0 ⟨le_rfl, zero_le_one⟩)
      positivity
    exact hsub.trans (mul_le_of_le_one_right hη_nn hu.2)
  let φ : ℝ → ℝ := fun u ↦ ψ u - ψ 0 - u * ψ' 0 - (1 / 2 : ℝ) * u ^ 2 * b0
  have hφ_deriv (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt φ (ψ' u - ψ' 0 - u * b0) u := by
    have h1 := ((hψ u hu).sub_const (ψ 0)).sub (by simpa using (hasDerivAt_id u).mul_const (ψ' 0))
    have h2 : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 * b0) (u * b0) u := by
      have hp := ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).mul_const b0
      exact hp.congr_deriv (by ring)
    exact h1.sub h2
  have hsub := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hφ_deriv u hu).hasDerivWithinAt)
    (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hg_bound u hu)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = F (ρ + ε) - F ρ - fderiv ℝ F ρ ε - (1 / 2 : ℝ) * b0 := by
    simp [φ, ψ, ψ', γ, b0]
  rwa [Real.norm_eq_abs, hφ0, sub_zero, hφ1, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hsub

/-- **Discrete second-order conditional entropy expansion (`main.tex`, ll. 620–674)**:
for Hermitian $H$, arbitrary $L$, and faithful density matrix $\rho > 0$, for every $\delta > 0$
there exists $\tau_0 > 0$ such that for all $\tau \in [0, \tau_0]$ and outcomes $b \in \{\pm\}$:
$p(b) \ge \tfrac{1}{4}$, the filtered state $\widehat{\rho}_1(b)$ stays positive definite, and
$$\Bigl|\mathsf{S}(\widehat{\rho}_1(b)) - \Bigl(\mathsf{S}(\rho) -
\tau\,\mathrm{Re}\,\mathrm{tr}_s(\rho\,\mathcal{L}(\ln\rho)) -
\Delta I\,\mathrm{Re}\,\mathrm{tr}_s\bigl((L\rho + \rho L^\ast - \lambda\rho)\ln\rho\bigr) +
\tau\,\Sigma_{\mathrm{exact}}(1, L, \rho)\Bigr)\Bigr| \le \delta\tau.$$ -/
theorem exists_abs_vonNeumannEntropy_condStepState_homodyne_sub_le {s : Type*} [Fintype s]
    [DecidableEq s] {H : Matrix s s ℂ} (hH : H.IsHermitian) (L : Matrix s s ℂ)
    {ρ : Matrix s s ℂ} (hρ : ρ.IsDensityMatrix) (hρ_pd : ρ.PosDef) :
    ∀ δ > 0, ∃ τ₀ > 0, ∀ τ ∈ Set.Icc (0 : ℝ) τ₀, ∀ b : Bool,
      (1 / 4 ≤ stepProb (stepUnitary τ H L) qubitZeroState homodyneProj ρ b) ∧
      (condStepState (stepUnitary τ H L) qubitZeroState homodyneProj ρ b).PosDef ∧
      |(condStepState (stepUnitary τ H L) qubitZeroState homodyneProj ρ b).vonNeumannEntropy -
        (ρ.vonNeumannEntropy -
          τ * RCLike.re (ρ * heisenbergGKLS H (fun _ : Unit ↦ L) (cfc Real.log ρ)).trace -
          homodyneInnov τ L ρ b *
            RCLike.re ((L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
              cfc Real.log ρ).trace +
          τ * exactEntropyProd 1 L ρ)| ≤ δ * τ := by
  intro δ hδ
  obtain ⟨τ_q, hτ_q_pos, Cf, hCf⟩ := exists_pos_norm_condStepState_homodyne_sub_le hH L hρ
  let G : Matrix s s ℂ := singleGKLS H L ρ
  let D₁ : Matrix s s ℂ := innovationDiffOp 1 L ρ
  let lam : ℝ := homodyneSignal L ρ
  let F := vonNeumannEntropyHerm (s := s)
  have hG_herm : G.IsHermitian := by
    change (singleGKLS H L ρ)ᴴ = singleGKLS H L ρ
    rw [singleGKLS_def, ← Matrix.gklsGenerator_conjTranspose hH _ ρ, hρ.isHermitian.eq]
  have hD₁_herm : D₁.IsHermitian := isHermitian_innovationDiffOp 1 L hρ.isHermitian
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_posDefHermSet ρ
    (mem_posDefHermSet_of_posDef hρ_pd)
  have hs : Nonempty s := by
    by_contra hne
    have : IsEmpty s := not_nonempty_iff.mp hne
    have htr := hρ.trace
    simp only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at htr
    exact zero_ne_one htr
  let r₀ : ℝ := min (r / 2) ((1 / 2 : ℝ) * hρ_pd.isHermitian.minEigenvalue)
  have hmin_pos : 0 < hρ_pd.isHermitian.minEigenvalue :=
    (hρ_pd.isHermitian.posDef_iff_minEigenvalue_pos).mp hρ_pd
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hcb_sub : Metric.closedBall ρ r₀ ⊆ posDefHermSet :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hball
  have hf1_cont : ContinuousOn (fderiv ℝ F) (Metric.closedBall ρ r₀) :=
    ((contDiffOn_vonNeumannEntropyHerm.continuousOn_fderivWithin
      (isOpen_posDefHermSet.uniqueDiffOn) (by norm_num)).congr
        (fun _ hx ↦ (fderivWithin_of_isOpen isOpen_posDefHermSet hx).symm)).mono hcb_sub
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall ρ r₀).exists_bound_of_continuousOn hf1_cont
  have hdf_c1 : ContDiffOn ℝ 1 (fderiv ℝ F) posDefHermSet :=
    (contDiffOn_vonNeumannEntropyHerm.fderivWithin
      (isOpen_posDefHermSet.uniqueDiffOn) (m := 1) (by rfl)).congr
        fun _ hx ↦ (fderivWithin_of_isOpen isOpen_posDefHermSet hx).symm
  have hdf2_contAt : ContinuousAt (fderiv ℝ (fderiv ℝ F)) ρ :=
    ((hdf_c1.continuousOn_fderivWithin isOpen_posDefHermSet.uniqueDiffOn le_rfl).congr
      (fun _ hx ↦ (fderivWithin_of_isOpen isOpen_posDefHermSet hx).symm)).continuousAt
      (isOpen_posDefHermSet.mem_nhds (mem_posDefHermSet_of_posDef hρ_pd))
  let Cε : ℝ := ‖G‖ + (1 + |lam|) * ‖D₁‖ + 1
  have hCε_pos : 0 < Cε := by positivity
  let η_h : ℝ := (δ / 2) / Cε ^ 2
  have hη_h_pos : 0 < η_h := by positivity
  have hnorm_ev : ∀ᶠ X in 𝓝 ρ, ‖fderiv ℝ (fderiv ℝ F) X - fderiv ℝ (fderiv ℝ F) ρ‖ < η_h := by
    have h0 : ‖fderiv ℝ (fderiv ℝ F) ρ - fderiv ℝ (fderiv ℝ F) ρ‖ < η_h := by
      simpa using hη_h_pos
    exact (hdf2_contAt.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp hnorm_ev
  let r₂ : ℝ := min r₀ (r₁ / 2)
  have hr₂_pos : 0 < r₂ := lt_min hr₀_pos (by positivity)
  let Cf' : ℝ := max Cf 0
  let M₁' : ℝ := max M₁ 0
  let B := fderiv ℝ (fderiv ℝ F) ρ
  let Cq : ℝ := (1 / 2) * ‖B‖ * ‖G‖ ^ 2 + (1 + |lam|) * ‖B‖ * ‖G‖ * ‖D₁‖ +
    (2 * |lam| + lam ^ 2) * ((1 / 2) * ‖B‖ * ‖D₁‖ ^ 2)
  let Crem : ℝ := M₁' * Cf' + Cq + 1
  have hCrem_pos : 0 < Crem := by positivity
  let τ₀ : ℝ := min 1 (min τ_q (min ((r₂ / (Cε + Cf' + 1)) ^ 2) ((δ / (2 * Crem)) ^ 2)))
  have hτ₀_pos : 0 < τ₀ :=
    lt_min zero_lt_one (lt_min hτ_q_pos (lt_min (by positivity) (by positivity)))
  refine ⟨τ₀, hτ₀_pos, fun τ ⟨hτ, hτ_le⟩ b ↦ ?_⟩
  have hτ1 : τ ≤ 1 := hτ_le.trans (min_le_left _ _)
  have hτ_q : τ ≤ τ_q := hτ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsqrt_r₂ : Real.sqrt τ ≤ r₂ / (Cε + Cf' + 1) :=
    (Real.sqrt_le_sqrt (hτ_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt_δ : Real.sqrt τ ≤ δ / (2 * Crem) :=
    (Real.sqrt_le_sqrt (hτ_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))).trans_eq (Real.sqrt_sq (by positivity))
  obtain ⟨hp_ge, hCf_τ⟩ := hCf τ ⟨hτ, hτ_q⟩ b
  let ρb : Matrix s s ℂ := condStepState (stepUnitary τ H L) qubitZeroState homodyneProj ρ b
  let ΔI : ℝ := homodyneInnov τ L ρ b
  let ε : Matrix s s ℂ := (τ : ℂ) • G + (ΔI : ℂ) • D₁
  have hD₁_eq : D₁ = L * ρ + ρ * Lᴴ - (lam : ℂ) • ρ := by
    simp [D₁, innovationDiffOp_def, lam]
  have hCf_op : ‖ρb - (ρ + ε)‖ ≤ Cf' * τ ^ (3 / 2 : ℝ) := by
    have h1 := (Matrix.l2_opNorm_le_frobeniusNorm (ρb - (ρ + ε))).trans <|
      open scoped Matrix.Norms.Frobenius in by
        simpa only [ρb, ε, G, D₁, ΔI, innovationDiffOp_def, Real.sqrt_one, Complex.ofReal_one,
          one_smul, add_assoc] using hCf_τ
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left Cf 0) (Real.rpow_nonneg hτ _))
  have hτ_le_sqrt : τ ≤ Real.sqrt τ := by
    calc τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ).symm
      _ ≤ 1 * Real.sqrt τ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hτ1) (Real.sqrt_nonneg _)
      _ = Real.sqrt τ := one_mul _
  have hrpow32 : τ ^ (3 / 2 : ℝ) = Real.sqrt τ * τ := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add' hτ (by norm_num), Real.rpow_one]
  have hrpow32_le_sqrt : τ ^ (3 / 2 : ℝ) ≤ Real.sqrt τ :=
    hrpow32 ▸ (mul_le_mul_of_nonneg_left hτ1 (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  have hτ2_le_rpow32 : τ ^ 2 ≤ τ ^ (3 / 2 : ℝ) := by
    rw [hrpow32, sq]; exact mul_le_mul_of_nonneg_right hτ_le_sqrt hτ
  have hΔI_le : |ΔI| ≤ (1 + |lam|) * Real.sqrt τ := by
    have hread : |homodyneReadoutInc τ b| = Real.sqrt τ := by
      cases b <;> simp [abs_of_nonneg (Real.sqrt_nonneg τ)]
    calc |ΔI| = |homodyneReadoutInc τ b - lam * τ| := by
          rw [show ΔI = homodyneReadoutInc τ b - lam * τ from homodyneInnov_def τ L ρ b]
      _ ≤ |homodyneReadoutInc τ b| + |lam * τ| := abs_sub _ _
      _ = Real.sqrt τ + |lam| * τ := by rw [hread, abs_mul, abs_of_nonneg hτ]
      _ ≤ Real.sqrt τ + |lam| * Real.sqrt τ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hτ_le_sqrt (abs_nonneg _))
      _ = (1 + |lam|) * Real.sqrt τ := by ring
  have hε_norm : ‖ε‖ ≤ Cε * Real.sqrt τ := by
    calc ‖ε‖ ≤ ‖(τ : ℂ) • G‖ + ‖(ΔI : ℂ) • D₁‖ := norm_add_le _ _
      _ = τ * ‖G‖ + |ΔI| * ‖D₁‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hτ,
            Real.norm_eq_abs]
      _ ≤ Real.sqrt τ * ‖G‖ + (1 + |lam|) * Real.sqrt τ * ‖D₁‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hτ_le_sqrt (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hΔI_le (norm_nonneg _))
      _ ≤ Cε * Real.sqrt τ := by
          dsimp [Cε]; nlinarith [Real.sqrt_nonneg τ]
  have hε_sq : ‖ε‖ ^ 2 ≤ Cε ^ 2 * τ := by
    calc ‖ε‖ ^ 2 ≤ (Cε * Real.sqrt τ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hε_norm 2
      _ = Cε ^ 2 * (Real.sqrt τ) ^ 2 := mul_pow _ _ _
      _ = Cε ^ 2 * τ := by rw [Real.sq_sqrt hτ]
  have hε_le_r₂ : ‖ε‖ ≤ r₂ := by
    calc ‖ε‖ ≤ Cε * Real.sqrt τ := hε_norm
      _ ≤ Cε * (r₂ / (Cε + Cf' + 1)) := mul_le_mul_of_nonneg_left hsqrt_r₂ hCε_pos.le
      _ = (Cε / (Cε + Cf' + 1)) * r₂ := by ring
      _ ≤ 1 * r₂ := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith [show 0 ≤ Cf' by positivity])) hr₂_pos.le
      _ = r₂ := one_mul _
  have hε_le_r₀ : ‖ε‖ ≤ r₀ := hε_le_r₂.trans (min_le_left _ _)
  have hρ_plus_mem : ρ + ε ∈ Metric.closedBall ρ r₀ := by
    rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hρb_mem : ρb ∈ Metric.closedBall ρ r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖ρb - ρ‖ = ‖(ρb - (ρ + ε)) + ε‖ := by congr 1; abel
      _ ≤ ‖ρb - (ρ + ε)‖ + ‖ε‖ := norm_add_le _ _
      _ ≤ Cf' * τ ^ (3 / 2 : ℝ) + Cε * Real.sqrt τ := add_le_add hCf_op hε_norm
      _ ≤ Cf' * Real.sqrt τ + Cε * Real.sqrt τ :=
          add_le_add (mul_le_mul_of_nonneg_left hrpow32_le_sqrt (le_max_right Cf 0)) le_rfl
      _ ≤ (Cε + Cf' + 1) * Real.sqrt τ := by nlinarith [Real.sqrt_nonneg τ]
      _ ≤ (Cε + Cf' + 1) * (r₂ / (Cε + Cf' + 1)) :=
          mul_le_mul_of_nonneg_left hsqrt_r₂ (by positivity)
      _ = r₂ := mul_div_cancel₀ r₂ (by positivity)
      _ ≤ r₀ := min_le_left _ _
  have hρb_herm : ρb.IsHermitian :=
    (posSemidef_condStepState posSemidef_qubitZeroState homodyneProj hρ.posSemidef b).isHermitian
  have hρb_pd : ρb.PosDef :=
    hρ_pd.posDef_of_l2_opNorm_sub_le hρb_herm (b := 1 / 2) (by norm_num) <| by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (Metric.mem_closedBall.mp hρb_mem).trans (min_le_right _ _)
  refine ⟨hp_ge, hρb_pd, ?_⟩
  have hhess_u : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ F) (ρ + (u : ℂ) • ε) - B‖ ≤ η_h := by
    intro u hu
    refine (hr₁ ?_).le
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    calc u * ‖ε‖ ≤ 1 * r₂ := mul_le_mul hu.2 hε_le_r₂ (norm_nonneg _) zero_le_one
      _ = r₂ := one_mul _
      _ ≤ r₁ / 2 := min_le_right _ _
      _ < r₁ := half_lt_self hr₁_pos
  have h_taylor := norm_taylor2_remainder_le hr₀_pos hcb_sub hε_le_r₀ hhess_u
  have h_taylor_δ : |F (ρ + ε) - F ρ - fderiv ℝ F ρ ε - (1 / 2 : ℝ) * B ε ε| ≤ (δ / 2) * τ := by
    refine h_taylor.trans ?_
    calc η_h * ‖ε‖ ^ 2 ≤ η_h * (Cε ^ 2 * τ) := mul_le_mul_of_nonneg_left hε_sq hη_h_pos.le
      _ = (δ / 2) * τ := by dsimp [η_h]; field_simp [hCε_pos.ne']
  have h_diff_step : |F ρb - F (ρ + ε)| ≤ M₁' * Cf' * τ ^ (3 / 2 : ℝ) := by
    have hdF : ∀ X ∈ Metric.closedBall ρ r₀,
        HasFDerivWithinAt F (fderiv ℝ F X) (Metric.closedBall ρ r₀) X := fun X hX ↦
      ((contDiffOn_vonNeumannEntropyHerm.differentiableOn (by norm_num)).differentiableAt
        (isOpen_posDefHermSet.mem_nhds (hcb_sub hX))).hasFDerivAt.hasFDerivWithinAt
    have hsub := (convex_closedBall ρ r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hdF (fun X hX ↦ (hM₁ X hX).trans (le_max_left M₁ 0)) hρ_plus_mem hρb_mem
    rw [Real.norm_eq_abs] at hsub
    exact hsub.trans ((mul_le_mul_of_nonneg_left hCf_op (le_max_right M₁ 0)).trans_eq (by ring))
  have h_quad : |(1 / 2 : ℝ) * B ε ε - τ * exactEntropyProd 1 L ρ| ≤ Cq * τ ^ (3 / 2 : ℝ) := by
    have hB_bilin : B ε ε = τ ^ 2 * B G G + (τ * ΔI) * B G D₁ + (ΔI * τ) * B D₁ G +
        ΔI ^ 2 * B D₁ D₁ := by
      have hε_real : ε = τ • G + ΔI • D₁ := by ext i j; simp [ε, Complex.real_smul]
      simp only [hε_real, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    have hEx : exactEntropyProd 1 L ρ = (1 / 2 : ℝ) * B D₁ D₁ := by
      rw [exactEntropyProd_def, fderiv2_vonNeumannEntropyHerm_of_posDef hρ_pd]
    have hsplit : (1 / 2 : ℝ) * B ε ε - τ * exactEntropyProd 1 L ρ =
        ((1 / 2) * τ ^ 2 * B G G + (1 / 2) * (τ * ΔI) * B G D₁) +
          ((1 / 2) * (ΔI * τ) * B D₁ G + (ΔI ^ 2 - τ) * ((1 / 2) * B D₁ D₁)) := by
      rw [hB_bilin, hEx]; ring
    have hb1 : |(1 / 2 : ℝ) * τ ^ 2 * B G G| ≤ ((1 / 2) * ‖B‖ * ‖G‖ ^ 2) * τ ^ (3 / 2 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg τ)]
      calc (1 / 2 : ℝ) * τ ^ 2 * |B G G|
          ≤ (1 / 2 : ℝ) * τ ^ (3 / 2 : ℝ) * (‖B‖ * ‖G‖ * ‖G‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hτ2_le_rpow32 (by norm_num))
              (ContinuousLinearMap.le_opNorm₂ B G G) (abs_nonneg _) (by positivity)
        _ = ((1 / 2) * ‖B‖ * ‖G‖ ^ 2) * τ ^ (3 / 2 : ℝ) := by ring
    have hb2 : |(1 / 2 : ℝ) * (τ * ΔI) * B G D₁| ≤
        ((1 / 2) * (1 + |lam|) * ‖B‖ * ‖G‖ * ‖D₁‖) * τ ^ (3 / 2 : ℝ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hτ]
      calc (1 / 2 : ℝ) * (τ * |ΔI|) * |B G D₁|
          ≤ (1 / 2 : ℝ) * (τ * ((1 + |lam|) * Real.sqrt τ)) * (‖B‖ * ‖G‖ * ‖D₁‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔI_le hτ)
                (by norm_num))
              (ContinuousLinearMap.le_opNorm₂ B G D₁) (abs_nonneg _) (by positivity)
        _ = ((1 / 2) * (1 + |lam|) * ‖B‖ * ‖G‖ * ‖D₁‖) * (Real.sqrt τ * τ) := by ring
        _ = ((1 / 2) * (1 + |lam|) * ‖B‖ * ‖G‖ * ‖D₁‖) * τ ^ (3 / 2 : ℝ) := by rw [hrpow32]
    have hb3 : |(1 / 2 : ℝ) * (ΔI * τ) * B D₁ G| ≤
        ((1 / 2) * (1 + |lam|) * ‖B‖ * ‖G‖ * ‖D₁‖) * τ ^ (3 / 2 : ℝ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hτ]
      calc (1 / 2 : ℝ) * (|ΔI| * τ) * |B D₁ G|
          ≤ (1 / 2 : ℝ) * ((1 + |lam|) * Real.sqrt τ * τ) * (‖B‖ * ‖D₁‖ * ‖G‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΔI_le hτ)
                (by norm_num))
              (ContinuousLinearMap.le_opNorm₂ B D₁ G) (abs_nonneg _) (by positivity)
        _ = ((1 / 2) * (1 + |lam|) * ‖B‖ * ‖G‖ * ‖D₁‖) * (Real.sqrt τ * τ) := by ring
        _ = ((1 / 2) * (1 + |lam|) * ‖B‖ * ‖G‖ * ‖D₁‖) * τ ^ (3 / 2 : ℝ) := by rw [hrpow32]
    have hb4 : |(ΔI ^ 2 - τ) * ((1 / 2 : ℝ) * B D₁ D₁)| ≤
        ((2 * |lam| + lam ^ 2) * ((1 / 2) * ‖B‖ * ‖D₁‖ ^ 2)) * τ ^ (3 / 2 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc |ΔI ^ 2 - τ| * ((1 / 2 : ℝ) * |B D₁ D₁|)
          ≤ ((2 * |lam| + lam ^ 2) * τ ^ (3 / 2 : ℝ)) * ((1 / 2 : ℝ) * (‖B‖ * ‖D₁‖ * ‖D₁‖)) :=
            mul_le_mul (abs_sq_homodyneInnov_sub_le L ρ ⟨hτ, hτ1⟩ b)
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm₂ B D₁ D₁) (by norm_num))
              (by positivity) (by positivity)
        _ = ((2 * |lam| + lam ^ 2) * ((1 / 2) * ‖B‖ * ‖D₁‖ ^ 2)) * τ ^ (3 / 2 : ℝ) := by ring
    have htri := (hsplit ▸ abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    calc |(1 / 2 : ℝ) * B ε ε - τ * exactEntropyProd 1 L ρ|
        ≤ _ := htri
      _ ≤ _ := by dsimp [Cq]; linarith
  have hf1_eq : fderiv ℝ F ρ ε =
      -τ * RCLike.re (ρ * heisenbergGKLS H (fun _ : Unit ↦ L) (cfc Real.log ρ)).trace -
        ΔI * RCLike.re ((L * ρ + ρ * Lᴴ - (lam : ℂ) • ρ) * cfc Real.log ρ).trace := by
    have hε_real : ε = τ • G + ΔI • D₁ := by ext i j; simp [ε, Complex.real_smul]
    have hgrad_G : fderiv ℝ F ρ G =
        -RCLike.re (ρ * heisenbergGKLS H (fun _ : Unit ↦ L) (cfc Real.log ρ)).trace := by
      rw [fderiv_vonNeumannEntropyHerm_of_trace_zero hρ_pd hG_herm
          (by dsimp [G]; rw [singleGKLS_def]; exact Matrix.trace_gklsGenerator_apply H _ ρ),
        show G = Matrix.gklsGenerator H (fun _ : Unit ↦ L) ρ from singleGKLS_def H L ▸ rfl,
        trace_mul_heisenbergGKLS H (fun _ : Unit ↦ L) ρ (cfc Real.log ρ)]
    have hgrad_D₁ : fderiv ℝ F ρ D₁ =
        -RCLike.re ((L * ρ + ρ * Lᴴ - (lam : ℂ) • ρ) * cfc Real.log ρ).trace := by
      rw [fderiv_vonNeumannEntropyHerm_of_trace_zero hρ_pd hD₁_herm
          (trace_innovationDiffOp 1 L hρ.isHermitian hρ.trace), hD₁_eq]
    rw [hε_real, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hgrad_G, hgrad_D₁]
    ring
  rw [← vonNeumannEntropyHerm_of_isHermitian hρb_herm,
    ← vonNeumannEntropyHerm_of_isHermitian hρ.isHermitian]
  change |F ρb - (F ρ - τ * _ - ΔI * _ + τ * exactEntropyProd 1 L ρ)| ≤ δ * τ
  have hcombine : F ρb - (F ρ - τ * RCLike.re (ρ * heisenbergGKLS H (fun _ : Unit ↦ L)
        (cfc Real.log ρ)).trace -
      ΔI * RCLike.re ((L * ρ + ρ * Lᴴ - (lam : ℂ) • ρ) * cfc Real.log ρ).trace +
      τ * exactEntropyProd 1 L ρ) =
      (F ρb - F (ρ + ε)) +
        (F (ρ + ε) - F ρ - fderiv ℝ F ρ ε - (1 / 2 : ℝ) * B ε ε) +
        ((1 / 2 : ℝ) * B ε ε - τ * exactEntropyProd 1 L ρ) := by
    rw [hf1_eq]; ring
  have hrem_le : (M₁' * Cf' + Cq) * τ ^ (3 / 2 : ℝ) ≤ (δ / 2) * τ := by
    calc (M₁' * Cf' + Cq) * τ ^ (3 / 2 : ℝ)
        ≤ Crem * (Real.sqrt τ * τ) := by
          rw [← hrpow32]
          exact mul_le_mul_of_nonneg_right (by dsimp [Crem]; linarith) (Real.rpow_nonneg hτ _)
      _ = (Crem * Real.sqrt τ) * τ := by ring
      _ ≤ (Crem * (δ / (2 * Crem))) * τ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_δ hCrem_pos.le) hτ
      _ = (δ / 2) * τ := by field_simp [hCrem_pos.ne']
  calc |F ρb - _|
      ≤ |F ρb - F (ρ + ε)| +
          (|F (ρ + ε) - F ρ - fderiv ℝ F ρ ε - (1 / 2 : ℝ) * B ε ε| +
            |(1 / 2 : ℝ) * B ε ε - τ * exactEntropyProd 1 L ρ|) := by
        rw [hcombine, add_assoc]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ M₁' * Cf' * τ ^ (3 / 2 : ℝ) + ((δ / 2) * τ + Cq * τ ^ (3 / 2 : ℝ)) :=
        add_le_add h_diff_step (add_le_add h_taylor_δ h_quad)
    _ = (M₁' * Cf' + Cq) * τ ^ (3 / 2 : ℝ) + (δ / 2) * τ := by ring
    _ ≤ (δ / 2) * τ + (δ / 2) * τ := add_le_add hrem_le le_rfl
    _ = δ * τ := by ring

/-- **Discrete Section 4.2 expansion in antidiagonal Paycha series form** (`main.tex`, ll. 655–674):
under the sharp spectral condition $\lambda_{\max}(\rho) \le 2\lambda_{\min}(\rho)$ (Erratum #3),
`exactEntropyProd 1 L ρ` in `exists_abs_vonNeumannEntropy_condStepState_homodyne_sub_le` equals the
antidiagonal limit $\sum_{d=0}^\infty \sum_{k=0}^d \Sigma_{\mathrm{rep}}(k, d - k)$. -/
theorem exists_abs_vonNeumannEntropy_condStepState_homodyne_antidiag_sub_le {s : Type*} [Fintype s]
    [DecidableEq s] [Nonempty s] {H : Matrix s s ℂ} (hH : H.IsHermitian) (L : Matrix s s ℂ)
    {ρ : Matrix s s ℂ} (hρ : ρ.IsDensityMatrix) (hρ_pd : ρ.PosDef)
    (hratio : hρ_pd.isHermitian.maxEigenvalue ≤ 2 * hρ_pd.isHermitian.minEigenvalue) :
    ∀ δ > 0, ∃ τ₀ > 0, ∀ τ ∈ Set.Icc (0 : ℝ) τ₀, ∀ b : Bool,
      (1 / 4 ≤ stepProb (stepUnitary τ H L) qubitZeroState homodyneProj ρ b) ∧
      (condStepState (stepUnitary τ H L) qubitZeroState homodyneProj ρ b).PosDef ∧
      |(condStepState (stepUnitary τ H L) qubitZeroState homodyneProj ρ b).vonNeumannEntropy -
        (ρ.vonNeumannEntropy -
          τ * RCLike.re (ρ * heisenbergGKLS H (fun _ : Unit ↦ L) (cfc Real.log ρ)).trace -
          homodyneInnov τ L ρ b *
            RCLike.re ((L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
              cfc Real.log ρ).trace +
          τ * ∑' d : ℕ, ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm 1 L ρ k (d - k))| ≤
        δ * τ := by
  have htsum := (tsum_antidiagonal_sigmaRepairedTerm_eq zero_le_one L hρ_pd hratio).2
  have hexact : exactEntropyProd 1 L ρ =
      ∑' d : ℕ, ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm 1 L ρ k (d - k) := by
    rw [exactEntropyProd_def, innovationDiffOp_def, htsum]
  simpa only [hexact] using exists_abs_vonNeumannEntropy_condStepState_homodyne_sub_le hH L hρ hρ_pd

/-- **Discrete Section 4.2 expansion in unconditional `ℕ × ℕ` Paycha series form** (`main.tex`,
ll. 655–674): under $\lambda_{\max}(\rho) \le \frac{3}{2}\lambda_{\min}(\rho)$ (Erratum #3),
`exactEntropyProd 1 L ρ` equals the unconditionally summable double series
$\sum_{k_1, k_2 = 0}^\infty \Sigma_{\mathrm{rep}}(k_1, k_2)$. -/
theorem exists_abs_vonNeumannEntropy_condStepState_homodyne_tsum_sub_le {s : Type*} [Fintype s]
    [DecidableEq s] [Nonempty s] {H : Matrix s s ℂ} (hH : H.IsHermitian) (L : Matrix s s ℂ)
    {ρ : Matrix s s ℂ} (hρ : ρ.IsDensityMatrix) (hρ_pd : ρ.PosDef)
    (hratio : hρ_pd.isHermitian.maxEigenvalue ≤ (3 / 2 : ℝ) * hρ_pd.isHermitian.minEigenvalue) :
    ∀ δ > 0, ∃ τ₀ > 0, ∀ τ ∈ Set.Icc (0 : ℝ) τ₀, ∀ b : Bool,
      (1 / 4 ≤ stepProb (stepUnitary τ H L) qubitZeroState homodyneProj ρ b) ∧
      (condStepState (stepUnitary τ H L) qubitZeroState homodyneProj ρ b).PosDef ∧
      |(condStepState (stepUnitary τ H L) qubitZeroState homodyneProj ρ b).vonNeumannEntropy -
        (ρ.vonNeumannEntropy -
          τ * RCLike.re (ρ * heisenbergGKLS H (fun _ : Unit ↦ L) (cfc Real.log ρ)).trace -
          homodyneInnov τ L ρ b *
            RCLike.re ((L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
              cfc Real.log ρ).trace +
          τ * ∑' p : ℕ × ℕ, sigmaRepairedTerm 1 L ρ p.1 p.2)| ≤
        δ * τ := by
  have htsum := (tsum_sigmaRepairedTerm_eq zero_le_one L hρ_pd hratio).2
  have hexact : exactEntropyProd 1 L ρ = ∑' p : ℕ × ℕ, sigmaRepairedTerm 1 L ρ p.1 p.2 := by
    rw [exactEntropyProd_def, innovationDiffOp_def, htsum]
  simpa only [hexact] using exists_abs_vonNeumannEntropy_condStepState_homodyne_sub_le hH L hρ hρ_pd

end DiscreteSecondOrder

end Papers.arxiv_2407_06378
