module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Caputo, Florentin Münch, Justin
   Salez, "Entropy and curvature: Beyond the Peres-Tetali conjecture", arXiv:2401.17148,
   https://arxiv.org/abs/2401.17148, DOI: https://doi.org/10.1090/tran/9395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.ReverseDuality
public import PaperLib.Probability.MixingCutoff.ContinuousChain
public import TauCeti.Data.Matrix.Scaling.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Foundations of Curvature and Entropy on Finite Metric Spaces

Core finite-state definitions and foundational results for Caputo, Münch, and Salez,
*Entropy and curvature: beyond the Peres-Tetali conjecture* (`arXiv:2401.17148`), Sections 1–2:

1. **Dirac distributions and $L^2(\pi)$ adjoint**: `diracDist`, `isProbDist_row`,
   `adjointMatrix` ($P^\star$), positivity, stochasticity, stationarity, involution, semigroup
   adjoint compatibility, and reversibility of $P P^\star$ and $P^\star P$.
2. **Relative entropy**: `relEntropy` ($H(\mu \mid \pi)$), bridged to `InformationTheory.klDiv`
   via `TauCeti.klDiv_eq_ofReal_sum_log_singleton`, Gibbs' inequality, zero characterization,
   continuity, and data-processing monotonicity.
3. **$1$-Wasserstein distance and Kantorovich–Rubinstein duality**: `IsCouplingMatrix`,
   `wassersteinDist`, bridged to `TauCeti.wassersteinEDist`, attainment, metric laws, convexity,
   Lipschitz seminorm `lipConst`, Kantorovich–Rubinstein dual formula, and total-variation
   specialization on the discrete metric.

## Main declarations

* `Papers.arxiv_2401_17148.diracDist`, `Papers.arxiv_2401_17148.isProbDist_row`,
  `Papers.arxiv_2401_17148.adjointMatrix`,
  `Papers.arxiv_2401_17148.l2Inner_mulVec_eq_adjointMatrix`,
  `Papers.arxiv_2401_17148.adjointMatrix_exp_smul`.
* `Papers.arxiv_2401_17148.relEntropy`, `Papers.arxiv_2401_17148.relEntropy_eq_toReal_klDiv`,
  `Papers.arxiv_2401_17148.relEntropy_nonneg`,
  `Papers.arxiv_2401_17148.relEntropy_eq_zero_iff`.
* `Papers.arxiv_2401_17148.IsCouplingMatrix`, `Papers.arxiv_2401_17148.wassersteinDist`,
  `Papers.arxiv_2401_17148.exists_isCouplingMatrix_wassersteinDist`,
  `Papers.arxiv_2401_17148.lipConst`, `Papers.arxiv_2401_17148.wassersteinDist_eq_sSup_lip`.

## Source correspondence

* Section 1 (`sec:intro`): `relEntropy`, `wassersteinDist`, `adjointMatrix`,
  `wassersteinDist_eq_tvDistVec`.
* Section 2: `lipConst`.

## Formalization Notes

None for these foundational definitions.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2401_17148

/-! ### 1. Dirac distributions and the L²(π) adjoint -/

section DiracAndAdjoint

variable {X : Type*}

/-- The Dirac point-mass probability distribution concentrated at $x \in X$. -/
def diracDist [DecidableEq X] (x : X) : X → ℝ :=
  Pi.single x (1 : ℝ)

/-- Definitional unfolding of `diracDist`. -/
lemma diracDist_def [DecidableEq X] (x : X) :
    diracDist x = Pi.single x (1 : ℝ) :=
  rfl

/-- Pointwise evaluation of `diracDist`. -/
@[simp, grind =]
lemma diracDist_apply [DecidableEq X] (x y : X) :
    diracDist x y = if y = x then 1 else 0 := by
  simp [diracDist_def, Pi.single_apply]

/-- Evaluating `diracDist x` at $x$ gives $1$. -/
lemma diracDist_self [DecidableEq X] (x : X) : diracDist x x = 1 := by
  simp

/-- Evaluating `diracDist x` at $y \ne x$ gives $0$. -/
lemma diracDist_of_ne [DecidableEq X] {x y : X} (h : y ≠ x) : diracDist x y = 0 := by
  simp [h]

/-- Every Dirac point mass is a finite probability distribution. -/
lemma isProbDist_diracDist [Fintype X] [DecidableEq X] (x : X) :
    IsProbDist (diracDist x) :=
  isProbDist_pi_single x

/-- Pushing `diracDist x` forward by a matrix $P$ extracts row $x$ of $P$. -/
@[simp]
lemma diracDist_vecMul [Fintype X] [DecidableEq X] (x : X) (P : Matrix X X ℝ) :
    diracDist x ᵥ* P = P x := by
  ext y
  simp [Matrix.vecMul, dotProduct, diracDist_apply]

/-- Each row of a finite stochastic matrix is a probability distribution. -/
lemma isProbDist_row [Fintype X] {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (x : X) :
    IsProbDist (P x) :=
  ⟨fun y ↦ hP.nonneg x y, hP.row_sum x⟩

/-- Any function $\mu : X \to \mathbb{R}$ on a finite type decomposes as a linear combination of
Dirac point masses. -/
lemma sum_smul_diracDist [Fintype X] [DecidableEq X] (μ : X → ℝ) :
    ∑ x : X, μ x • diracDist x = μ := by
  ext y
  simp [Finset.sum_apply, diracDist_apply]

/-- The $L^2(X, \pi)$-adjoint matrix $P^\star$ of a matrix $P$ with respect to positive weights
$\pi$, defined entrywise by $P^\star(x, y) = \pi(x)^{-1} P(y, x) \pi(y)$. -/
noncomputable def adjointMatrix (P : Matrix X X ℝ) (π : X → ℝ) : Matrix X X ℝ :=
  P.reversedGenerator π

/-- Definitional unfolding of `adjointMatrix`. -/
lemma adjointMatrix_def (P : Matrix X X ℝ) (π : X → ℝ) :
    adjointMatrix P π = P.reversedGenerator π :=
  rfl

/-- Entrywise evaluation of `adjointMatrix`. -/
@[simp, grind =]
lemma adjointMatrix_apply (P : Matrix X X ℝ) (π : X → ℝ) (x y : X) :
    adjointMatrix P π x y = (π x)⁻¹ * P y x * π y :=
  rfl

/-- Detailed flux duality $\pi(x) P^\star(x, y) = \pi(y) P(y, x)$ whenever $\pi(x) \ne 0$. -/
lemma mul_adjointMatrix_apply {P : Matrix X X ℝ} {π : X → ℝ} {x : X} (hx : π x ≠ 0) (y : X) :
    π x * adjointMatrix P π x y = π y * P y x := by
  rw [adjointMatrix_apply]
  calc
    π x * ((π x)⁻¹ * P y x * π y) = (π x * (π x)⁻¹) * (P y x * π y) := by ring
    _ = π y * P y x := by rw [mul_inv_cancel₀ hx, one_mul, mul_comm]

/-- Hilbert-space adjoint identity $\langle P f, g \rangle_\pi = \langle f, P^\star g \rangle_\pi$
in $L^2(X, \pi)$ whenever $\pi$ vanishes nowhere. -/
theorem l2Inner_mulVec_eq_adjointMatrix [Fintype X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hπ : ∀ x, π x ≠ 0) (f g : X → ℝ) :
    l2Inner π (P *ᵥ f) g = l2Inner π f (adjointMatrix P π *ᵥ g) := by
  simp only [l2Inner_def, Matrix.mulVec, dotProduct]
  calc
    ∑ x : X, π x * ((∑ y : X, P x y * f y) * g x)
        = ∑ x : X, ∑ y : X, (π x * P x y) * (f y * g x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y : X, ∑ x : X, π y * (f y * (adjointMatrix P π y x * g x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          have h := mul_adjointMatrix_apply (P := P) (hπ y) x
          linear_combination -(f y * g x) * h
    _ = ∑ y : X, π y * (f y * ∑ x : X, adjointMatrix P π y x * g x) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- When $\pi > 0$ is stationary for a row-stochastic matrix $P$, its adjoint $P^\star$ is
row-stochastic. -/
theorem isStochasticMatrix_adjointMatrix [Fintype X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 < π x) :
    IsStochasticMatrix (adjointMatrix P π) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [adjointMatrix_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hπ x).le) (hP.nonneg y x)) (hπ y).le
  · have hsum : ∑ y : X, π x * adjointMatrix P π x y = π x := by
      simp_rw [mul_adjointMatrix_apply (P := P) (hπ x).ne']
      exact congrFun ((isStationaryMeasure_iff P π).mp hstat) x
    rw [← Finset.mul_sum] at hsum
    exact mul_left_cancel₀ (hπ x).ne' (hsum.trans (mul_one _).symm)

/-- A positive weight vector $\pi$ is stationary for $P^\star$ whenever every row of $P$ sums
to $1$. -/
theorem isStationaryMeasure_adjointMatrix [Fintype X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 < π x) :
    IsStationaryMeasure (adjointMatrix P π) π := by
  rw [isStationaryMeasure_iff]
  ext y
  simp only [Matrix.vecMul, dotProduct]
  calc
    ∑ x : X, π x * adjointMatrix P π x y = ∑ x : X, π y * P y x :=
      Finset.sum_congr rfl fun x _ ↦ mul_adjointMatrix_apply (hπ x).ne' y
    _ = π y * ∑ x : X, P y x := (Finset.mul_sum _ _ _).symm
    _ = π y := by rw [hP.row_sum y, mul_one]

/-- Taking the $L^2(\pi)$-adjoint twice recovers $P$ when $\pi$ vanishes nowhere. -/
@[simp]
lemma adjointMatrix_adjointMatrix {P : Matrix X X ℝ} {π : X → ℝ} (hπ : ∀ x, π x ≠ 0) :
    adjointMatrix (adjointMatrix P π) π = P := by
  ext x y
  rw [adjointMatrix_apply, adjointMatrix_apply]
  have hx : π x ≠ 0 := hπ x
  have hy : π y ≠ 0 := hπ y
  field_simp [hx, hy]

/-- Diagonal-conjugation identity: $P^\star = \mathrm{diag}(\pi)^{-1} P^{\mathsf{T}}
\mathrm{diag}(\pi)$. -/
lemma adjointMatrix_eq_diagonal_mul [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ) :
    adjointMatrix P π = Matrix.diagonal (fun x ↦ (π x)⁻¹) * Pᵀ * Matrix.diagonal π :=
  P.reversedGenerator_eq_diagonal_mul π

/-- The $L^2(\pi)$-adjoint reverses matrix multiplication:
$(P Q)^\star = Q^\star P^\star$ whenever $\pi$ vanishes nowhere. -/
lemma adjointMatrix_mul [Fintype X] (P Q : Matrix X X ℝ) {π : X → ℝ} (hπ : ∀ x, π x ≠ 0) :
    adjointMatrix (P * Q) π = adjointMatrix Q π * adjointMatrix P π := by
  ext x y
  rw [adjointMatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  calc
    (π x)⁻¹ * (∑ z : X, P y z * Q z x) * π y
        = ∑ z : X, ((π x)⁻¹ * Q z x * π z) * ((π z)⁻¹ * P y z * π y) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hz : π z ≠ 0 := hπ z
          field_simp [hz]
    _ = ∑ z : X, adjointMatrix Q π x z * adjointMatrix P π z y := rfl

/-- The $L^2(\pi)$-adjoint of the identity matrix is the identity matrix when $\pi$ vanishes
nowhere. -/
@[simp]
lemma adjointMatrix_one [DecidableEq X] {π : X → ℝ} (hπ : ∀ x, π x ≠ 0) :
    adjointMatrix (1 : Matrix X X ℝ) π = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [adjointMatrix_apply, inv_mul_cancel₀ (hπ x)]
  · simp [adjointMatrix_apply, hxy, Ne.symm hxy]

/-- The $L^2(\pi)$-adjoint commutes with natural-number matrix powers whenever $\pi$ vanishes
nowhere. -/
lemma adjointMatrix_pow [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ : ∀ x, π x ≠ 0) (n : ℕ) :
    adjointMatrix (P ^ n) π = (adjointMatrix P π) ^ n := by
  induction n with
  | zero => simp [adjointMatrix_one hπ]
  | succ n ih =>
    rw [pow_succ', pow_succ, adjointMatrix_mul _ _ hπ, ih]

/-- Linearity of `adjointMatrix`: subtraction. -/
lemma adjointMatrix_sub (P Q : Matrix X X ℝ) (π : X → ℝ) :
    adjointMatrix (P - Q) π = adjointMatrix P π - adjointMatrix Q π := by
  ext x y
  simp only [adjointMatrix_apply, Matrix.sub_apply]
  ring

/-- Linearity of `adjointMatrix`: scalar multiplication. -/
lemma adjointMatrix_smul (c : ℝ) (P : Matrix X X ℝ) (π : X → ℝ) :
    adjointMatrix (c • P) π = c • adjointMatrix P π := by
  ext x y
  simp only [adjointMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The $L^2(\pi)$-adjoint commutes with the continuous-time matrix exponential semigroup:
$(e^{t Q})^\star = e^{t Q^\star}$ whenever $\pi$ vanishes nowhere. -/
theorem adjointMatrix_exp_smul [Fintype X] [DecidableEq X] (Q : Matrix X X ℝ) {π : X → ℝ}
    (hπ : ∀ x, π x ≠ 0) (t : ℝ) :
    adjointMatrix (NormedSpace.exp (t • Q)) π =
      NormedSpace.exp (t • adjointMatrix Q π) := by
  have hL :
      HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ •
          adjointMatrix ((t • Q) ^ n) π)
        (adjointMatrix (NormedSpace.exp (t • Q)) π) := by
    let adjMap : Matrix X X ℝ →+ Matrix X X ℝ :=
      ⟨⟨fun A ↦ adjointMatrix A π, by ext x y; simp [adjointMatrix_apply]⟩,
        fun A B ↦ by ext x y; simp [adjointMatrix_apply]; ring⟩
    have hcont : Continuous adjMap := continuous_pi fun x ↦ continuous_pi fun y ↦
      (continuous_const.mul (continuous_apply_apply y x)).mul continuous_const
    open scoped Matrix.Norms.Operator in
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map adjMap hcont).congr_fun
      fun n ↦ ?_
    exact (adjointMatrix_smul (n.factorial : ℝ)⁻¹ ((t • Q) ^ n) π).symm
  have hR :
      HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • adjointMatrix Q π) ^ n)
        (NormedSpace.exp (t • adjointMatrix Q π)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • adjointMatrix Q π)
  refine hL.unique (hR.congr_fun fun n ↦ ?_)
  congr 1
  rw [adjointMatrix_pow (t • Q) hπ n, adjointMatrix_smul]

/-- The product $P P^\star$ is reversible with respect to $\pi$ whenever $\pi$ vanishes
nowhere. -/
theorem isReversibleMeasure_mul_adjointMatrix [Fintype X] (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ : ∀ x, π x ≠ 0) :
    IsReversibleMeasure (P * adjointMatrix P π) π := by
  intro x y
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz : π z ≠ 0 := hπ z
  rw [adjointMatrix_apply, adjointMatrix_apply]
  calc
    π x * (P x z * ((π z)⁻¹ * P y z * π y))
        = (π x * P x z * (π z)⁻¹) * (P y z * π y) := by ring
    _ = π y * (P y z * ((π z)⁻¹ * P x z * π x)) := by
          field_simp [hz]

/-- The product $P^\star P$ is reversible with respect to $\pi$ whenever $\pi$ vanishes
nowhere. -/
theorem isReversibleMeasure_adjointMatrix_mul [Fintype X] (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ : ∀ x, π x ≠ 0) :
    IsReversibleMeasure (adjointMatrix P π * P) π := by
  simpa [adjointMatrix_adjointMatrix hπ] using
    isReversibleMeasure_mul_adjointMatrix (adjointMatrix P π) hπ

/-- If every entry of $P$ is positive and $\pi > 0$, then every entry of $P P^\star$ is
positive. -/
lemma mul_adjointMatrix_pos [Fintype X] [Nonempty X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : ∀ x y, 0 < P x y) (hπ : ∀ x, 0 < π x) (x y : X) :
    0 < (P * adjointMatrix P π) x y := by
  rw [Matrix.mul_apply]
  refine Finset.sum_pos (fun z _ ↦ ?_) Finset.univ_nonempty
  rw [adjointMatrix_apply]
  exact mul_pos (hP x z) (mul_pos (mul_pos (inv_pos.mpr (hπ z)) (hP y z)) (hπ y))

end DiracAndAdjoint

/-! ### 2. Relative entropy (Kullback–Leibler divergence) -/

section RelativeEntropy

variable {X : Type*}

/-- Relative entropy (Kullback–Leibler divergence) $H(\mu \mid \pi) = \sum_x \mu(x)
\log(\mu(x) / \pi(x))$ on a finite type $X$, using Lean's convention $0 \log 0 = 0$. -/
noncomputable def relEntropy [Fintype X] (μ π : X → ℝ) : ℝ :=
  ∑ x : X, μ x * Real.log (μ x / π x)

/-- Definitional unfolding of `relEntropy`. -/
lemma relEntropy_def [Fintype X] (μ π : X → ℝ) :
    relEntropy μ π = ∑ x : X, μ x * Real.log (μ x / π x) :=
  rfl

/-- The relative entropy of any distribution with respect to itself vanishes. -/
@[simp]
lemma relEntropy_self [Fintype X] (π : X → ℝ) : relEntropy π π = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : π x = 0
  · simp [hx]
  · simp [div_self hx]

/-- Bridge to Mathlib's `InformationTheory.klDiv`: on a finite discrete measurable space,
`InformationTheory.klDiv` between the PMF measures of $\mu$ and a strictly positive $\pi$ equals
`ENNReal.ofReal (relEntropy μ π)`. -/
theorem klDiv_eq_ofReal_relEntropy [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {μ π : X → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    InformationTheory.klDiv hμ.toPMF.toMeasure hπ.toPMF.toMeasure =
      ENNReal.ofReal (relEntropy μ π) := by
  have hπ_ne : ∀ x : X, hπ.toPMF.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), IsProbDist.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (hπ_pos x)).ne'
  have hμ_real (x : X) : hμ.toPMF.toMeasure.real {x} = μ x := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ.nonneg x)]
  have hπ_real (x : X) : hπ.toPMF.toMeasure.real {x} = π x := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg x)]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hπ_ne, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hμ_real x, hπ_real x]

/-- Real-valued bridge to `InformationTheory.klDiv` for probability distributions with strictly
positive reference measure $\pi$. -/
theorem relEntropy_eq_toReal_klDiv [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {μ π : X → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    relEntropy μ π = (InformationTheory.klDiv hμ.toPMF.toMeasure hπ.toPMF.toMeasure).toReal := by
  have hkl :
      InformationTheory.klDiv hμ.toPMF.toMeasure hπ.toPMF.toMeasure =
        ENNReal.ofReal (relEntropy μ π) :=
    klDiv_eq_ofReal_relEntropy hμ hπ hπ_pos
  have hnn : 0 ≤ relEntropy μ π := by
    rw [relEntropy_def]
    have hklfun (x : X) :
        μ x * Real.log (μ x / π x) = π x * InformationTheory.klFun (μ x / π x) + (μ x - π x) := by
      rw [InformationTheory.klFun]
      have hpx : π x ≠ 0 := (hπ_pos x).ne'
      field_simp [hpx]
      ring
    simp_rw [hklfun, Finset.sum_add_distrib, Finset.sum_sub_distrib, hμ.sum_eq_one,
      hπ.sum_eq_one, sub_self, add_zero]
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (hπ_pos x).le
        (InformationTheory.klFun_nonneg (div_nonneg (hμ.nonneg x) (hπ_pos x).le))
  rw [hkl, ENNReal.toReal_ofReal hnn]

/-- **Gibbs' inequality**: the relative entropy $H(\mu \mid \pi)$ is nonnegative whenever $\mu$
and $\pi$ are probability distributions and $\pi$ is strictly positive everywhere. -/
theorem relEntropy_nonneg [Fintype X] {μ π : X → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : 0 ≤ relEntropy μ π := by
  let _ : MeasurableSpace X := ⊤
  rw [relEntropy_eq_toReal_klDiv hμ hπ hπ_pos]
  exact ENNReal.toReal_nonneg

/-- **Converse Gibbs' inequality**: for probability distributions $\mu$ and strictly positive $\pi$,
$H(\mu \mid \pi) = 0$ if and only if $\mu = \pi$. -/
theorem relEntropy_eq_zero_iff [Fintype X] {μ π : X → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : relEntropy μ π = 0 ↔ μ = π := by
  let _ : MeasurableSpace X := ⊤
  rw [relEntropy_eq_toReal_klDiv hμ hπ hπ_pos]
  have hne : InformationTheory.klDiv hμ.toPMF.toMeasure hπ.toPMF.toMeasure ≠ ⊤ := by
    rw [klDiv_eq_ofReal_relEntropy hμ hπ hπ_pos]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left hne, InformationTheory.klDiv_eq_zero_iff]
  constructor
  · intro h
    ext x
    have hx := congrArg (fun m : Measure X ↦ m.real {x}) h
    rwa [Measure.real, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, IsProbDist.toPMF_apply,
      ENNReal.toReal_ofReal (hμ.nonneg x), ENNReal.toReal_ofReal (hπ.nonneg x)] at hx
  · rintro rfl
    rfl

/-- Relative entropy $H(\mu \mid \pi)$ is strictly positive whenever $\mu \ne \pi$ and $\pi > 0$. -/
theorem relEntropy_pos_of_ne [Fintype X] {μ π : X → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (hne : μ ≠ π) : 0 < relEntropy μ π :=
  lt_of_le_of_ne (relEntropy_nonneg hμ hπ hπ_pos)
    (Ne.symm (mt (relEntropy_eq_zero_iff hμ hπ hπ_pos).mp hne))

/-- Continuity of $\mu \mapsto H(\mu \mid \pi)$ on $X \to \mathbb{R}$ when $\pi$ vanishes
nowhere. -/
theorem continuous_relEntropy [Fintype X] {π : X → ℝ} (hπ : ∀ x, π x ≠ 0) :
    Continuous (fun μ : X → ℝ ↦ relEntropy μ π) := by
  have hsplit : (fun μ : X → ℝ ↦ relEntropy μ π) =
      fun μ : X → ℝ ↦ ∑ x : X, (μ x * Real.log (μ x) - μ x * Real.log (π x)) := by
    funext μ
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : μ x = 0
    · simp [hx]
    · rw [Real.log_div hx (hπ x)]; ring
  rw [hsplit]
  refine continuous_finsetSum Finset.univ fun x _ ↦ ?_
  exact ((Real.continuous_mul_log).comp (continuous_apply x)).sub
    ((continuous_apply x).mul continuous_const)

/-- Relative entropy decreases under a stochastic matrix preserving $\pi$. -/
theorem relEntropy_vecMul_le [Fintype X] {P : Matrix X X ℝ} {μ π : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hμ : IsProbDist μ)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    relEntropy (μ ᵥ* P) π ≤ relEntropy μ π := by
  have hμP : IsProbDist (μ ᵥ* P) := hP.vecMul_isProbDist hμ
  have hrel (ν : X → ℝ) (hν : IsProbDist ν) :
      relEntropy ν π = ∑ y : X, π y * InformationTheory.klFun (ν y / π y) := by
    rw [relEntropy_def]
    have hpt (y : X) :
        ν y * Real.log (ν y / π y) = π y * InformationTheory.klFun (ν y / π y) + (ν y - π y) := by
      rw [InformationTheory.klFun]
      have hpy : π y ≠ 0 := (hπ_pos y).ne'
      field_simp [hpy]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, hν.sum_eq_one, hπ.sum_eq_one,
      sub_self, add_zero]
  rw [hrel (μ ᵥ* P) hμP, hrel μ hμ]
  have hjensen (y : X) :
      InformationTheory.klFun ((μ ᵥ* P) y / π y) ≤
        ∑ x : X, adjointMatrix P π y x * InformationTheory.klFun (μ x / π x) := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) InformationTheory.klFun :=
      InformationTheory.convexOn_klFun
    have hw_nn (x : X) (_ : x ∈ Finset.univ) : 0 ≤ adjointMatrix P π y x :=
      (isStochasticMatrix_adjointMatrix hP hstat hπ_pos).nonneg y x
    have hw_sum : ∑ x : X, adjointMatrix P π y x = 1 :=
      (isStochasticMatrix_adjointMatrix hP hstat hπ_pos).row_sum y
    have hmem (x : X) (_ : x ∈ Finset.univ) : μ x / π x ∈ Set.Ici (0 : ℝ) :=
      div_nonneg (hμ.nonneg x) (hπ_pos x).le
    have havg : ∑ x : X, adjointMatrix P π y x * (μ x / π x) = (μ ᵥ* P) y / π y := by
      simp only [Matrix.vecMul, dotProduct]
      have hpy : π y ≠ 0 := (hπ_pos y).ne'
      rw [eq_div_iff hpy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hadj : adjointMatrix P π y x * π y = π x * P x y := by
        have h := mul_adjointMatrix_apply (P := P) (hπ_pos y).ne' x
        linarith
      calc
        adjointMatrix P π y x * (μ x / π x) * π y
            = (μ x / π x) * (adjointMatrix P π y x * π y) := by ring
        _ = (μ x / π x) * (π x * P x y) := by rw [hadj]
        _ = μ x * P x y := by field_simp [(hπ_pos x).ne']
    have hj := ConvexOn.map_sum_le hconv hw_nn hw_sum hmem
    simpa only [smul_eq_mul, havg] using hj
  calc
    ∑ y : X, π y * InformationTheory.klFun ((μ ᵥ* P) y / π y)
        ≤ ∑ y : X, π y * ∑ x : X, adjointMatrix P π y x * InformationTheory.klFun (μ x / π x) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hjensen y) (hπ_pos y).le
    _ = ∑ x : X, (∑ y : X, π y * adjointMatrix P π y x) * InformationTheory.klFun (μ x / π x) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ x : X, π x * InformationTheory.klFun (μ x / π x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hst : ∑ y : X, π y * adjointMatrix P π y x = π x :=
            congrFun ((isStationaryMeasure_iff (adjointMatrix P π) π).mp
              (isStationaryMeasure_adjointMatrix hP hπ_pos)) x
          rw [hst]

end RelativeEntropy

/-! ### 3. 1-Wasserstein distance, finite couplings, and Kantorovich–Rubinstein duality -/

section WassersteinAndLipschitz

variable {X : Type*}

/-- A finite coupling matrix $\Gamma \in \mathbb{R}^{X \times X}$ between $\mu, \nu : X \to
\mathbb{R}$ has nonnegative entries, row sums $\mu$, and column sums $\nu$. -/
def IsCouplingMatrix [Fintype X] (Γ : Matrix X X ℝ) (μ ν : X → ℝ) : Prop :=
  (∀ x y, 0 ≤ Γ x y) ∧ (∀ x, ∑ y, Γ x y = μ x) ∧ (∀ y, ∑ x, Γ x y = ν y)

/-- Definitional unfolding of `IsCouplingMatrix`. -/
lemma isCouplingMatrix_def [Fintype X] (Γ : Matrix X X ℝ) (μ ν : X → ℝ) :
    IsCouplingMatrix Γ μ ν =
      ((∀ x y, 0 ≤ Γ x y) ∧ (∀ x, ∑ y, Γ x y = μ x) ∧ (∀ y, ∑ x, Γ x y = ν y)) :=
  rfl

/-- Characterization of `IsCouplingMatrix`. -/
@[simp, grind =]
lemma isCouplingMatrix_iff [Fintype X] (Γ : Matrix X X ℝ) (μ ν : X → ℝ) :
    IsCouplingMatrix Γ μ ν ↔
      (∀ x y, 0 ≤ Γ x y) ∧ (∀ x, ∑ y, Γ x y = μ x) ∧ (∀ y, ∑ x, Γ x y = ν y) :=
  Iff.rfl

lemma IsCouplingMatrix.nonneg [Fintype X] {Γ : Matrix X X ℝ} {μ ν : X → ℝ}
    (hΓ : IsCouplingMatrix Γ μ ν) (x y : X) : 0 ≤ Γ x y :=
  hΓ.1 x y

lemma IsCouplingMatrix.row_sum [Fintype X] {Γ : Matrix X X ℝ} {μ ν : X → ℝ}
    (hΓ : IsCouplingMatrix Γ μ ν) (x : X) : ∑ y, Γ x y = μ x :=
  hΓ.2.1 x

lemma IsCouplingMatrix.col_sum [Fintype X] {Γ : Matrix X X ℝ} {μ ν : X → ℝ}
    (hΓ : IsCouplingMatrix Γ μ ν) (y : X) : ∑ x, Γ x y = ν y :=
  hΓ.2.2 y

/-- Every finite coupling of a probability distribution defines a probability distribution on
$X \times X$. -/
lemma IsCouplingMatrix.isProbDist_prod [Fintype X] {Γ : Matrix X X ℝ} {μ ν : X → ℝ}
    (hΓ : IsCouplingMatrix Γ μ ν) (hμ : IsProbDist μ) :
    IsProbDist (fun p : X × X ↦ Γ p.1 p.2) := by
  refine ⟨fun p ↦ hΓ.nonneg p.1 p.2, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [hΓ.row_sum]
  exact hμ.sum_eq_one

/-- Product coupling $\Gamma(x, y) = \mu(x) \nu(y)$ of two finite probability distributions. -/
lemma isCouplingMatrix_prod [Fintype X] {μ ν : X → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsCouplingMatrix (Matrix.of fun x y ↦ μ x * ν y) μ ν :=
  ⟨fun x y ↦ mul_nonneg (hμ.nonneg x) (hν.nonneg y),
   fun x ↦ by simp [← Finset.mul_sum, hν.sum_eq_one],
   fun y ↦ by simp [← Finset.sum_mul, hμ.sum_eq_one]⟩

/-- Transpose of a coupling matrix swaps its marginals. -/
lemma IsCouplingMatrix.transpose [Fintype X] {Γ : Matrix X X ℝ} {μ ν : X → ℝ}
    (hΓ : IsCouplingMatrix Γ μ ν) : IsCouplingMatrix Γᵀ ν μ :=
  ⟨fun x y ↦ hΓ.nonneg y x, fun x ↦ hΓ.col_sum x, fun y ↦ hΓ.row_sum y⟩

/-- Diagonal coupling of a distribution with itself. -/
lemma isCouplingMatrix_diagonal [Fintype X] [DecidableEq X] {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    IsCouplingMatrix (Matrix.diagonal μ) μ μ := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · by_cases h : x = y
    · subst h; simp [Matrix.diagonal_apply_eq, hμ x]
    · simp [Matrix.diagonal_apply_ne, h]
  · rw [Finset.sum_eq_single x (fun y _ hy ↦ Matrix.diagonal_apply_ne μ hy.symm)
      (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    exact Matrix.diagonal_apply_eq μ x
  · rw [Finset.sum_eq_single y (fun x _ hx ↦ Matrix.diagonal_apply_ne μ hx)
      (fun hy ↦ absurd (Finset.mem_univ y) hy)]
    exact Matrix.diagonal_apply_eq μ y

/-- Unique coupling between Dirac point masses at $x$ and $y$. -/
lemma isCouplingMatrix_diracDist [Fintype X] [DecidableEq X] (x y : X) :
    IsCouplingMatrix (Matrix.of fun u v ↦ diracDist x u * diracDist y v)
      (diracDist x) (diracDist y) :=
  isCouplingMatrix_prod (isProbDist_diracDist x) (isProbDist_diracDist y)

/-- Linear combination of coupling matrices with nonnegative weights couples the corresponding
linear combinations of marginals. -/
lemma isCouplingMatrix_sum [Fintype X] {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {Γ : ι → Matrix X X ℝ} {μ ν : ι → X → ℝ}
    (hΓ : ∀ i ∈ s, IsCouplingMatrix (Γ i) (μ i) (ν i)) :
    IsCouplingMatrix (∑ i ∈ s, w i • Γ i) (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) ((hΓ i hi).nonneg x y)
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.mul_sum, (hΓ i hi).row_sum x]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.mul_sum, (hΓ i hi).col_sum y]

/-- Bridge from `IsCouplingMatrix` to `TauCeti.IsCoupling` on finite discrete measurable spaces. -/
theorem isCoupling_toPMF_of_isCouplingMatrix [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {Γ : Matrix X X ℝ} {μ ν : X → ℝ}
    (hΓ : IsCouplingMatrix Γ μ ν) (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    TauCeti.IsCoupling (hΓ.isProbDist_prod hμ).toPMF.toMeasure
      hμ.toPMF.toMeasure hν.toPMF.toMeasure := by
  let π := (hΓ.isProbDist_prod hμ).toPMF.toMeasure
  refine ⟨Measure.ext_iff_singleton.mpr fun x ↦ ?_, Measure.ext_iff_singleton.mpr fun y ↦ ?_⟩
  · rw [Measure.fst_apply (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), IsProbDist.toPMF_apply]
    have hset : Prod.fst ⁻¹' {x} = ⋃ y : X, ({(x, y)} : Set (X × X)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hset, measure_iUnion (fun y₁ y₂ hne ↦ by simp [hne]) (fun _ ↦ MeasurableSet.singleton _),
      tsum_fintype]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hΓ.nonneg x y), hΓ.row_sum x]
  · rw [Measure.snd_apply (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply]
    have hset : Prod.snd ⁻¹' {y} = ⋃ x : X, ({(x, y)} : Set (X × X)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hset, measure_iUnion (fun x₁ x₂ hne ↦ by simp [hne]) (fun _ ↦ MeasurableSet.singleton _),
      tsum_fintype]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hΓ.nonneg x y), hΓ.col_sum y]

/-- Bridge from `TauCeti.IsCoupling` to `IsCouplingMatrix` on finite discrete measurable spaces. -/
theorem isCouplingMatrix_of_isCoupling [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {π : Measure (X × X)} {μ ν : X → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (hπ : TauCeti.IsCoupling π hμ.toPMF.toMeasure hν.toPMF.toMeasure) :
    IsCouplingMatrix (Matrix.of fun x y ↦ π.real {(x, y)}) μ ν := by
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine ⟨fun _ _ ↦ measureReal_nonneg, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hμx : hμ.toPMF.toMeasure.real {x} = μ x := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ.nonneg x)]
    rw [← hμx, ← hπ.fst_eq, Measure.real, Measure.fst_apply (measurableSet_singleton x)]
    have hset : Prod.fst ⁻¹' {x} = ⋃ y : X, ({(x, y)} : Set (X × X)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hset, measure_iUnion (fun y₁ y₂ hne ↦ by simp [hne]) (fun _ ↦ MeasurableSet.singleton _),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  · have hνy : hν.toPMF.toMeasure.real {y} = ν y := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hν.nonneg y)]
    rw [← hνy, ← hπ.snd_eq, Measure.real, Measure.snd_apply (measurableSet_singleton y)]
    have hset : Prod.snd ⁻¹' {y} = ⋃ x : X, ({(x, y)} : Set (X × X)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hset, measure_iUnion (fun x₁ x₂ hne ↦ by simp [hne]) (fun _ ↦ MeasurableSet.singleton _),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl

/-- The $1$-Wasserstein (Kantorovich–Rubinstein) distance $W(\mu, \nu)$ between finite probability
distributions $\mu, \nu$ on a finite metric space $X$, defined via `TauCeti.wassersteinEDist 1`.
Returns `0` when either input is not a probability distribution. -/
noncomputable def wassersteinDist [Fintype X] [MetricSpace X] (μ ν : X → ℝ) : ℝ := by
  classical
  let _ : MeasurableSpace X := ⊤
  exact if h : IsProbDist μ ∧ IsProbDist ν then
    (TauCeti.wassersteinEDist 1 h.1.toPMF.toMeasure h.2.toPMF.toMeasure).toReal
  else 0

/-- Definitional unfolding of `wassersteinDist` for probability distributions. -/
lemma wassersteinDist_eq_toReal_wassersteinEDist [Fintype X] [MetricSpace X] [m : MeasurableSpace X]
    [hm_disc : DiscreteMeasurableSpace X] {μ ν : X → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    wassersteinDist μ ν =
      (TauCeti.wassersteinEDist 1 hμ.toPMF.toMeasure hν.toPMF.toMeasure).toReal := by
  have hm : m = ⊤ := eq_top_iff.mpr fun s _ ↦ MeasurableSet.of_discrete
  clear hm_disc
  subst hm
  rw [wassersteinDist, dite_eq_left ⟨hμ, hν⟩]

/-- Every finite probability distribution has finite $1$-Wasserstein distance to any other. -/
lemma wassersteinEDist_one_ne_top [Fintype X] [MetricSpace X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {μ ν : X → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    TauCeti.wassersteinEDist 1 hμ.toPMF.toMeasure hν.toPMF.toMeasure ≠ ⊤ := by
  have hprod : TauCeti.IsCoupling (hμ.toPMF.toMeasure.prod hν.toPMF.toMeasure)
      hμ.toPMF.toMeasure hν.toPMF.toMeasure :=
    TauCeti.isCoupling_prod _ _
  refine ne_top_of_le_ne_top ?_ (TauCeti.wassersteinEDist_le hprod 1)
  have hb : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : X × X, edist z.1 z.2 ≤ C := by
    by_cases hne : Nonempty X
    · obtain ⟨z₀, -, hz₀⟩ := Finset.exists_max_image (Finset.univ : Finset (X × X))
        (fun z ↦ dist z.1 z.2) Finset.univ_nonempty
      refine ⟨ENNReal.ofReal (dist z₀.1 z₀.2), ENNReal.ofReal_ne_top, fun z ↦ ?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hz₀ z (Finset.mem_univ z))
    · exact ⟨0, by simp, fun z ↦ (hne ⟨z.1⟩).elim⟩
  obtain ⟨C, hCtop, hC⟩ := hb
  rw [eLpNorm_one_eq_lintegral_eNorm (Measurable.of_discrete.aestronglyMeasurable)]
  refine ne_top_of_le_ne_top hCtop ?_
  calc
    ∫⁻ z : X × X, ‖edist z.1 z.2‖ₑ ∂(hμ.toPMF.toMeasure.prod hν.toPMF.toMeasure)
        ≤ ∫⁻ _ : X × X, C ∂(hμ.toPMF.toMeasure.prod hν.toPMF.toMeasure) :=
          lintegral_mono fun z ↦ by simpa using hC z
    _ = C := by rw [lintegral_const, measure_univ, mul_one]

/-- Cost identity: for a coupling matrix $\Gamma$ of $\mu$ and $\nu$, the $L^1$ norm of `edist`
against the associated coupling measure equals `ENNReal.ofReal (∑ x, ∑ y, Γ x y * dist x y)`. -/
private lemma eLpNorm_one_edist_coupling [Fintype X] [MetricSpace X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {Γ : Matrix X X ℝ} {μ ν : X → ℝ}
    (hΓ : IsCouplingMatrix Γ μ ν) (hμ : IsProbDist μ) :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 (hΓ.isProbDist_prod hμ).toPMF.toMeasure =
      ENNReal.ofReal (∑ x : X, ∑ y : X, Γ x y * dist x y) := by
  rw [eLpNorm_one_eq_lintegral_eNorm (Measurable.of_discrete.aestronglyMeasurable)]
  simp_rw [eNorm_eq_self]
  rw [lintegral_fintype]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply]
  rw [Fintype.sum_prod_type]
  have hpt (x y : X) :
      edist x y * ENNReal.ofReal (Γ x y) = ENNReal.ofReal (Γ x y * dist x y) := by
    rw [edist_dist, ← ENNReal.ofReal_mul dist_nonneg, mul_comm]
  simp_rw [hpt]
  have hrow (x : X) :
      ∑ y : X, ENNReal.ofReal (Γ x y * dist x y) = ENNReal.ofReal (∑ y : X, Γ x y * dist x y) :=
    (ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (hΓ.nonneg x y) dist_nonneg)).symm
  simp_rw [hrow]
  exact (ENNReal.ofReal_sum_of_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hΓ.nonneg x y) dist_nonneg).symm

/-- Any coupling matrix gives an upper bound on `wassersteinDist μ ν`. -/
theorem wassersteinDist_le_of_isCouplingMatrix [Fintype X] [MetricSpace X] {Γ : Matrix X X ℝ}
    {μ ν : X → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) (hΓ : IsCouplingMatrix Γ μ ν) :
    wassersteinDist μ ν ≤ ∑ x : X, ∑ y : X, Γ x y * dist x y := by
  let _ : MeasurableSpace X := ⊤
  rw [wassersteinDist_eq_toReal_wassersteinEDist hμ hν]
  refine ENNReal.toReal_le_of_le_ofReal
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hΓ.nonneg _ _) dist_nonneg) ?_
  calc
    TauCeti.wassersteinEDist 1 hμ.toPMF.toMeasure hν.toPMF.toMeasure
        ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1
            (hΓ.isProbDist_prod hμ).toPMF.toMeasure :=
          TauCeti.wassersteinEDist_le (isCoupling_toPMF_of_isCouplingMatrix hΓ hμ hν) 1
    _ = ENNReal.ofReal (∑ x : X, ∑ y : X, Γ x y * dist x y) :=
          eLpNorm_one_edist_coupling hΓ hμ

/-- Attainment of `wassersteinDist μ ν` by an optimal finite coupling matrix. -/
theorem exists_isCouplingMatrix_wassersteinDist [Fintype X] [MetricSpace X] {μ ν : X → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    ∃ Γ : Matrix X X ℝ, IsCouplingMatrix Γ μ ν ∧
      ∑ x : X, ∑ y : X, Γ x y * dist x y = wassersteinDist μ ν := by
  let _ : MeasurableSpace X := ⊤
  have _ : BorelSpace X := ⟨borel_eq_top_of_discrete.symm⟩
  have _ : PolishSpace X := inferInstance
  obtain ⟨π, hπ, hπval⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top hμ.toPMF.toMeasure hν.toPMF.toMeasure
    ⟨_, TauCeti.isCoupling_prod _ _⟩
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let Γ : Matrix X X ℝ := Matrix.of fun x y ↦ π.real {(x, y)}
  refine ⟨Γ, isCouplingMatrix_of_isCoupling hμ hν hπ, ?_⟩
  rw [wassersteinDist_eq_toReal_wassersteinEDist hμ hν, ← hπval,
    eLpNorm_one_eq_lintegral_eNorm (Measurable.of_discrete.aestronglyMeasurable)]
  simp_rw [eNorm_eq_self]
  rw [lintegral_fintype, Fintype.sum_prod_type]
  have hsum :
      ∑ x : X, ∑ y : X, edist x y * π {(x, y)} =
        ENNReal.ofReal (∑ x : X, ∑ y : X, Γ x y * dist x y) := by
    have hpt (x y : X) :
        edist x y * π {(x, y)} = ENNReal.ofReal (Γ x y * dist x y) := by
      dsimp [Γ]
      rw [edist_dist, ENNReal.ofReal_mul measureReal_nonneg,
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top π {(x, y)}), mul_comm]
    simp_rw [hpt]
    have hrow (x : X) :
        ∑ y : X, ENNReal.ofReal (Γ x y * dist x y) = ENNReal.ofReal (∑ y : X, Γ x y * dist x y) :=
      (ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
        mul_nonneg (by dsimp [Γ]; exact measureReal_nonneg) dist_nonneg)).symm
    simp_rw [hrow]
    exact (ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦
        mul_nonneg (by dsimp [Γ]; exact measureReal_nonneg) dist_nonneg).symm
  rw [hsum]
  exact (ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by dsimp [Γ]; exact measureReal_nonneg) dist_nonneg)).symm

/-- Lower bound for `wassersteinDist μ ν` via all finite coupling matrices. -/
theorem le_wassersteinDist_of_forall [Fintype X] [MetricSpace X] {μ ν : X → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) {a : ℝ}
    (ha : ∀ Γ : Matrix X X ℝ, IsCouplingMatrix Γ μ ν → a ≤ ∑ x : X, ∑ y : X, Γ x y * dist x y) :
    a ≤ wassersteinDist μ ν := by
  obtain ⟨Γ, hΓ, hval⟩ := exists_isCouplingMatrix_wassersteinDist hμ hν
  exact hval ▸ ha Γ hΓ

/-- Coupling-matrix characterization of `wassersteinDist` as an infimum. -/
theorem wassersteinDist_eq_sInf [Fintype X] [MetricSpace X] {μ ν : X → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    wassersteinDist μ ν =
      sInf {c : ℝ | ∃ Γ : Matrix X X ℝ, IsCouplingMatrix Γ μ ν ∧
        c = ∑ x : X, ∑ y : X, Γ x y * dist x y} := by
  obtain ⟨Γ₀, hΓ₀, hval⟩ := exists_isCouplingMatrix_wassersteinDist hμ hν
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, Γ₀, hΓ₀, rfl⟩ ?_
    rintro c ⟨Γ, hΓ, rfl⟩
    exact wassersteinDist_le_of_isCouplingMatrix hμ hν hΓ
  · refine csInf_le ⟨0, ?_⟩ ⟨Γ₀, hΓ₀, hval.symm⟩
    rintro c ⟨Γ, hΓ, rfl⟩
    exact Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hΓ.nonneg _ _) dist_nonneg

/-- Nonnegativity of `wassersteinDist`. -/
lemma wassersteinDist_nonneg [Fintype X] [MetricSpace X] (μ ν : X → ℝ) :
    0 ≤ wassersteinDist μ ν := by
  by_cases h : IsProbDist μ ∧ IsProbDist ν
  · rw [wassersteinDist, dite_eq_left h]
    exact ENNReal.toReal_nonneg
  · rw [wassersteinDist, dite_eq_right h]

/-- Symmetry of `wassersteinDist`. -/
lemma wassersteinDist_comm [Fintype X] [MetricSpace X] (μ ν : X → ℝ) :
    wassersteinDist μ ν = wassersteinDist ν μ := by
  by_cases h : IsProbDist μ ∧ IsProbDist ν
  · let _ : MeasurableSpace X := ⊤
    rw [wassersteinDist_eq_toReal_wassersteinEDist h.1 h.2,
      wassersteinDist_eq_toReal_wassersteinEDist h.2 h.1,
      TauCeti.wassersteinEDist_comm Measurable.of_discrete]
  · have h' : ¬ (IsProbDist ν ∧ IsProbDist μ) := fun h' ↦ h ⟨h'.2, h'.1⟩
    rw [wassersteinDist, dite_eq_right h, wassersteinDist, dite_eq_right h']

/-- Self-distance vanishes: $W(\mu, \mu) = 0$. -/
@[simp]
lemma wassersteinDist_self [Fintype X] [MetricSpace X] (μ : X → ℝ) :
    wassersteinDist μ μ = 0 := by
  by_cases h : IsProbDist μ
  · let _ : MeasurableSpace X := ⊤
    rw [wassersteinDist_eq_toReal_wassersteinEDist h h, TauCeti.wassersteinEDist_self,
      ENNReal.toReal_zero]
  · rw [wassersteinDist, dite_eq_right (fun h' ↦ h h'.1)]

/-- Separation of probability distributions: $W(\mu, \nu) = 0 \iff \mu = \nu$. -/
theorem wassersteinDist_eq_zero_iff [Fintype X] [MetricSpace X] {μ ν : X → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    wassersteinDist μ ν = 0 ↔ μ = ν := by
  let _ : MeasurableSpace X := ⊤
  have _ : BorelSpace X := ⟨borel_eq_top_of_discrete.symm⟩
  have _ : PolishSpace X := inferInstance
  rw [wassersteinDist_eq_toReal_wassersteinEDist hμ hν, ENNReal.toReal_eq_zero_iff,
    or_iff_left (wassersteinEDist_one_ne_top hμ hν),
    TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top]
  constructor
  · intro h
    ext x
    have hx := congrArg (fun m : Measure X ↦ m.real {x}) h
    rwa [Measure.real, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, IsProbDist.toPMF_apply,
      ENNReal.toReal_ofReal (hμ.nonneg x), ENNReal.toReal_ofReal (hν.nonneg x)] at hx
  · rintro rfl
    rfl

/-- Triangle inequality for `wassersteinDist`. -/
theorem wassersteinDist_triangle [Fintype X] [MetricSpace X] {μ ρ ν : X → ℝ}
    (hμ : IsProbDist μ) (hρ : IsProbDist ρ) (hν : IsProbDist ν) :
    wassersteinDist μ ν ≤ wassersteinDist μ ρ + wassersteinDist ρ ν := by
  let _ : MeasurableSpace X := ⊤
  rw [wassersteinDist_eq_toReal_wassersteinEDist hμ hν,
    wassersteinDist_eq_toReal_wassersteinEDist hμ hρ,
    wassersteinDist_eq_toReal_wassersteinEDist hρ hν,
    ← ENNReal.toReal_add (wassersteinEDist_one_ne_top hμ hρ) (wassersteinEDist_one_ne_top hρ hν)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨wassersteinEDist_one_ne_top hμ hρ, wassersteinEDist_one_ne_top hρ hν⟩)
    (TauCeti.wassersteinEDist_triangle Measurable.of_discrete le_rfl
      hμ.toPMF.toMeasure hρ.toPMF.toMeasure hν.toPMF.toMeasure)

/-- Exact $1$-Wasserstein distance between two Dirac masses: $W(\delta_x, \delta_y) = d(x, y)$. -/
@[simp]
lemma wassersteinDist_diracDist [Fintype X] [MetricSpace X] [DecidableEq X] (x y : X) :
    wassersteinDist (diracDist x) (diracDist y) = dist x y := by
  refine le_antisymm ?_ ?_
  · refine (wassersteinDist_le_of_isCouplingMatrix (isProbDist_diracDist x)
      (isProbDist_diracDist y) (isCouplingMatrix_diracDist x y)).trans_eq ?_
    simp [diracDist_apply]
  · refine le_wassersteinDist_of_forall (isProbDist_diracDist x) (isProbDist_diracDist y)
      fun Γ hΓ ↦ ?_
    have hxy : Γ x y = 1 := by
      have h2 : ∑ v, Γ x v = 1 := by rw [hΓ.row_sum x, diracDist_self]
      have hrest : ∀ v ≠ y, Γ x v = 0 := fun v hv ↦ by
        have hcol := hΓ.col_sum v
        rw [diracDist_of_ne hv] at hcol
        exact le_antisymm ((Finset.single_le_sum (fun u _ ↦ hΓ.nonneg u v)
          (Finset.mem_univ x)).trans_eq hcol) (hΓ.nonneg x v)
      rw [← Finset.add_sum_erase _ (fun v ↦ Γ x v) (Finset.mem_univ y),
        Finset.sum_eq_zero (fun v hv ↦ hrest v (Finset.ne_of_mem_erase hv)), add_zero] at h2
      exact h2
    calc
      dist x y = Γ x y * dist x y := by rw [hxy, one_mul]
      _ ≤ ∑ v, Γ x v * dist x v :=
          Finset.single_le_sum (f := fun v ↦ Γ x v * dist x v)
            (fun v _ ↦ mul_nonneg (hΓ.nonneg x v) dist_nonneg) (Finset.mem_univ y)
      _ ≤ ∑ u, ∑ v, Γ u v * dist u v :=
          Finset.single_le_sum (f := fun u ↦ ∑ v, Γ u v * dist u v)
            (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hΓ.nonneg u v) dist_nonneg)
            (Finset.mem_univ x)

/-- Convexity of `wassersteinDist` with respect to finite convex combinations of marginals. -/
theorem wassersteinDist_sum_le [Fintype X] [MetricSpace X] {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hwsum : ∑ i ∈ s, w i = 1)
    {μ ν : ι → X → ℝ} (hμ : ∀ i ∈ s, IsProbDist (μ i)) (hν : ∀ i ∈ s, IsProbDist (ν i)) :
    wassersteinDist (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) ≤
      ∑ i ∈ s, w i * wassersteinDist (μ i) (ν i) := by
  have hμsum : IsProbDist (∑ i ∈ s, w i • μ i) := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) ((hμ i hi).nonneg x)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc
        ∑ i ∈ s, ∑ x : X, w i * μ i x
            = ∑ i ∈ s, w i * ∑ x : X, μ i x :=
              Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ s, w i := Finset.sum_congr rfl fun i hi ↦ by rw [(hμ i hi).sum_eq_one, mul_one]
        _ = 1 := hwsum
  have hνsum : IsProbDist (∑ i ∈ s, w i • ν i) := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) ((hν i hi).nonneg x)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc
        ∑ i ∈ s, ∑ x : X, w i * ν i x
            = ∑ i ∈ s, w i * ∑ x : X, ν i x :=
              Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ s, w i := Finset.sum_congr rfl fun i hi ↦ by rw [(hν i hi).sum_eq_one, mul_one]
        _ = 1 := hwsum
  classical
  have hopt : ∀ i : ι, ∃ Γ : Matrix X X ℝ,
      i ∈ s → IsCouplingMatrix Γ (μ i) (ν i) ∧
        ∑ x : X, ∑ y : X, Γ x y * dist x y = wassersteinDist (μ i) (ν i) := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨Γ, hΓ, hval⟩ := exists_isCouplingMatrix_wassersteinDist (hμ i hi) (hν i hi)
      exact ⟨Γ, fun _ ↦ ⟨hΓ, hval⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose Γ hΓprop using hopt
  have hcoup : IsCouplingMatrix (∑ i ∈ s, w i • Γ i) (∑ i ∈ s, w i • μ i)
      (∑ i ∈ s, w i • ν i) :=
    isCouplingMatrix_sum s hw fun i hi ↦ (hΓprop i hi).1
  refine (wassersteinDist_le_of_isCouplingMatrix hμsum hνsum hcoup).trans_eq ?_
  calc
    ∑ x : X, ∑ y : X, (∑ i ∈ s, w i • Γ i) x y * dist x y
        = ∑ x : X, ∑ y : X, ∑ i ∈ s, w i * (Γ i x y * dist x y) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ x : X, ∑ i ∈ s, ∑ y : X, w i * (Γ i x y * dist x y) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ i ∈ s, ∑ x : X, ∑ y : X, w i * (Γ i x y * dist x y) := Finset.sum_comm
    _ = ∑ i ∈ s, w i * ∑ x : X, ∑ y : X, Γ i x y * dist x y := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i ∈ s, w i * wassersteinDist (μ i) (ν i) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(hΓprop i hi).2]

/-- Lipschitz seminorm $\mathrm{lip}(f) = \sup_{x \ne y} \frac{|f(x) - f(y)|}{d(x, y)}$ of a
real observable $f : X \to \mathbb{R}$, taking value `0` on subsingleton spaces. -/
noncomputable def lipConst [MetricSpace X] (f : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, x ≠ y ∧ r = |f x - f y| / dist x y}

/-- Definitional unfolding of `lipConst`. -/
lemma lipConst_def [MetricSpace X] (f : X → ℝ) :
    lipConst f = sSup {r : ℝ | ∃ x y : X, x ≠ y ∧ r = |f x - f y| / dist x y} :=
  rfl

private lemma bddAbove_lipConst_set [Finite X] [MetricSpace X] (f : X → ℝ) :
    BddAbove {r : ℝ | ∃ x y : X, x ≠ y ∧ r = |f x - f y| / dist x y} := by
  have _ := Fintype.ofFinite X
  have hsub : {r : ℝ | ∃ x y : X, x ≠ y ∧ r = |f x - f y| / dist x y} ⊆
      (fun p : X × X ↦ |f p.1 - f p.2| / dist p.1 p.2) '' Set.univ := by
    rintro r ⟨x, y, _, rfl⟩
    exact ⟨(x, y), Set.mem_univ _, rfl⟩
  exact (Set.toFinite _).bddAbove.mono hsub

/-- Nonnegativity of `lipConst`. -/
lemma lipConst_nonneg [Finite X] [MetricSpace X] (f : X → ℝ) : 0 ≤ lipConst f := by
  by_cases hne : ∃ x y : X, x ≠ y
  · obtain ⟨x, y, hxy⟩ := hne
    have h0 : 0 ≤ |f x - f y| / dist x y := by positivity
    exact h0.trans (le_csSup (bddAbove_lipConst_set f) ⟨x, y, hxy, rfl⟩)
  · have hempty : {r : ℝ | ∃ x y : X, x ≠ y ∧ r = |f x - f y| / dist x y} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, y, hxy, _⟩; exact hne ⟨x, y, hxy⟩
    simp [lipConst_def, hempty]

/-- Every constant function has zero Lipschitz seminorm. -/
@[simp]
lemma lipConst_const [MetricSpace X] (c : ℝ) : lipConst (fun _ : X ↦ c) = 0 := by
  by_cases hne : ∃ x y : X, x ≠ y
  · have hset : {r : ℝ | ∃ x y : X, x ≠ y ∧ r = |(fun _ : X ↦ c) x - (fun _ : X ↦ c) y| /
        dist x y} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, sub_self, abs_zero, zero_div, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, _, hr⟩ ↦ hr, fun hr ↦ let ⟨x, y, hxy⟩ := hne; ⟨x, y, hxy, hr⟩⟩
    rw [lipConst_def, hset, csSup_singleton]
  · have hset : {r : ℝ | ∃ x y : X, x ≠ y ∧ r = |(fun _ : X ↦ c) x - (fun _ : X ↦ c) y| /
        dist x y} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, y, hxy, _⟩; exact hne ⟨x, y, hxy⟩
    rw [lipConst_def, hset, Real.sSup_empty]

/-- Pointwise Lipschitz bound $|f(x) - f(y)| \le \mathrm{lip}(f) \, d(x, y)$. -/
lemma abs_sub_le_lipConst_mul_dist [Finite X] [MetricSpace X] (f : X → ℝ) (x y : X) :
    |f x - f y| ≤ lipConst f * dist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hle : |f x - f y| / dist x y ≤ lipConst f :=
      le_csSup (bddAbove_lipConst_set f) ⟨x, y, hxy, rfl⟩
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mp hle

/-- Characterization of `lipConst f ≤ C` for `0 ≤ C`. -/
lemma lipConst_le_iff [Finite X] [MetricSpace X] {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    lipConst f ≤ C ↔ ∀ x y : X, |f x - f y| ≤ C * dist x y := by
  constructor
  · intro h x y
    exact (abs_sub_le_lipConst_mul_dist f x y).trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  · intro h
    by_cases hne : ∃ x y : X, x ≠ y
    · refine csSup_le (let ⟨x, y, hxy⟩ := hne; ⟨_, x, y, hxy, rfl⟩) ?_
      rintro r ⟨x, y, hxy, rfl⟩
      exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (h x y)
    · have hempty : {r : ℝ | ∃ x y : X, x ≠ y ∧ r = |f x - f y| / dist x y} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, y, hxy, _⟩; exact hne ⟨x, y, hxy⟩
      simpa [lipConst_def, hempty] using hC

/-- Equivalence between `lipConst f ≤ K` and Mathlib's `LipschitzWith`. -/
lemma lipConst_le_iff_lipschitzWith [Finite X] [MetricSpace X] (f : X → ℝ) (K : ℝ≥0) :
    lipConst f ≤ K ↔ LipschitzWith K f := by
  rw [lipConst_le_iff K.coe_nonneg, lipschitzWith_iff_dist_le_mul]
  simp only [Real.dist_eq]

/-- `lipConst` vanishes if and only if $f$ is constant. -/
lemma lipConst_eq_zero_iff [Finite X] [MetricSpace X] (f : X → ℝ) :
    lipConst f = 0 ↔ ∀ x y : X, f x = f y := by
  constructor
  · intro h x y
    have h0 := abs_sub_le_lipConst_mul_dist f x y
    rw [h, zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
    exact h0
  · intro h
    refine le_antisymm ((lipConst_le_iff le_rfl).mpr fun x y ↦ ?_) (lipConst_nonneg f)
    simp [h x y]

/-- `lipConst` is homogeneous under absolute scaling: `lipConst (c • f) = |c| * lipConst f`. -/
lemma lipConst_smul [Finite X] [MetricSpace X] (c : ℝ) (f : X → ℝ) :
    lipConst (c • f) = |c| * lipConst f := by
  refine le_antisymm ((lipConst_le_iff (mul_nonneg (abs_nonneg c) (lipConst_nonneg f))).mpr
    fun x y ↦ ?_) ?_
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_lipConst_mul_dist f x y) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simpa using lipConst_nonneg (0 : X → ℝ)
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, div_eq_inv_mul]
      refine (lipConst_le_iff (mul_nonneg (inv_nonneg.mpr hpos.le)
        (lipConst_nonneg (c • f)))).mpr fun x y ↦ ?_
      have h1 := abs_sub_le_lipConst_mul_dist (c • f) x y
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul] at h1
      calc
        |f x - f y| = |c|⁻¹ * (|c| * |f x - f y|) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ |c|⁻¹ * (lipConst (c • f) * dist x y) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
        _ = (|c|⁻¹ * lipConst (c • f)) * dist x y := by ring

/-- Dual Lipschitz bound: $|\sum_x \mu(x) f(x) - \sum_x \nu(x) f(x)| \le
\mathrm{lip}(f) \, W(\mu, \nu)$. -/
theorem abs_sum_mul_sub_sum_mul_le_lipConst_mul_wassersteinDist [Fintype X] [MetricSpace X]
    {μ ν : X → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) (f : X → ℝ) :
    |∑ x : X, μ x * f x - ∑ x : X, ν x * f x| ≤ lipConst f * wassersteinDist μ ν := by
  obtain ⟨Γ, hΓ, hval⟩ := exists_isCouplingMatrix_wassersteinDist hμ hν
  rw [← hval]
  have hdiff : ∑ x : X, μ x * f x - ∑ y : X, ν y * f y =
      ∑ x : X, ∑ y : X, Γ x y * (f x - f y) := by
    have h1 : ∑ x : X, μ x * f x = ∑ x : X, ∑ y : X, Γ x y * f x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_mul, hΓ.row_sum x]
    have h2 : ∑ y : X, ν y * f y = ∑ x : X, ∑ y : X, Γ x y * f y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, hΓ.col_sum y]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hdiff, Finset.mul_sum]
  calc
    |∑ x : X, ∑ y : X, Γ x y * (f x - f y)|
        ≤ ∑ x : X, |∑ y : X, Γ x y * (f x - f y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, ∑ y : X, |Γ x y * (f x - f y)| :=
          Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : X, ∑ y : X, Γ x y * |f x - f y| := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hΓ.nonneg x y)]
    _ ≤ ∑ x : X, ∑ y : X, Γ x y * (lipConst f * dist x y) := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (abs_sub_le_lipConst_mul_dist f x y) (hΓ.nonneg x y)
    _ = ∑ x : X, lipConst f * ∑ y : X, Γ x y * dist x y := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Kantorovich–Rubinstein duality**: on a finite metric space, $W(\mu, \nu) =
\sup \{ \sum_x (\mu(x) - \nu(x)) f(x) \mid \mathrm{lip}(f) \le 1 \}$. -/
theorem wassersteinDist_eq_sSup_lip [Fintype X] [MetricSpace X] {μ ν : X → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    wassersteinDist μ ν =
      sSup {r : ℝ | ∃ f : X → ℝ, lipConst f ≤ 1 ∧ r = ∑ x : X, μ x * f x - ∑ x : X, ν x * f x} := by
  let _ : MeasurableSpace X := ⊤
  have _ : BorelSpace X := ⟨borel_eq_top_of_discrete.symm⟩
  have _ : CompactSpace X := Finite.compactSpace
  have _ : Nonempty X := hμ.nonempty
  have hKR := TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace
    (μ := hμ.toPMF.toMeasure) (ν := hν.toPMF.toMeasure)
  have hb : BddAbove {r : ℝ | ∃ f : X → ℝ, lipConst f ≤ 1 ∧
      r = ∑ x : X, μ x * f x - ∑ x : X, ν x * f x} := by
    refine ⟨wassersteinDist μ ν, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    calc
      ∑ x : X, μ x * f x - ∑ x : X, ν x * f x
          ≤ |∑ x : X, μ x * f x - ∑ x : X, ν x * f x| := le_abs_self _
      _ ≤ lipConst f * wassersteinDist μ ν :=
          abs_sum_mul_sub_sum_mul_le_lipConst_mul_wassersteinDist hμ hν f
      _ ≤ 1 * wassersteinDist μ ν :=
          mul_le_mul_of_nonneg_right hf (wassersteinDist_nonneg μ ν)
      _ = wassersteinDist μ ν := one_mul _
  refine le_antisymm ?_ ?_
  · rw [wassersteinDist_eq_toReal_wassersteinEDist hμ hν, hKR]
    refine ENNReal.toReal_le_of_le_ofReal
      (le_csSup hb ⟨0, (lipConst_const (X := X) 0).trans_le zero_le_one, by simp⟩) ?_
    refine iSup_le fun f ↦ iSup_le fun hf ↦ ?_
    have hf1 : lipConst f ≤ 1 := (lipConst_le_iff_lipschitzWith f 1).mpr hf
    have hint1 : ∫ x, f x ∂hμ.toPMF.toMeasure = ∑ x : X, μ x * f x := by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ.nonneg x), smul_eq_mul]
    have hint2 : ∫ x, f x ∂hν.toPMF.toMeasure = ∑ x : X, ν x * f x := by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hν.nonneg x), smul_eq_mul]
    rw [hint1, hint2]
    exact ENNReal.ofReal_le_ofReal (le_csSup hb ⟨f, hf1, rfl⟩)
  · refine csSup_le ⟨0, 0, (lipConst_const (X := X) 0).trans_le zero_le_one, by simp⟩ ?_
    rintro r ⟨f, hf, rfl⟩
    calc
      ∑ x : X, μ x * f x - ∑ x : X, ν x * f x
          ≤ |∑ x : X, μ x * f x - ∑ x : X, ν x * f x| := le_abs_self _
      _ ≤ lipConst f * wassersteinDist μ ν :=
          abs_sum_mul_sub_sum_mul_le_lipConst_mul_wassersteinDist hμ hν f
      _ ≤ 1 * wassersteinDist μ ν :=
          mul_le_mul_of_nonneg_right hf (wassersteinDist_nonneg μ ν)
      _ = wassersteinDist μ ν := one_mul _

/-- Under the discrete `0`/`1` metric (any metric with `dist x y = 1` for `x ≠ y`),
$1$-Wasserstein distance equals total variation distance `tvDistVec`. -/
theorem wassersteinDist_eq_tvDistVec [Fintype X] [MetricSpace X]
    (hdist : ∀ x y : X, x ≠ y → dist x y = 1) {μ ν : X → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    wassersteinDist μ ν = tvDistVec μ ν := by
  classical
  have hdist_le_one (x y : X) : dist x y ≤ 1 := by
    by_cases hxy : x = y
    · simp [hxy]
    · rw [hdist x y hxy]
  have hpos_sum : ∑ x : X, max (μ x - ν x) 0 = tvDistVec μ ν := by
    have hpt (x : X) : max (μ x - ν x) 0 = (1 / 2 : ℝ) * ((μ x - ν x) + |μ x - ν x|) := by
      rcases le_total (μ x) (ν x) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hμ.sum_eq_one, hν.sum_eq_one, sub_self, zero_add, tvDistVec_apply]
  refine le_antisymm ?_ ?_
  · rw [wassersteinDist_eq_sSup_lip hμ hν]
    refine csSup_le ⟨0, 0, (lipConst_const (X := X) 0).trans_le zero_le_one, by simp⟩ ?_
    rintro r ⟨f, hf, rfl⟩
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image Finset.univ f
      (Finset.univ_nonempty_iff.mpr hμ.nonempty)
    have hshift : ∑ x : X, μ x * f x - ∑ x : X, ν x * f x =
        ∑ x : X, (μ x - ν x) * (f x - f x₀) := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hμ.sum_eq_one, hν.sum_eq_one]
      ring
    rw [hshift, ← hpos_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hg0 : 0 ≤ f x - f x₀ := sub_nonneg.mpr (hx₀ x (Finset.mem_univ x))
    have hg1 : f x - f x₀ ≤ 1 := by
      have h1 := (abs_sub_le_lipConst_mul_dist f x x₀).trans
        (mul_le_mul_of_nonneg_right hf dist_nonneg)
      rw [one_mul, abs_of_nonneg hg0] at h1
      exact h1.trans (hdist_le_one x x₀)
    rcases le_total 0 (μ x - ν x) with h | h
    · exact (mul_le_of_le_one_right h hg1).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg h hg0).trans (le_max_right _ _)
  · let f : X → ℝ := fun x ↦ if μ x ≤ ν x then 0 else 1
    have hf1 : lipConst f ≤ 1 := (lipConst_le_iff zero_le_one).mpr fun x y ↦ by
      by_cases hxy : x = y
      · simp [hxy]
      · rw [one_mul, hdist x y hxy]
        by_cases hx : μ x ≤ ν x <;> by_cases hy : μ y ≤ ν y <;> simp [f, hx, hy]
    have hdiff : ∑ x : X, μ x * f x - ∑ x : X, ν x * f x = tvDistVec μ ν := by
      rw [← hpos_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : μ x ≤ ν x
      · simp [f, h]
      · have hgt : ν x < μ x := lt_of_not_ge h
        simp [f, h, max_eq_left (sub_nonneg.mpr hgt.le)]
    calc
      tvDistVec μ ν = |∑ x : X, μ x * f x - ∑ x : X, ν x * f x| := by
        rw [hdiff, abs_of_nonneg (tvDistVec_nonneg μ ν)]
      _ ≤ lipConst f * wassersteinDist μ ν :=
          abs_sum_mul_sub_sum_mul_le_lipConst_mul_wassersteinDist hμ hν f
      _ ≤ 1 * wassersteinDist μ ν :=
          mul_le_mul_of_nonneg_right hf1 (wassersteinDist_nonneg μ ν)
      _ = wassersteinDist μ ν := one_mul _

end WassersteinAndLipschitz

end Papers.arxiv_2401_17148
