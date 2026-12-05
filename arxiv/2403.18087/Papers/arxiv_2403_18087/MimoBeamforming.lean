module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Yumeng Zhang, Bruno
   Clerckx, "Channel Estimation and Beamforming for Beyond Diagonal Reconfigurable Intelligent
   Surfaces", arXiv:2403.18087 (v1), https://arxiv.org/abs/2403.18087v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.Matrix.Frobenius
public import Papers.arxiv_2403_18087.ChannelModel

/-!
# Reflective BD-RIS Aided Point-to-Point MIMO Beamforming

Formalizes Section IV-A of Li, Shen, Zhang, and Clerckx (`arXiv:2403.18087v1`): the point-to-point
MIMO spectral efficiency objective, upper and lower eigenvalue bounds on the isotropic-precoder
rate, the channel-strength quadratic form over tile scattering matrices, single-tile Stiefel
manifold decomposition and block-coordinate ascent monotonicity, and the SVD precoder/combiner
erratum counterexample and repair.

## Main declarations
* `Papers.arxiv_2403_18087.mimoProcessedSignal`: processed user receive vector
  $\widehat{\mathbf{s}} = \mathbf{W}^H \mathbf{H}_\mathrm{d} \mathbf{P} \mathbf{s} +
  \mathbf{W}^H \mathbf{n}'$.
* `Papers.arxiv_2403_18087.effectiveDownlinkChannel`: estimated downlink channel
  $\widehat{\mathbf{H}}_\mathrm{d} = \mathrm{unvec}^T(\widehat{\mathbf{Q}}\bm{\theta})$.
* `Papers.arxiv_2403_18087.mimoSpectralEfficiency` and
  `Papers.arxiv_2403_18087.isotropicMimoRate`: point-to-point MIMO spectral efficiency
  objectives.
* `Papers.arxiv_2403_18087.isotropicMimoRate_ge_logb_trace` and
  `Papers.arxiv_2403_18087.isotropicMimoRate_le_trace`: eigenvalue lower and upper bounds on
  the isotropic-precoder rate.
* `Papers.arxiv_2403_18087.trace_effectiveDownlinkChannel_eq_quadForm`: channel-strength
  quadratic form $\mathrm{tr}(\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H)
  = \sum_{i,i'} \bm{\theta}_i^T \mathbf{V}_{i,i'} \bm{\theta}_{i'}^*$.
* `Papers.arxiv_2403_18087.trace_effectiveDownlinkChannel_eq_singleTileObjective` and
  `Papers.arxiv_2403_18087.singleTileUpdate_monotone`: single-tile Stiefel decomposition and
  block-coordinate ascent monotonicity.
* `Papers.arxiv_2403_18087.stiefelConstraint_iff_unitary`: equivalence between the vectorized
  Stiefel constraint $\mathrm{unvec}^*(\bm{\theta}_i)\mathrm{unvec}^T(\bm{\theta}_i) =
  \mathbf{I}_{\bar{M}}$ and $\mathbf{\Theta}_i^H \mathbf{\Theta}_i = \mathbf{I}_{\bar{M}}$.
* `Papers.arxiv_2403_18087.erratum_eq30_svd_swap_counterexample`,
  `Papers.arxiv_2403_18087.svdPrecoder`, `Papers.arxiv_2403_18087.svdCombiner`, and
  `Papers.arxiv_2403_18087.svdCombiner_conjTranspose_mul_mul_svdPrecoder`: counterexample to the
  swapped singular-vector formula in the paper and proof of exact channel diagonalization for
  the repaired precoder and combiner.

## Source correspondence
* `V10.tex` (`sec:beamforming`, Section IV-A, Eqs. `(24)`–`(30)`).

## Formalization notes
* In Eq. `(30)` (`eq:precoder_combiner`), for $\mathbf{H}_\mathrm{d}^\star =
  \mathbf{U}_1 \mathbf{\Sigma} \mathbf{U}_2^H$ with $\mathbf{U}_1 \in \mathbb{C}^{K \times K}$
  and $\mathbf{U}_2 \in \mathbb{C}^{N \times N}$, the source swaps $\mathbf{U}_1$ and
  $\mathbf{U}_2$ in $\mathbf{P}^\star$ and $\mathbf{W}^\star$; see
  `Papers.arxiv_2403_18087.erratum_eq30_svd_swap_counterexample` and
  `Papers/arxiv_2403_18087/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18087

open scoped Matrix ComplexOrder Matrix.Norms.Frobenius

section MimoSystemModel

variable {N K Ns Mbar G₂ : Type*}

/-- Processed signal vector at the $K$-antenna user after combining:
$\widehat{\mathbf{s}} = \mathbf{W}^H \mathbf{H}_\mathrm{d} \mathbf{P} \mathbf{s} +
\mathbf{W}^H \mathbf{n}'$. -/
def mimoProcessedSignal [Fintype N] [Fintype K] [Fintype Ns] (W : Matrix K Ns ℂ)
    (Hd : Matrix K N ℂ) (P : Matrix N Ns ℂ) (s : Ns → ℂ) (n' : K → ℂ) : Ns → ℂ :=
  (Wᴴ * Hd * P) *ᵥ s + Wᴴ *ᵥ n'

theorem mimoProcessedSignal_def [Fintype N] [Fintype K] [Fintype Ns] (W : Matrix K Ns ℂ)
    (Hd : Matrix K N ℂ) (P : Matrix N Ns ℂ) (s : Ns → ℂ) (n' : K → ℂ) :
    mimoProcessedSignal W Hd P s n' = (Wᴴ * Hd * P) *ᵥ s + Wᴴ *ᵥ n' := by
  rfl

theorem mimoProcessedSignal_apply [Fintype N] [Fintype K] [Fintype Ns] (W : Matrix K Ns ℂ)
    (Hd : Matrix K N ℂ) (P : Matrix N Ns ℂ) (s : Ns → ℂ) (n' : K → ℂ) (i : Ns) :
    mimoProcessedSignal W Hd P s n' i = ((Wᴴ * Hd * P) *ᵥ s) i + (Wᴴ *ᵥ n') i := by
  rfl

/-- Vectorized tile pattern $\bm{\theta}_i = \mathrm{vec}(\mathbf{\Theta}_i^T)$ for tile
$i \in \mathcal{G}_2$. -/
def tileThetaVec (Θ : G₂ → Matrix Mbar Mbar ℂ) (i : G₂) : Mbar × Mbar → ℂ :=
  Matrix.vec (Θ i)ᵀ

theorem tileThetaVec_def (Θ : G₂ → Matrix Mbar Mbar ℂ) (i : G₂) :
    tileThetaVec Θ i = Matrix.vec (Θ i)ᵀ := by
  rfl

theorem tileThetaVec_apply (Θ : G₂ → Matrix Mbar Mbar ℂ) (i : G₂) (ab : Mbar × Mbar) :
    tileThetaVec Θ i ab = Θ i ab.1 ab.2 := by simp [tileThetaVec_def]

/-- Stacked tile beamforming vector
$\bm{\theta} = [\mathrm{vec}^T(\mathbf{\Theta}_1^T), \ldots,
\mathrm{vec}^T(\mathbf{\Theta}_{G_2}^T)]^T$. -/
def stackedTileThetaVec (Θ : G₂ → Matrix Mbar Mbar ℂ) : (Mbar × Mbar) × G₂ → ℂ :=
  fun x ↦ tileThetaVec Θ x.2 x.1

theorem stackedTileThetaVec_def (Θ : G₂ → Matrix Mbar Mbar ℂ) :
    stackedTileThetaVec Θ = fun x ↦ tileThetaVec Θ x.2 x.1 := by
  rfl

theorem stackedTileThetaVec_apply (Θ : G₂ → Matrix Mbar Mbar ℂ) (ab : Mbar × Mbar) (i : G₂) :
    stackedTileThetaVec Θ (ab, i) = tileThetaVec Θ i ab := by
  rfl

/-- Horizontally concatenated cascaded channel estimate
$\widehat{\mathbf{Q}} = [\widehat{\mathbf{Q}}_1, \ldots, \widehat{\mathbf{Q}}_{G_2}]$. -/
def stackedCascadedMatrix (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) :
    Matrix (K × N) ((Mbar × Mbar) × G₂) ℂ :=
  Matrix.of fun kn x ↦ Qhat x.2 kn x.1

theorem stackedCascadedMatrix_def (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) :
    stackedCascadedMatrix Qhat = Matrix.of fun kn x ↦ Qhat x.2 kn x.1 := by
  rfl

theorem stackedCascadedMatrix_apply (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ)
    (kn : K × N) (ab : Mbar × Mbar) (i : G₂) :
    stackedCascadedMatrix Qhat kn (ab, i) = Qhat i kn ab := by
  rfl

/-- Matrix-vector product $\widehat{\mathbf{Q}}\bm{\theta}$ splits as the sum over tiles
$\sum_{i \in \mathcal{G}_2} \widehat{\mathbf{Q}}_i \mathrm{vec}(\mathbf{\Theta}_i^T)$. -/
theorem stackedCascadedMatrix_mulVec_stackedTileThetaVec [Fintype Mbar] [Fintype G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ) :
    stackedCascadedMatrix Qhat *ᵥ stackedTileThetaVec Θ =
      ∑ i : G₂, Qhat i *ᵥ tileThetaVec Θ i := by
  ext kn
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [Fintype.sum_prod_type' (fun (ab : Mbar × Mbar) (i : G₂) ↦
    stackedCascadedMatrix Qhat kn (ab, i) * stackedTileThetaVec Θ (ab, i))]
  simp only [stackedCascadedMatrix_apply, stackedTileThetaVec_apply]
  exact Finset.sum_comm (f := fun (x : Mbar × Mbar) (y : G₂) ↦ Qhat y kn x * tileThetaVec Θ y x)

/-- Effective downlink channel estimate
$\widehat{\mathbf{H}}_\mathrm{d} = \mathrm{unvec}^T(\widehat{\mathbf{Q}}\bm{\theta})$. -/
def effectiveDownlinkChannel [Fintype Mbar] [Fintype G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ) :
    Matrix K N ℂ :=
  (Matrix.unvecCol (stackedCascadedMatrix Qhat *ᵥ stackedTileThetaVec Θ))ᵀ

theorem effectiveDownlinkChannel_def [Fintype Mbar] [Fintype G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ) :
    effectiveDownlinkChannel Qhat Θ =
      (Matrix.unvecCol (stackedCascadedMatrix Qhat *ᵥ stackedTileThetaVec Θ))ᵀ := by
  rfl

/-- Tile-sum expansion of the effective downlink channel:
$\widehat{\mathbf{H}}_\mathrm{d} =
\mathrm{unvec}^T\bigl(\sum_{i \in \mathcal{G}_2}
\widehat{\mathbf{Q}}_i \mathrm{vec}(\mathbf{\Theta}_i^T)\bigr)$. -/
theorem effectiveDownlinkChannel_eq_sum [Fintype Mbar] [Fintype G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ) :
    effectiveDownlinkChannel Qhat Θ =
      (Matrix.unvecCol (∑ i : G₂, Qhat i *ᵥ tileThetaVec Θ i))ᵀ := by
  rw [effectiveDownlinkChannel_def, stackedCascadedMatrix_mulVec_stackedTileThetaVec]

/-- Unitary constraint $\mathbf{\Theta}_i^H \mathbf{\Theta}_i = \mathbf{I}_{\bar{M}}$ on all
tile scattering matrices $i \in \mathcal{G}_2$. -/
def IsTileUnitary [Fintype Mbar] [DecidableEq Mbar] (Θ : G₂ → Matrix Mbar Mbar ℂ) : Prop :=
  ∀ i : G₂, (Θ i)ᴴ * Θ i = 1

theorem isTileUnitary_iff [Fintype Mbar] [DecidableEq Mbar] (Θ : G₂ → Matrix Mbar Mbar ℂ) :
    IsTileUnitary Θ ↔ ∀ i : G₂, (Θ i)ᴴ * Θ i = 1 := Iff.rfl

/-- Frame efficiency prefactor $1 - (T_1 + T_2) / T$ accounting for pilot training duration $T_1$
and feedback duration $T_2$ within frame length $T$. -/
def spectralEfficiencyPrefactor (T₁ T₂ T : ℝ) : ℝ := 1 - (T₁ + T₂) / T

theorem spectralEfficiencyPrefactor_def (T₁ T₂ T : ℝ) :
    spectralEfficiencyPrefactor T₁ T₂ T = 1 - (T₁ + T₂) / T := by
  rfl

/-- Point-to-point MIMO spectral efficiency objective:
$\bigl(1 - \frac{T_1 + T_2}{T}\bigr) \log_2 \Re \det\bigl(\mathbf{I}_{N_\mathrm{s}} +
(\sigma'^2 \mathbf{W}^H \mathbf{W})^{-1} \mathbf{W}^H \widehat{\mathbf{H}}_\mathrm{d}
\mathbf{P}\mathbf{P}^H \widehat{\mathbf{H}}_\mathrm{d}^H \mathbf{W}\bigr)$. -/
def mimoSpectralEfficiency [Fintype N] [Fintype K] [Fintype Ns] [DecidableEq Ns]
    (T₁ T₂ T σ'sq : ℝ) (Hd : Matrix K N ℂ) (W : Matrix K Ns ℂ) (P : Matrix N Ns ℂ) : ℝ :=
  spectralEfficiencyPrefactor T₁ T₂ T * Real.logb 2
    (Matrix.det (1 + ((σ'sq : ℂ) • (Wᴴ * W))⁻¹ * Wᴴ * Hd * P * Pᴴ * Hdᴴ * W)).re

theorem mimoSpectralEfficiency_def [Fintype N] [Fintype K] [Fintype Ns] [DecidableEq Ns]
    (T₁ T₂ T σ'sq : ℝ) (Hd : Matrix K N ℂ) (W : Matrix K Ns ℂ) (P : Matrix N Ns ℂ) :
    mimoSpectralEfficiency T₁ T₂ T σ'sq Hd W P = spectralEfficiencyPrefactor T₁ T₂ T *
      Real.logb 2
        (Matrix.det (1 + ((σ'sq : ℂ) • (Wᴴ * W))⁻¹ * Wᴴ * Hd * P * Pᴴ * Hdᴴ * W)).re := by
  rfl

/-- Isotropic-precoder MIMO rate
$\log_2 \Re \det(\mathbf{I}_K + \sigma'^{-2} \zeta^2 \widehat{\mathbf{H}}_\mathrm{d}
\widehat{\mathbf{H}}_\mathrm{d}^H)$. -/
def isotropicMimoRate [Fintype N] [Fintype K] [DecidableEq K] (ζsq σ'sq : ℝ)
    (Hd : Matrix K N ℂ) : ℝ :=
  Real.logb 2 (Matrix.det (1 + ((ζsq / σ'sq : ℝ) : ℂ) • (Hd * Hdᴴ))).re

theorem isotropicMimoRate_def [Fintype N] [Fintype K] [DecidableEq K] (ζsq σ'sq : ℝ)
    (Hd : Matrix K N ℂ) :
    isotropicMimoRate ζsq σ'sq Hd =
      Real.logb 2 (Matrix.det (1 + ((ζsq / σ'sq : ℝ) : ℂ) • (Hd * Hdᴴ))).re := by
  rfl

/-- When $N = K = N_\mathrm{s}$, $\mathbf{W}$ is unitary ($\mathbf{W}^H\mathbf{W} = \mathbf{I}_K$),
and $\mathbf{P}\mathbf{P}^H = \zeta^2 \mathbf{I}_K$, the point-to-point MIMO spectral efficiency
reduces to `(1 - (T₁ + T₂) / T) * isotropicMimoRate ζsq σ'sq Hd`. -/
theorem mimoSpectralEfficiency_of_isotropic [Fintype K] [DecidableEq K]
    {T₁ T₂ T ζsq σ'sq : ℝ} (hσ : σ'sq ≠ 0) (Hd : Matrix K K ℂ) (W P : Matrix K K ℂ)
    (hW : Wᴴ * W = 1) (hP : P * Pᴴ = ((ζsq : ℂ) • (1 : Matrix K K ℂ))) :
    mimoSpectralEfficiency T₁ T₂ T σ'sq Hd W P =
      spectralEfficiencyPrefactor T₁ T₂ T * isotropicMimoRate ζsq σ'sq Hd := by
  have hσc : (σ'sq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hinv : ((σ'sq : ℂ) • (Wᴴ * W))⁻¹ = ((σ'sq⁻¹ : ℂ) • (1 : Matrix K K ℂ)) := by
    rw [hW, Matrix.smul_one_eq_diagonal, Matrix.inv_diagonal]
    have hu : IsUnit (fun _ : K ↦ (σ'sq : ℂ)) := Pi.isUnit_iff.mpr fun _ ↦ IsUnit.mk0 _ hσc
    ext i j; by_cases hij : i = j <;> simp [Ring.inverse, hu, hij]
  have hterm : ((σ'sq : ℂ) • (Wᴴ * W))⁻¹ * Wᴴ * Hd * P * Pᴴ * Hdᴴ * W =
      Wᴴ * (((ζsq / σ'sq : ℝ) : ℂ) • (Hd * Hdᴴ)) * W := by
    rw [hinv]
    calc ((σ'sq⁻¹ : ℂ) • (1 : Matrix K K ℂ)) * Wᴴ * Hd * P * Pᴴ * Hdᴴ * W
        = (σ'sq⁻¹ : ℂ) • (Wᴴ * Hd * (P * Pᴴ) * Hdᴴ * W) := by
          simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (σ'sq⁻¹ : ℂ) • (Wᴴ * Hd * ((ζsq : ℂ) • (1 : Matrix K K ℂ)) * Hdᴴ * W) := by rw [hP]
      _ = Wᴴ * (((ζsq / σ'sq : ℝ) : ℂ) • (Hd * Hdᴴ)) * W := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
            Matrix.mul_assoc, Complex.ofReal_div]
          ring_nf
  have hdet : Matrix.det (1 + Wᴴ * (((ζsq / σ'sq : ℝ) : ℂ) • (Hd * Hdᴴ)) * W) =
      Matrix.det (1 + ((ζsq / σ'sq : ℝ) : ℂ) • (Hd * Hdᴴ)) := by
    have hconj : 1 + Wᴴ * (((ζsq / σ'sq : ℝ) : ℂ) • (Hd * Hdᴴ)) * W =
        Wᴴ * (1 + ((ζsq / σ'sq : ℝ) : ℂ) • (Hd * Hdᴴ)) * W := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hW]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det Wᴴ),
      mul_assoc (Matrix.det (1 + _)), ← Matrix.det_mul, hW, Matrix.det_one, mul_one]
  rw [mimoSpectralEfficiency_def, isotropicMimoRate_def, hterm, hdet]

end MimoSystemModel

section EigenvalueBounds

variable {N K : Type*}

/-- Scaled channel Gram matrix
$\mathbf{A} = \frac{\zeta^2}{\sigma'^2}
\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H$. -/
def isotropicChannelGram [Fintype N] (ζsq σ'sq : ℝ) (Hd : Matrix K N ℂ) : Matrix K K ℂ :=
  ((ζsq / σ'sq : ℝ) : ℂ) • (Hd * Hdᴴ)

theorem isotropicChannelGram_def [Fintype N] (ζsq σ'sq : ℝ) (Hd : Matrix K N ℂ) :
    isotropicChannelGram ζsq σ'sq Hd = ((ζsq / σ'sq : ℝ) : ℂ) • (Hd * Hdᴴ) := by
  rfl

private theorem posSemidef_real_smul {c : ℝ} (hc : 0 ≤ c) {M : Matrix K K ℂ}
    (hM : M.PosSemidef) : ((c : ℂ) • M).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hM.isHermitian.eq]
  · have hsum :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ((c : ℂ) • M) i j * xj) =
          (c : ℂ) * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ by ring
    rw [hsum]
    have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
    exact mul_nonneg hc' (hM.2 x)

/-- For $\zeta^2 \ge 0$ and $\sigma'^2 > 0$, $\mathbf{A} = \frac{\zeta^2}{\sigma'^2}
\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H$ is positive semidefinite. -/
theorem isotropicChannelGram_posSemidef [Fintype N]
    {ζsq σ'sq : ℝ} (hζ : 0 ≤ ζsq) (hσ : 0 < σ'sq) (Hd : Matrix K N ℂ) :
    (isotropicChannelGram ζsq σ'sq Hd).PosSemidef :=
  posSemidef_real_smul (div_nonneg hζ hσ.le) (Matrix.posSemidef_self_mul_conjTranspose Hd)

/-- Eigenvalue determinant identity:
$\det(\mathbf{I}_K + \mathbf{A}) = \prod_{n=1}^{K} (1 + \lambda_n)$ where $\lambda_n$ are the
eigenvalues of $\mathbf{A} = \frac{\zeta^2}{\sigma'^2}
\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H$. -/
theorem det_one_add_isotropicChannelGram [Fintype N] [Fintype K] [DecidableEq K]
    {ζsq σ'sq : ℝ} (hζ : 0 ≤ ζsq) (hσ : 0 < σ'sq) (Hd : Matrix K N ℂ) :
    Matrix.det (1 + isotropicChannelGram ζsq σ'sq Hd) =
      ∏ n : K,
        ((1 + (isotropicChannelGram_posSemidef hζ hσ Hd).isHermitian.eigenvalues n : ℝ) : ℂ) := by
  set A := isotropicChannelGram ζsq σ'sq Hd
  set hA := (isotropicChannelGram_posSemidef hζ hσ Hd).isHermitian
  set U := hA.eigenvectorUnitary
  have hspec : A = (U : Matrix K K ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      star (U : Matrix K K ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hUU : (U : Matrix K K ℂ) * star (U : Matrix K K ℂ) = 1 := Unitary.coe_mul_star_self U
  have hdiag :
      1 + Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
        Matrix.diagonal (fun n : K ↦ ((1 + hA.eigenvalues n : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_add, Complex.ofReal_one]
    split_ifs with hij
    · rfl
    · simp
  have h1A :
      1 + A = (U : Matrix K K ℂ) *
        Matrix.diagonal (fun n : K ↦ ((1 + hA.eigenvalues n : ℝ) : ℂ)) *
        star (U : Matrix K K ℂ) := by
    calc
      1 + A = (U : Matrix K K ℂ) * 1 * star (U : Matrix K K ℂ) +
          (U : Matrix K K ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
            star (U : Matrix K K ℂ) := by
        rw [Matrix.mul_one, hUU, hspec]
      _ = (U : Matrix K K ℂ) * (1 + Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) *
            star (U : Matrix K K ℂ) := by
        rw [Matrix.mul_add, Matrix.add_mul]
      _ = (U : Matrix K K ℂ) *
            Matrix.diagonal (fun n : K ↦ ((1 + hA.eigenvalues n : ℝ) : ℂ)) *
            star (U : Matrix K K ℂ) := by
        rw [hdiag]
  rw [h1A, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det (U : Matrix K K ℂ)),
    mul_assoc (Matrix.det (Matrix.diagonal _)), ← Matrix.det_mul, hUU, Matrix.det_one, mul_one,
    Matrix.det_diagonal]

/-- Trace identity relating the sum of eigenvalues of $\mathbf{A}$ to the channel Frobenius norm
squared $\Re\,\mathrm{tr}(\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H)$. -/
theorem sum_eigenvalues_isotropicChannelGram [Fintype N] [Fintype K] [DecidableEq K]
    {ζsq σ'sq : ℝ} (hζ : 0 ≤ ζsq) (hσ : 0 < σ'sq) (Hd : Matrix K N ℂ) :
    (∑ n : K, (isotropicChannelGram_posSemidef hζ hσ Hd).isHermitian.eigenvalues n) =
      (ζsq / σ'sq) * (Hd * Hdᴴ).trace.re := by
  set hA := (isotropicChannelGram_posSemidef hζ hσ Hd).isHermitian
  have htr : (isotropicChannelGram ζsq σ'sq Hd).trace = ∑ n : K, (hA.eigenvalues n : ℂ) :=
    hA.trace_eq_sum_eigenvalues
  have hre : ((isotropicChannelGram ζsq σ'sq Hd).trace).re = ∑ n : K, hA.eigenvalues n := by
    rw [htr]
    simp
  rw [← hre, isotropicChannelGram_def, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs0
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih hs0
    nlinarith

/-- Lower bound on the isotropic-precoder MIMO rate (Eq. `(27)`):
$\log_2\bigl(1 + \frac{\zeta^2}{\sigma'^2}
\Re\,\mathrm{tr}(\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H)\bigr) \le
\log_2 \Re \det\bigl(\mathbf{I}_K + \frac{\zeta^2}{\sigma'^2}
\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H\bigr)$. -/
theorem isotropicMimoRate_ge_logb_trace [Fintype N] [Fintype K] [DecidableEq K]
    {ζsq σ'sq : ℝ} (hζ : 0 ≤ ζsq) (hσ : 0 < σ'sq) (Hd : Matrix K N ℂ) :
    Real.logb 2 (1 + (ζsq / σ'sq) * (Hd * Hdᴴ).trace.re) ≤
      isotropicMimoRate ζsq σ'sq Hd := by
  set hpsd := isotropicChannelGram_posSemidef hζ hσ Hd
  set lam := hpsd.isHermitian.eigenvalues
  have hlam : ∀ n : K, 0 ≤ lam n := fun n ↦ hpsd.eigenvalues_nonneg n
  have hdet :
      (Matrix.det (1 + isotropicChannelGram ζsq σ'sq Hd)).re = ∏ n : K, (1 + lam n) := by
    rw [det_one_add_isotropicChannelGram hζ hσ Hd, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [isotropicMimoRate_def, ← isotropicChannelGram_def, hdet,
    ← sum_eigenvalues_isotropicChannelGram hζ hσ Hd]
  have hpos : 0 < 1 + ∑ n : K, lam n := by
    linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.univ) ↦ hlam n)]
  exact Real.logb_le_logb_of_le (by norm_num) hpos
    (one_add_sum_le_prod_one_add Finset.univ lam fun n _ ↦ hlam n)

/-- Upper bound on the isotropic-precoder MIMO rate (`eq:obj_mimo_simp`):
$\log_2 \Re \det\bigl(\mathbf{I}_K + \frac{\zeta^2}{\sigma'^2}
\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H\bigr) \le
\frac{\zeta^2}{\ln 2 \cdot \sigma'^2}
\Re\,\mathrm{tr}(\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H)$. -/
theorem isotropicMimoRate_le_trace [Fintype N] [Fintype K] [DecidableEq K]
    {ζsq σ'sq : ℝ} (hζ : 0 ≤ ζsq) (hσ : 0 < σ'sq) (Hd : Matrix K N ℂ) :
    isotropicMimoRate ζsq σ'sq Hd ≤
      (ζsq / (Real.log 2 * σ'sq)) * (Hd * Hdᴴ).trace.re := by
  set hpsd := isotropicChannelGram_posSemidef hζ hσ Hd
  set lam := hpsd.isHermitian.eigenvalues
  have hlam : ∀ n : K, 0 ≤ lam n := fun n ↦ hpsd.eigenvalues_nonneg n
  have h1lam : ∀ n ∈ (Finset.univ : Finset K), 1 + lam n ≠ 0 :=
    fun n _ ↦ by linarith [hlam n]
  have hdet :
      (Matrix.det (1 + isotropicChannelGram ζsq σ'sq Hd)).re = ∏ n : K, (1 + lam n) := by
    rw [det_one_add_isotropicChannelGram hζ hσ Hd, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [isotropicMimoRate_def, ← isotropicChannelGram_def, hdet, Real.logb,
    Real.log_prod h1lam]
  have hsum_le : ∑ n : K, Real.log (1 + lam n) ≤ ∑ n : K, lam n := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hpos : 0 < 1 + lam n := by linarith [hlam n]
    linarith [Real.log_le_sub_one_of_pos hpos]
  calc
    (∑ n : K, Real.log (1 + lam n)) / Real.log 2
      ≤ (∑ n : K, lam n) / Real.log 2 := div_le_div_of_nonneg_right hsum_le hlog2.le
    _ = ((ζsq / σ'sq) * (Hd * Hdᴴ).trace.re) / Real.log 2 := by
        rw [sum_eigenvalues_isotropicChannelGram hζ hσ Hd]
    _ = (ζsq / (Real.log 2 * σ'sq)) * (Hd * Hdᴴ).trace.re := by ring

end EigenvalueBounds

section TileQuadraticSubproblem

variable {N K Mbar G₂ : Type*}

/-- Tile coupling matrix $\mathbf{V}_{i,i'} = \widehat{\mathbf{Q}}_i^T \widehat{\mathbf{Q}}_{i'}^*$
entering the quadratic channel-strength form (`eq:solve_phi`). -/
def channelStrengthCoupling [Fintype K] [Fintype N]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (i i' : G₂) :
    Matrix (Mbar × Mbar) (Mbar × Mbar) ℂ :=
  (Qhat i)ᵀ * (Qhat i').map star

theorem channelStrengthCoupling_def [Fintype K] [Fintype N]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (i i' : G₂) :
    channelStrengthCoupling Qhat i i' = (Qhat i)ᵀ * (Qhat i').map star := by
  rfl

/-- Hermitian symmetry $\mathbf{V}_{i',i}^H = \mathbf{V}_{i,i'}$. -/
theorem channelStrengthCoupling_conjTranspose [Fintype K] [Fintype N]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (i i' : G₂) :
    (channelStrengthCoupling Qhat i' i)ᴴ = channelStrengthCoupling Qhat i i' := by
  ext ab cd
  simp [channelStrengthCoupling_def, Matrix.mul_apply, mul_comm]

private theorem trace_transpose_unvec_mul_conjTranspose [Fintype K] [Fintype N]
    (u : K × N → ℂ) :
    ((Matrix.unvecCol u)ᵀ * ((Matrix.unvecCol u)ᵀ)ᴴ).trace = u ⬝ᵥ star u := by
  rw [trace_mul_conjTranspose_eq_vec_dot_star, Matrix.vec_transpose, ← Matrix.vecCol_eq_vec,
    Matrix.vecCol_unvecCol]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, Function.comp_apply,
    Prod.swap_prod_mk]
  exact Finset.sum_comm

/-- Quadratic form identity for channel strength (`eq:solve_phi`, Eq. `(28a)`):
$\mathrm{tr}(\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H) =
\sum_{i \in \mathcal{G}_2} \sum_{i' \in \mathcal{G}_2}
\bm{\theta}_i^T \mathbf{V}_{i,i'} \bm{\theta}_{i'}^*$. -/
theorem trace_effectiveDownlinkChannel_eq_quadForm
    [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ) :
    ((effectiveDownlinkChannel Qhat Θ) * (effectiveDownlinkChannel Qhat Θ)ᴴ).trace =
      ∑ i : G₂, ∑ i' : G₂,
        tileThetaVec Θ i ⬝ᵥ (channelStrengthCoupling Qhat i i' *ᵥ star (tileThetaVec Θ i')) := by
  rw [effectiveDownlinkChannel_eq_sum, trace_transpose_unvec_mul_conjTranspose]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_apply, Pi.star_apply, star_sum,
    channelStrengthCoupling_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  calc
    ∑ kn : K × N,
        (∑ i : G₂, ∑ ab : Mbar × Mbar, Qhat i kn ab * tileThetaVec Θ i ab) *
          ∑ i' : G₂, ∑ cd : Mbar × Mbar, star (Qhat i' kn cd * tileThetaVec Θ i' cd)
      = ∑ kn : K × N, ∑ i : G₂, ∑ ab : Mbar × Mbar, ∑ i' : G₂, ∑ cd : Mbar × Mbar,
          tileThetaVec Θ i ab * (Qhat i kn ab * star (Qhat i' kn cd)) *
            star (tileThetaVec Θ i' cd) := by
        refine Finset.sum_congr (M := ℂ) rfl fun kn _ ↦ ?_
        rw [Finset.sum_mul (s := Finset.univ)]
        refine Finset.sum_congr (M := ℂ) rfl fun i _ ↦ ?_
        rw [Finset.sum_mul (s := Finset.univ)
          (f := fun ab : Mbar × Mbar ↦ Qhat i kn ab * tileThetaVec Θ i ab)
          (a := ∑ i' : G₂, ∑ cd : Mbar × Mbar, star (Qhat i' kn cd * tileThetaVec Θ i' cd))]
        refine Finset.sum_congr (M := ℂ) rfl fun ab _ ↦ ?_
        rw [Finset.mul_sum (s := Finset.univ)
          (f := fun i' : G₂ ↦ ∑ cd : Mbar × Mbar, star (Qhat i' kn cd * tileThetaVec Θ i' cd))
          (a := Qhat i kn ab * tileThetaVec Θ i ab)]
        refine Finset.sum_congr (M := ℂ) rfl fun i' _ ↦ ?_
        rw [Finset.mul_sum (s := Finset.univ)
          (f := fun cd : Mbar × Mbar ↦ star (Qhat i' kn cd * tileThetaVec Θ i' cd))
          (a := Qhat i kn ab * tileThetaVec Θ i ab)]
        refine Finset.sum_congr (M := ℂ) rfl fun cd _ ↦ by
          rw [star_mul']
          ring
    _ = ∑ i : G₂, ∑ kn : K × N, ∑ i' : G₂, ∑ ab : Mbar × Mbar, ∑ cd : Mbar × Mbar,
          tileThetaVec Θ i ab * (Qhat i kn ab * star (Qhat i' kn cd)) *
            star (tileThetaVec Θ i' cd) := by
        rw [Finset.sum_comm (s := (Finset.univ : Finset (K × N))) (t := (Finset.univ : Finset G₂))]
        refine Finset.sum_congr (M := ℂ) rfl fun i _ ↦
          Finset.sum_congr (M := ℂ) rfl fun kn _ ↦ ?_
        exact Finset.sum_comm (s := (Finset.univ : Finset (Mbar × Mbar)))
          (t := (Finset.univ : Finset G₂))
    _ = ∑ i : G₂, ∑ i' : G₂, ∑ ab : Mbar × Mbar,
          tileThetaVec Θ i ab * ∑ cd : Mbar × Mbar,
            (∑ kn : K × N, Qhat i kn ab * star (Qhat i' kn cd)) *
              star (tileThetaVec Θ i' cd) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        refine congr_arg (tileThetaVec Θ i ab * ·) ?_
        refine Finset.sum_congr rfl fun cd _ ↦ ?_
        simp_rw [← mul_assoc]
        exact (Finset.sum_mul (s := Finset.univ)
          (f := fun kn : K × N ↦ Qhat i kn ab * star (Qhat i' kn cd))
          (a := star (tileThetaVec Θ i' cd))).symm

/-- Linear coupling vector $\bm{\chi}_i = \sum_{i' \ne i} \mathbf{V}_{i,i'} \bm{\theta}_{i'}^*$
isolating tile $i$ (`eq:opt_design_phi_l`). -/
def singleTileLinearTerm [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ) (i : G₂) :
    Mbar × Mbar → ℂ :=
  ∑ i' ∈ Finset.univ.erase i,
    channelStrengthCoupling Qhat i i' *ᵥ star (tileThetaVec Θ i')

theorem singleTileLinearTerm_def [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ) (i : G₂) :
    singleTileLinearTerm Qhat Θ i =
      ∑ i' ∈ Finset.univ.erase i,
        channelStrengthCoupling Qhat i i' *ᵥ star (tileThetaVec Θ i') := by
  rfl

/-- Single-tile objective
$\Re\bigl(\bm{\theta}_i^T \mathbf{V}_{i,i} \bm{\theta}_i^* +
2\Re\{\bm{\theta}_i^T \bm{\chi}_i\}\bigr)$ in Eq. `(29a)`. -/
def singleTileObjective [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ) (i : G₂)
    (θ_i : Mbar × Mbar → ℂ) : ℝ :=
  (θ_i ⬝ᵥ (channelStrengthCoupling Qhat i i *ᵥ star θ_i) +
    2 * (θ_i ⬝ᵥ singleTileLinearTerm Qhat Θ i)).re

theorem singleTileObjective_def [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ) (i : G₂)
    (θ_i : Mbar × Mbar → ℂ) :
    singleTileObjective Qhat Θ i θ_i =
      (θ_i ⬝ᵥ (channelStrengthCoupling Qhat i i *ᵥ star θ_i) +
        2 * (θ_i ⬝ᵥ singleTileLinearTerm Qhat Θ i)).re := by
  rfl

private theorem dotProduct_coupling_conj_symm [Fintype K] [Fintype N] [Fintype Mbar]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (i i' : G₂)
    (x y : Mbar × Mbar → ℂ) :
    star (y ⬝ᵥ (channelStrengthCoupling Qhat i' i *ᵥ star x)) =
      x ⬝ᵥ (channelStrengthCoupling Qhat i i' *ᵥ star y) := by
  simp only [dotProduct, Matrix.mulVec, channelStrengthCoupling_def, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Pi.star_apply, star_sum, star_mul', star_star]
  calc
    ∑ cd : Mbar × Mbar,
        star (y cd) * ∑ ab : Mbar × Mbar,
          (∑ kn : K × N, star (Qhat i' kn cd) * Qhat i kn ab) * x ab
      = ∑ cd : Mbar × Mbar, ∑ ab : Mbar × Mbar,
          x ab * ((∑ kn : K × N, Qhat i kn ab * star (Qhat i' kn cd)) * star (y cd)) := by
        refine Finset.sum_congr rfl fun cd _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun kn _ ↦ by ring
    _ = ∑ ab : Mbar × Mbar,
          x ab * ∑ cd : Mbar × Mbar,
            (∑ kn : K × N, Qhat i kn ab * star (Qhat i' kn cd)) * star (y cd) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [← Finset.mul_sum]

/-- Single-tile decomposition isolating tile $i$:
$\Re\,\mathrm{tr}(\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H) =
\Re\bigl(\bm{\theta}_i^T \mathbf{V}_{i,i}\bm{\theta}_i^* +
2\Re\{\bm{\theta}_i^T \bm{\chi}_i\}\bigr) +
\Re\sum_{a \ne i}\sum_{b \ne i} \bm{\theta}_a^T \mathbf{V}_{a,b}\bm{\theta}_b^*$. -/
theorem trace_effectiveDownlinkChannel_eq_singleTileObjective
    [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ) (i : G₂) :
    ((effectiveDownlinkChannel Qhat Θ) * (effectiveDownlinkChannel Qhat Θ)ᴴ).trace.re =
      singleTileObjective Qhat Θ i (tileThetaVec Θ i) +
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          tileThetaVec Θ a ⬝ᵥ
            (channelStrengthCoupling Qhat a b *ᵥ star (tileThetaVec Θ b))).re := by
  rw [trace_effectiveDownlinkChannel_eq_quadForm]
  set f : G₂ → G₂ → ℂ := fun a b ↦
    tileThetaVec Θ a ⬝ᵥ (channelStrengthCoupling Qhat a b *ᵥ star (tileThetaVec Θ b))
  have hsplit :
      ∑ a : G₂, ∑ b : G₂, f a b =
        f i i + (∑ b ∈ Finset.univ.erase i, (f i b + f b i)) +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, f a b := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hfirst :
        ∑ b : G₂, f i b = f i i + ∑ b ∈ Finset.univ.erase i, f i b :=
      (Finset.add_sum_erase Finset.univ (f i) (Finset.mem_univ i)).symm
    have hrest :
        ∑ a ∈ Finset.univ.erase i, ∑ b : G₂, f a b =
          (∑ a ∈ Finset.univ.erase i, f a i) +
            ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, f a b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact (Finset.add_sum_erase Finset.univ (f a) (Finset.mem_univ i)).symm
    rw [hfirst, hrest, Finset.sum_add_distrib]
    ring
  have hcross :
      (∑ b ∈ Finset.univ.erase i, (f i b + f b i)).re =
        (2 * (tileThetaVec Θ i ⬝ᵥ singleTileLinearTerm Qhat Θ i)).re := by
    have hpair :
        ∑ b ∈ Finset.univ.erase i, (f i b + f b i) =
          ∑ b ∈ Finset.univ.erase i, (f i b + star (f i b)) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsymm : star (f b i) = f i b :=
        dotProduct_coupling_conj_symm Qhat i b (tileThetaVec Θ i) (tileThetaVec Θ b)
      rw [← hsymm, star_star]
    rw [hpair, singleTileLinearTerm_def, dotProduct_sum, Finset.mul_sum, Complex.re_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hre : (f i b + star (f i b)).re = 2 * (f i b).re := by
      simp [two_mul]
    have hre2 : (2 * f i b).re = 2 * (f i b).re := by
      simp [two_mul]
    rw [hre, ← hre2]
  rw [hsplit, Complex.add_re, Complex.add_re, hcross, singleTileObjective_def, Complex.add_re]

/-- Stiefel-manifold constraint equivalence (`eq:uni_constraint`, Eq. `(29b)`):
for $\bm{\theta}_i = \mathrm{vec}(\mathbf{\Theta}_i^T)$,
$\mathrm{unvec}^*(\bm{\theta}_i)\mathrm{unvec}^T(\bm{\theta}_i) = \mathbf{I}_{\bar{M}} \iff
\mathbf{\Theta}_i^H \mathbf{\Theta}_i = \mathbf{I}_{\bar{M}}$. -/
theorem stiefelConstraint_iff_unitary [Fintype Mbar] [DecidableEq Mbar]
    (Θ_i : Matrix Mbar Mbar ℂ) :
    (Matrix.unvecCol (Matrix.vec Θ_iᵀ)).map star *
        (Matrix.unvecCol (Matrix.vec Θ_iᵀ))ᵀ = 1 ↔
      Θ_iᴴ * Θ_i = 1 := by
  rw [← Matrix.vecCol_eq_vec, Matrix.unvecCol_vecCol, Matrix.transpose_transpose]
  have hstar : (Θ_iᵀ).map star = Θ_iᴴ := by
    ext a b
    rfl
  rw [hstar]

/-- Block-coordinate ascent monotonicity (Steps S1–S3): updating tile $i$ to $\mathbf{\Theta}_i'$
so that `singleTileObjective` does not decrease never decreases the total channel strength
$\Re\,\mathrm{tr}(\widehat{\mathbf{H}}_\mathrm{d}\widehat{\mathbf{H}}_\mathrm{d}^H)$. -/
theorem singleTileUpdate_monotone
    [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq G₂]
    (Qhat : G₂ → Matrix (K × N) (Mbar × Mbar) ℂ) (Θ : G₂ → Matrix Mbar Mbar ℂ)
    (i : G₂) (Θ_i_new : Matrix Mbar Mbar ℂ)
    (hstep :
      singleTileObjective Qhat Θ i (tileThetaVec Θ i) ≤
        singleTileObjective Qhat Θ i (tileThetaVec (Function.update Θ i Θ_i_new) i)) :
    ((effectiveDownlinkChannel Qhat Θ) * (effectiveDownlinkChannel Qhat Θ)ᴴ).trace.re ≤
      ((effectiveDownlinkChannel Qhat (Function.update Θ i Θ_i_new)) *
        (effectiveDownlinkChannel Qhat (Function.update Θ i Θ_i_new))ᴴ).trace.re := by
  set Θ' := Function.update Θ i Θ_i_new
  rw [trace_effectiveDownlinkChannel_eq_singleTileObjective Qhat Θ i,
    trace_effectiveDownlinkChannel_eq_singleTileObjective Qhat Θ' i]
  have hlin : singleTileLinearTerm Qhat Θ' i = singleTileLinearTerm Qhat Θ i := by
    simp only [singleTileLinearTerm_def]
    refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    have hne : i' ≠ i := Finset.ne_of_mem_erase hi'
    have hupd : Θ' i' = Θ i' := Function.update_of_ne hne Θ_i_new Θ
    simp [tileThetaVec_def, hupd]
  have hobj :
      singleTileObjective Qhat Θ i (tileThetaVec Θ' i) =
        singleTileObjective Qhat Θ' i (tileThetaVec Θ' i) := by
    rw [singleTileObjective_def, singleTileObjective_def, hlin]
  have hrest :
      (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
        tileThetaVec Θ a ⬝ᵥ
          (channelStrengthCoupling Qhat a b *ᵥ star (tileThetaVec Θ b))).re =
      (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
        tileThetaVec Θ' a ⬝ᵥ
          (channelStrengthCoupling Qhat a b *ᵥ star (tileThetaVec Θ' b))).re := by
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have ha_ne : a ≠ i := Finset.ne_of_mem_erase ha
    have hb_ne : b ≠ i := Finset.ne_of_mem_erase hb
    have hupda : Θ' a = Θ a := Function.update_of_ne ha_ne Θ_i_new Θ
    have hupdb : Θ' b = Θ b := Function.update_of_ne hb_ne Θ_i_new Θ
    simp [tileThetaVec_def, hupda, hupdb]
  linarith

/-- Updating a single tile with a unitary matrix preserves the global unitary tile constraint. -/
theorem isTileUnitary_update [Fintype Mbar] [DecidableEq Mbar] [DecidableEq G₂]
    {Θ : G₂ → Matrix Mbar Mbar ℂ} (hΘ : IsTileUnitary Θ)
    (i : G₂) {Θ_i_new : Matrix Mbar Mbar ℂ} (hnew : Θ_i_newᴴ * Θ_i_new = 1) :
    IsTileUnitary (Function.update Θ i Θ_i_new) := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa using hnew
  · rw [Function.update_of_ne hj]
    exact hΘ j

end TileQuadraticSubproblem

section SvdPrecoderCombiner

/-- Leading $N_\mathrm{s}$ columns $[\mathbf{U}]_{:, 1:N_\mathrm{s}}$ of a matrix
$\mathbf{U} \in \mathbb{C}^{m \times d}$ for $N_\mathrm{s} \le d$. -/
def subCols {m : Type*} {d Ns : ℕ} (U : Matrix m (Fin d) ℂ) (h : Ns ≤ d) :
    Matrix m (Fin Ns) ℂ :=
  U.submatrix id (Fin.castLE h)

theorem subCols_def {m : Type*} {d Ns : ℕ} (U : Matrix m (Fin d) ℂ) (h : Ns ≤ d) :
    subCols U h = U.submatrix id (Fin.castLE h) := by
  rfl

theorem subCols_apply {m : Type*} {d Ns : ℕ} (U : Matrix m (Fin d) ℂ) (h : Ns ≤ d)
    (i : m) (s : Fin Ns) :
    subCols U h i s = U i (Fin.castLE h s) := by
  rfl

/-- Leading $N_\mathrm{s} \times N_\mathrm{s}$ principal submatrix
$[\mathbf{\Sigma}]_{1:N_\mathrm{s}, 1:N_\mathrm{s}}$ of
$\mathbf{\Sigma} \in \mathbb{C}^{K \times N}$. -/
def subRectDiag {K N Ns : ℕ} (SigmaMat : Matrix (Fin K) (Fin N) ℂ) (hK : Ns ≤ K) (hN : Ns ≤ N) :
    Matrix (Fin Ns) (Fin Ns) ℂ :=
  SigmaMat.submatrix (Fin.castLE hK) (Fin.castLE hN)

theorem subRectDiag_def {K N Ns : ℕ} (SigmaMat : Matrix (Fin K) (Fin N) ℂ)
    (hK : Ns ≤ K) (hN : Ns ≤ N) :
    subRectDiag SigmaMat hK hN = SigmaMat.submatrix (Fin.castLE hK) (Fin.castLE hN) := by
  rfl

theorem subRectDiag_apply {K N Ns : ℕ} (SigmaMat : Matrix (Fin K) (Fin N) ℂ)
    (hK : Ns ≤ K) (hN : Ns ≤ N) (s₁ s₂ : Fin Ns) :
    subRectDiag SigmaMat hK hN s₁ s₂ = SigmaMat (Fin.castLE hK s₁) (Fin.castLE hN s₂) := by
  rfl

/-- Leading $N_\mathrm{s}$ columns of a unitary matrix are semi-unitary:
$([\mathbf{U}]_{:, 1:N_\mathrm{s}})^H [\mathbf{U}]_{:, 1:N_\mathrm{s}} =
\mathbf{I}_{N_\mathrm{s}}$. -/
theorem subCols_conjTranspose_mul_self {m : Type*} [Fintype m] {d Ns : ℕ}
    {U : Matrix m (Fin d) ℂ} (hU : Uᴴ * U = 1) (h : Ns ≤ d) :
    (subCols U h)ᴴ * subCols U h = 1 := by
  ext s₁ s₂
  have hcol :
      ((subCols U h)ᴴ * subCols U h) s₁ s₂ =
        (Uᴴ * U) (Fin.castLE h s₁) (Fin.castLE h s₂) := by
    simp [Matrix.mul_apply, subCols_apply]
  rw [hcol, hU]
  simp [Matrix.one_apply, Fin.castLE_inj]

/-- Squared Frobenius norm of the leading $N_\mathrm{s}$ columns of a unitary matrix equals
$N_\mathrm{s}$. -/
theorem subCols_normSq_of_unitary {m : Type*} [Fintype m] {d Ns : ℕ}
    {U : Matrix m (Fin d) ℂ} (hU : Uᴴ * U = 1) (h : Ns ≤ d) :
    ‖subCols U h‖ ^ 2 = (Ns : ℝ) := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  have hcol : ∀ s : Fin Ns, ∑ i : m, Complex.normSq (U i (Fin.castLE h s)) = 1 := by
    intro s
    have h1 : (Uᴴ * U) (Fin.castLE h s) (Fin.castLE h s) = 1 := by
      rw [hU, Matrix.one_apply_eq]
    have hre : ((Uᴴ * U) (Fin.castLE h s) (Fin.castLE h s)).re = 1 := by
      rw [h1, Complex.one_re]
    rw [← hre]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp [subCols_apply, hcol]

/-- Repaired SVD precoder using right singular vectors $\mathbf{U}_2 \in \mathbb{C}^{N \times N}$:
$\mathbf{P}^\star = \sqrt{P_\mathrm{d}}
\frac{[\mathbf{U}_2]_{:, 1:N_\mathrm{s}}}{\|[\mathbf{U}_2]_{:, 1:N_\mathrm{s}}\|_F}$. -/
def svdPrecoder {N Ns : ℕ} (U₂ : Matrix (Fin N) (Fin N) ℂ) (hN : Ns ≤ N) (Pd : ℝ) :
    Matrix (Fin N) (Fin Ns) ℂ :=
  ((Real.sqrt Pd / ‖subCols U₂ hN‖ : ℝ) : ℂ) • subCols U₂ hN

theorem svdPrecoder_def {N Ns : ℕ} (U₂ : Matrix (Fin N) (Fin N) ℂ) (hN : Ns ≤ N) (Pd : ℝ) :
    svdPrecoder U₂ hN Pd =
      ((Real.sqrt Pd / ‖subCols U₂ hN‖ : ℝ) : ℂ) • subCols U₂ hN := by
  rfl

/-- Repaired SVD combiner using left singular vectors $\mathbf{U}_1 \in \mathbb{C}^{K \times K}$:
$\mathbf{W}^\star = [\mathbf{U}_1]_{:, 1:N_\mathrm{s}}$. -/
def svdCombiner {K Ns : ℕ} (U₁ : Matrix (Fin K) (Fin K) ℂ) (hK : Ns ≤ K) :
    Matrix (Fin K) (Fin Ns) ℂ :=
  subCols U₁ hK

theorem svdCombiner_def {K Ns : ℕ} (U₁ : Matrix (Fin K) (Fin K) ℂ) (hK : Ns ≤ K) :
    svdCombiner U₁ hK = subCols U₁ hK := by
  rfl

/-- The repaired SVD combiner satisfies $(\mathbf{W}^\star)^H \mathbf{W}^\star =
\mathbf{I}_{N_\mathrm{s}}$. -/
theorem svdCombiner_conjTranspose_mul_self {K Ns : ℕ}
    {U₁ : Matrix (Fin K) (Fin K) ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hK : Ns ≤ K) :
    (svdCombiner U₁ hK)ᴴ * svdCombiner U₁ hK = 1 :=
  subCols_conjTranspose_mul_self hU₁ hK

/-- The repaired SVD precoder satisfies the transmit power constraint
$\|\mathbf{P}^\star\|_F^2 = P_\mathrm{d}$ for $P_\mathrm{d} \ge 0$ and $N_\mathrm{s} \ge 1$. -/
theorem normSq_svdPrecoder {N Ns : ℕ}
    {U₂ : Matrix (Fin N) (Fin N) ℂ} (hU₂ : U₂ᴴ * U₂ = 1) (hN : Ns ≤ N)
    {Pd : ℝ} (hPd : 0 ≤ Pd) (hNs : 1 ≤ Ns) :
    ‖svdPrecoder U₂ hN Pd‖ ^ 2 = Pd := by
  have hfnSq : ‖subCols U₂ hN‖ ^ 2 = (Ns : ℝ) := subCols_normSq_of_unitary hU₂ hN
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hNs)
  have hfn : ‖subCols U₂ hN‖ = Real.sqrt (Ns : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hfnSq]
  rw [svdPrecoder_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    ← Finset.mul_sum]
  rw [← Matrix.frobenius_norm_sq_eq_sum_normSq, hfnSq, hfn, div_mul_div_comm,
    Real.mul_self_sqrt hPd, Real.mul_self_sqrt hNs_pos.le, div_mul_cancel₀ _ hNs_pos.ne']

/-- Exact effective channel diagonalization under the repaired SVD precoder and combiner:
for $\mathbf{H}_\mathrm{d}^\star = \mathbf{U}_1 \mathbf{\Sigma} \mathbf{U}_2^H$,
$(\mathbf{W}^\star)^H \mathbf{H}_\mathrm{d}^\star \mathbf{P}^\star =
\sqrt{P_\mathrm{d} / N_\mathrm{s}} \, [\mathbf{\Sigma}]_{1:N_\mathrm{s}, 1:N_\mathrm{s}}$. -/
theorem svdCombiner_conjTranspose_mul_mul_svdPrecoder {K N Ns : ℕ}
    {U₁ : Matrix (Fin K) (Fin K) ℂ} (hU₁ : U₁ᴴ * U₁ = 1)
    {U₂ : Matrix (Fin N) (Fin N) ℂ} (hU₂ : U₂ᴴ * U₂ = 1)
    (SigmaMat : Matrix (Fin K) (Fin N) ℂ) (hK : Ns ≤ K) (hN : Ns ≤ N)
    {Pd : ℝ} (hPd : 0 ≤ Pd) :
    (svdCombiner U₁ hK)ᴴ * (U₁ * SigmaMat * U₂ᴴ) * svdPrecoder U₂ hN Pd =
      ((Real.sqrt (Pd / (Ns : ℝ)) : ℝ) : ℂ) • subRectDiag SigmaMat hK hN := by
  have hfn : ‖subCols U₂ hN‖ = Real.sqrt (Ns : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), subCols_normSq_of_unitary hU₂ hN]
  have hleft :
      (subCols U₁ hK)ᴴ * U₁ = Matrix.of fun s k ↦ if Fin.castLE hK s = k then 1 else 0 := by
    ext s k
    have h1 : ((subCols U₁ hK)ᴴ * U₁) s k = (U₁ᴴ * U₁) (Fin.castLE hK s) k := by
      simp [Matrix.mul_apply, subCols_apply]
    rw [h1, hU₁, Matrix.one_apply, Matrix.of_apply]
  have hright :
      U₂ᴴ * subCols U₂ hN = Matrix.of fun n s ↦ if n = Fin.castLE hN s then 1 else 0 := by
    ext n s
    have h1 : (U₂ᴴ * subCols U₂ hN) n s = (U₂ᴴ * U₂) n (Fin.castLE hN s) := by
      simp [Matrix.mul_apply, subCols_apply]
    rw [h1, hU₂, Matrix.one_apply, Matrix.of_apply]
  have hmid :
      (subCols U₁ hK)ᴴ * (U₁ * SigmaMat * U₂ᴴ) * subCols U₂ hN = subRectDiag SigmaMat hK hN := by
    calc
      (subCols U₁ hK)ᴴ * (U₁ * SigmaMat * U₂ᴴ) * subCols U₂ hN
        = ((subCols U₁ hK)ᴴ * U₁) * SigmaMat * (U₂ᴴ * subCols U₂ hN) := by
          simp only [Matrix.mul_assoc]
      _ = subRectDiag SigmaMat hK hN := by
          rw [hleft, hright]
          ext s₁ s₂
          simp [Matrix.mul_apply, subRectDiag_apply]
  rw [svdCombiner_def, svdPrecoder_def, hfn, Matrix.mul_smul, hmid, Real.sqrt_div hPd]

/-- Erratum counterexample for Eq. `(30)` (`eq:precoder_combiner`):
For $N = K = 2$, $N_\mathrm{s} = 1$, $P_\mathrm{d} = 1$, and
$\mathbf{H}_\mathrm{d}^\star = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ with valid unitary
SVD $\mathbf{H}_\mathrm{d}^\star = \mathbf{U}_1 \mathbf{\Sigma} \mathbf{U}_2^H$
($\mathbf{U}_1 = \mathbf{I}_2$, $\mathbf{\Sigma} = \mathrm{diag}(1, 0)$,
$\mathbf{U}_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$), the literal Eq. `(30)`
assignment $\mathbf{P}_{\text{lit}} = [\mathbf{U}_1]_{:, 1}$ and
$\mathbf{W}_{\text{lit}} = [\mathbf{U}_2]_{:, 1}$ produces a zero effective channel
$\mathbf{W}_{\text{lit}}^H \mathbf{H}_\mathrm{d}^\star \mathbf{P}_{\text{lit}} = \mathbf{0}$. -/
theorem erratum_eq30_svd_swap_counterexample :
    ∃ (Hd U₁ SigmaMat U₂ : Matrix (Fin 2) (Fin 2) ℂ),
      U₁ᴴ * U₁ = 1 ∧
      U₂ᴴ * U₂ = 1 ∧
      (∀ i j : Fin 2, i ≠ j → SigmaMat i j = 0) ∧
      (∀ i : Fin 2, (SigmaMat i i).im = 0 ∧ 0 ≤ (SigmaMat i i).re) ∧
      (SigmaMat 1 1).re ≤ (SigmaMat 0 0).re ∧
      Hd = U₁ * SigmaMat * U₂ᴴ ∧
      (∃ (Qhat : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 1 × Fin 1) ℂ)
        (Θ : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ),
        IsTileUnitary Θ ∧ Hd = effectiveDownlinkChannel Qhat Θ) ∧
      ‖subCols U₁ (by decide : 1 ≤ 2)‖ ^ 2 = 1 ∧
      (subCols U₂ (by decide : 1 ≤ 2))ᴴ * Hd * (subCols U₁ (by decide : 1 ≤ 2)) = 0 ∧
      mimoSpectralEfficiency 0 0 1 1 Hd
        (subCols U₂ (by decide : 1 ≤ 2)) (subCols U₁ (by decide : 1 ≤ 2)) = 0 ∧
      (svdCombiner U₁ (by decide : 1 ≤ 2))ᴴ * Hd *
        (svdPrecoder U₂ (by decide : 1 ≤ 2) 1) = 1 := by
  let Hd : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let U₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let SigmaMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let U₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  refine ⟨Hd, U₁, SigmaMat, U₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [U₁]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [U₂, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [SigmaMat]
  · intro i
    fin_cases i <;> simp [SigmaMat]
  · simp [SigmaMat]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Hd, U₁, SigmaMat, U₂, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨fun _ ↦ Matrix.of (fun kn _ ↦ Hd kn.1 kn.2), fun _ ↦ 1, fun _ ↦ by simp, ?_⟩
    ext k n
    simp [effectiveDownlinkChannel_def, stackedCascadedMatrix_mulVec_stackedTileThetaVec,
      tileThetaVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Hd]
  · simpa using subCols_normSq_of_unitary (by simp [U₁] : U₁ᴴ * U₁ = 1)
      (by decide : 1 ≤ 2)
  · ext i j
    fin_cases i
    fin_cases j
    simp [Hd, U₁, U₂, subCols_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · have hmul : (subCols U₂ (by decide : 1 ≤ 2))ᴴ * Hd * (subCols U₁ (by decide : 1 ≤ 2)) = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Hd, U₁, U₂, subCols_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have hzero :
        (((1 : ℝ) : ℂ) • ((subCols U₂ (by decide : 1 ≤ 2))ᴴ * subCols U₂ (by decide : 1 ≤ 2)))⁻¹ *
          (subCols U₂ (by decide : 1 ≤ 2))ᴴ * Hd * (subCols U₁ (by decide : 1 ≤ 2)) *
          (subCols U₁ (by decide : 1 ≤ 2))ᴴ * Hdᴴ * (subCols U₂ (by decide : 1 ≤ 2)) = 0 := by
      rw [Matrix.mul_assoc (((1 : ℝ) : ℂ) •
          ((subCols U₂ (by decide : 1 ≤ 2))ᴴ * subCols U₂ (by decide : 1 ≤ 2)))⁻¹
          (subCols U₂ (by decide : 1 ≤ 2))ᴴ Hd,
        Matrix.mul_assoc _ ((subCols U₂ (by decide : 1 ≤ 2))ᴴ * Hd)
          (subCols U₁ (by decide : 1 ≤ 2)), hmul]
      simp
    rw [mimoSpectralEfficiency_def, hzero, add_zero, Matrix.det_one, Complex.one_re,
      Real.logb_one, mul_zero]
  · have hU₁ : U₁ᴴ * U₁ = 1 := by simp [U₁]
    have hU₂ : U₂ᴴ * U₂ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hHd : Hd = U₁ * SigmaMat * U₂ᴴ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Hd, U₁, SigmaMat, U₂, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hHd, svdCombiner_conjTranspose_mul_mul_svdPrecoder hU₁ hU₂ SigmaMat
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) zero_le_one]
    have hsub : subRectDiag SigmaMat (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [SigmaMat, subRectDiag_apply]
    rw [hsub]
    simp

/-- MIMO spectral efficiency achieved by the repaired SVD precoder and combiner when the
leading $N_\mathrm{s} \times N_\mathrm{s}$ singular-value submatrix is diagonal with real
entries $\sigma_1, \ldots, \sigma_{N_\mathrm{s}}$:
$\bigl(1 - \frac{T_1 + T_2}{T}\bigr) \sum_{s=1}^{N_\mathrm{s}}
\log_2\bigl(1 + \frac{P_\mathrm{d}}{N_\mathrm{s} \sigma'^2} \sigma_s^2\bigr)$. -/
theorem svdBeamforming_spectralEfficiency {K N Ns : ℕ} (hNs : 1 ≤ Ns) (hK : Ns ≤ K) (hN : Ns ≤ N)
    {U₁ : Matrix (Fin K) (Fin K) ℂ} (hU₁ : U₁ᴴ * U₁ = 1)
    {U₂ : Matrix (Fin N) (Fin N) ℂ} (hU₂ : U₂ᴴ * U₂ = 1)
    (SigmaMat : Matrix (Fin K) (Fin N) ℂ) (σ : Fin Ns → ℝ)
    (hdiag : subRectDiag SigmaMat hK hN = Matrix.diagonal fun s ↦ (σ s : ℂ))
    {T₁ T₂ T Pd σ'sq : ℝ} (hPd : 0 ≤ Pd) (hσ : 0 < σ'sq) :
    mimoSpectralEfficiency T₁ T₂ T σ'sq (U₁ * SigmaMat * U₂ᴴ)
      (svdCombiner U₁ hK) (svdPrecoder U₂ hN Pd) =
      spectralEfficiencyPrefactor T₁ T₂ T *
        ∑ s : Fin Ns, Real.logb 2 (1 + (Pd / ((Ns : ℝ) * σ'sq)) * σ s ^ 2) := by
  set W := svdCombiner U₁ hK
  set P := svdPrecoder U₂ hN Pd
  set Hd := U₁ * SigmaMat * U₂ᴴ
  have hW : Wᴴ * W = 1 := svdCombiner_conjTranspose_mul_self hU₁ hK
  have hσc : (σ'sq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hinv : ((σ'sq : ℂ) • (Wᴴ * W))⁻¹ = ((σ'sq⁻¹ : ℂ) • (1 : Matrix (Fin Ns) (Fin Ns) ℂ)) := by
    rw [hW, Matrix.smul_one_eq_diagonal, Matrix.inv_diagonal]
    have hu : IsUnit (fun _ : Fin Ns ↦ (σ'sq : ℂ)) :=
      Pi.isUnit_iff.mpr fun _ ↦ IsUnit.mk0 _ hσc
    ext i j
    by_cases hij : i = j <;> simp [Ring.inverse, hu, hij]
  have hWHdP : Wᴴ * Hd * P =
      ((Real.sqrt (Pd / (Ns : ℝ)) : ℝ) : ℂ) • Matrix.diagonal (fun s : Fin Ns ↦ (σ s : ℂ)) := by
    rw [svdCombiner_conjTranspose_mul_mul_svdPrecoder hU₁ hU₂ SigmaMat hK hN hPd, hdiag]
  have hconj : (Wᴴ * Hd * P)ᴴ =
      ((Real.sqrt (Pd / (Ns : ℝ)) : ℝ) : ℂ) • Matrix.diagonal (fun s : Fin Ns ↦ (σ s : ℂ)) := by
    rw [hWHdP, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.diagonal_conjTranspose]
    congr 1
    ext s₁ s₂
    by_cases hs : s₁ = s₂ <;> simp [hs]
  have hprod : ((σ'sq : ℂ) • (Wᴴ * W))⁻¹ * Wᴴ * Hd * P * Pᴴ * Hdᴴ * W =
      Matrix.diagonal fun s : Fin Ns ↦ (((Pd / ((Ns : ℝ) * σ'sq)) * σ s ^ 2 : ℝ) : ℂ) := by
    have hassoc : ((σ'sq : ℂ) • (Wᴴ * W))⁻¹ * Wᴴ * Hd * P * Pᴴ * Hdᴴ * W =
        ((σ'sq : ℂ) • (Wᴴ * W))⁻¹ * ((Wᴴ * Hd * P) * (Wᴴ * Hd * P)ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hassoc, hinv, hconj, hWHdP, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.diagonal_mul_diagonal, smul_smul, smul_smul,
      ← Matrix.diagonal_smul]
    ext s₁ s₂
    by_cases hs : s₁ = s₂
    · subst hs
      have hNs_pos : (0 : ℝ) < (Ns : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hNs)
      have hsq : Real.sqrt (Pd / (Ns : ℝ)) * Real.sqrt (Pd / (Ns : ℝ)) = Pd / (Ns : ℝ) :=
        Real.mul_self_sqrt (div_nonneg hPd hNs_pos.le)
      simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul]
      push_cast
      have hsqc : (Real.sqrt (Pd / (Ns : ℝ)) : ℂ) * (Real.sqrt (Pd / (Ns : ℝ)) : ℂ) =
          ((Pd / (Ns : ℝ) : ℝ) : ℂ) := by exact_mod_cast hsq
      calc
        (σ'sq : ℂ)⁻¹ * (Real.sqrt (Pd / (Ns : ℝ)) : ℂ) *
            (Real.sqrt (Pd / (Ns : ℝ)) : ℂ) * ((σ s₁ : ℂ) * (σ s₁ : ℂ))
          = (σ'sq : ℂ)⁻¹ * (((Real.sqrt (Pd / (Ns : ℝ)) : ℂ) *
              (Real.sqrt (Pd / (Ns : ℝ)) : ℂ)) * ((σ s₁ : ℂ) * (σ s₁ : ℂ))) := by ring
        _ = (σ'sq : ℂ)⁻¹ * (((Pd / (Ns : ℝ) : ℝ) : ℂ) * ((σ s₁ : ℂ) * (σ s₁ : ℂ))) := by
            rw [hsqc]
        _ = ((Pd : ℂ) / ((Ns : ℂ) * (σ'sq : ℂ))) * (σ s₁ : ℂ) ^ 2 := by
            push_cast; ring
    · simp [hs]
  have h1diag : (1 : Matrix (Fin Ns) (Fin Ns) ℂ) +
      Matrix.diagonal (fun s : Fin Ns ↦ (((Pd / ((Ns : ℝ) * σ'sq)) * σ s ^ 2 : ℝ) : ℂ)) =
      Matrix.diagonal fun s : Fin Ns ↦ ((1 + (Pd / ((Ns : ℝ) * σ'sq)) * σ s ^ 2 : ℝ) : ℂ) := by
    ext s₁ s₂
    by_cases hs : s₁ = s₂ <;> simp [hs]
  have hdet :
      (Matrix.det (1 + ((σ'sq : ℂ) • (Wᴴ * W))⁻¹ * Wᴴ * Hd * P * Pᴴ * Hdᴴ * W)).re =
        ∏ s : Fin Ns, (1 + (Pd / ((Ns : ℝ) * σ'sq)) * σ s ^ 2) := by
    rw [hprod, h1diag, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hpos : ∀ s ∈ (Finset.univ : Finset (Fin Ns)),
      0 < 1 + (Pd / ((Ns : ℝ) * σ'sq)) * σ s ^ 2 := by
    intro s _
    have hNs_nonneg : (0 : ℝ) ≤ (Ns : ℝ) := Nat.cast_nonneg Ns
    have hnonneg : 0 ≤ (Pd / ((Ns : ℝ) * σ'sq)) * σ s ^ 2 :=
      mul_nonneg (div_nonneg hPd (mul_nonneg hNs_nonneg hσ.le)) (sq_nonneg _)
    linarith
  have hne : ∀ s ∈ (Finset.univ : Finset (Fin Ns)),
      1 + (Pd / ((Ns : ℝ) * σ'sq)) * σ s ^ 2 ≠ 0 :=
    fun s hs ↦ (hpos s hs).ne'
  rw [mimoSpectralEfficiency_def, hdet, Real.logb, Real.log_prod hne, Finset.sum_div]
  rfl

end SvdPrecoderCombiner

end Papers.arxiv_2403_18087
